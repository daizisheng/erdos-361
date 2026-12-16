import Erdos361.Layered.Low.W8.Search

/-! # W8LOW: the group theorem of the Lemma 8.157 check

`checkGroup_sound`: if `checkGroup n c L = true`, then for every admissible `(A,Z)` of `ℤ/n` (target `c`,
`k ∈ {4,5}`) the semantic rows `Hyp` force `∑_{i∈A} f_i ≤ nB`. -/

set_option autoImplicit false

namespace Shortcut.W8LOW.W8

open Finset

variable {n : ℕ}

/-! ## The three least elements of `Z` -/

section Least

variable [NeZero n] (Z : Finset (ZMod n)) (hZ : 3 ≤ Z.card)

def Zv : Finset ℕ := Z.image ZMod.val

theorem mem_Zv_lt {i : ℕ} (hi : i ∈ Zv Z) : i < n := by
  unfold Zv at hi
  rw [Finset.mem_image] at hi
  obtain ⟨x, _, rfl⟩ := hi
  exact ZMod.val_lt x

theorem cast_mem_of_Zv {i : ℕ} (hi : i ∈ Zv Z) : (i : ZMod n) ∈ Z := by
  unfold Zv at hi
  rw [Finset.mem_image] at hi
  obtain ⟨x, hx, rfl⟩ := hi
  simpa using hx

omit [NeZero n] in
theorem Zv_of_cast {i : ℕ} (hi : i < n) (h : (i : ZMod n) ∈ Z) : i ∈ Zv Z := by
  unfold Zv
  rw [Finset.mem_image]
  exact ⟨_, h, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi]⟩

include hZ

theorem Zv_card : 3 ≤ (Zv Z).card := by
  unfold Zv
  rwa [Finset.card_image_of_injective _ (ZMod.val_injective n)]

theorem Zv_ne : (Zv Z).Nonempty := Finset.card_pos.1 (by have := Zv_card Z hZ; omega)
def z1 : ℕ := (Zv Z).min' (Zv_ne Z hZ)
theorem z1_mem : z1 Z hZ ∈ Zv Z := Finset.min'_mem _ _
theorem Zv1_ne : ((Zv Z).erase (z1 Z hZ)).Nonempty := by
  apply Finset.card_pos.1
  rw [Finset.card_erase_of_mem (z1_mem Z hZ)]
  have := Zv_card Z hZ; omega
def z2 : ℕ := ((Zv Z).erase (z1 Z hZ)).min' (Zv1_ne Z hZ)
theorem z2_mem' : z2 Z hZ ∈ (Zv Z).erase (z1 Z hZ) := Finset.min'_mem _ _
theorem Zv2_ne : (((Zv Z).erase (z1 Z hZ)).erase (z2 Z hZ)).Nonempty := by
  apply Finset.card_pos.1
  rw [Finset.card_erase_of_mem (z2_mem' Z hZ), Finset.card_erase_of_mem (z1_mem Z hZ)]
  have := Zv_card Z hZ; omega
def z3 : ℕ := (((Zv Z).erase (z1 Z hZ)).erase (z2 Z hZ)).min' (Zv2_ne Z hZ)

theorem z3_mem' : z3 Z hZ ∈ ((Zv Z).erase (z1 Z hZ)).erase (z2 Z hZ) := Finset.min'_mem _ _

theorem z12 : z1 Z hZ < z2 Z hZ := by
  have h := z2_mem' Z hZ
  rw [Finset.mem_erase] at h
  exact lt_of_le_of_ne (Finset.min'_le _ _ h.2) (Ne.symm h.1)

theorem z23 : z2 Z hZ < z3 Z hZ := by
  have h := z3_mem' Z hZ
  rw [Finset.mem_erase] at h
  exact lt_of_le_of_ne (Finset.min'_le _ _ h.2) (Ne.symm h.1)

/-- below `z3`, only `z1, z2` lie in `Z` -/
theorem below_z3 {i : ℕ} (hi : i < z3 Z hZ) (hin : i < n) (h : (i : ZMod n) ∈ Z) :
    i = z1 Z hZ ∨ i = z2 Z hZ := by
  by_contra hne
  push Not at hne
  have hm : i ∈ ((Zv Z).erase (z1 Z hZ)).erase (z2 Z hZ) := by
    rw [Finset.mem_erase, Finset.mem_erase]
    exact ⟨hne.2, hne.1, Zv_of_cast Z hin h⟩
  have := Finset.min'_le _ _ hm
  exact absurd hi (not_lt.2 this)

end Least

/-! ## gcd -/

theorem gcdList_dvd (n : ℕ) (A : List ℕ) : gcdList n A ∣ n ∧ ∀ a ∈ A, gcdList n A ∣ a := by
  unfold gcdList
  suffices ∀ (m : ℕ) (A : List ℕ), A.foldl Nat.gcd m ∣ m ∧ ∀ a ∈ A, A.foldl Nat.gcd m ∣ a by
    exact this n A
  intro m A
  induction A generalizing m with
  | nil => simp
  | cons b A ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (Nat.gcd m b)
    exact ⟨h1.trans (Nat.gcd_dvd_left _ _), h1.trans (Nat.gcd_dvd_right _ _), h2⟩

/-! ## The group theorem -/

theorem cast_mapSort [NeZero n] (u : ℕ) (L : List ℕ) :
    toFin n (mapSort n u L) = (toFin n L).image fun x => (u : ZMod n) * x := by
  unfold toFin mapSort
  ext x
  rw [List.mem_toFinset, Finset.mem_image]
  have hp := (List.mergeSort_perm (L.map fun a => (u * a) % n) (fun a b => decide (a ≤ b)))
  rw [(hp.map _).mem_iff]
  simp only [List.map_map, List.mem_map, Function.comp_apply, List.mem_toFinset]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ⟨a, ha, rfl⟩, by rw [ZMod.natCast_mod]; push_cast; ring⟩
  · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, by rw [ZMod.natCast_mod]; push_cast; ring⟩

/-- **The group theorem.** -/
theorem checkGroup_sound [NeZero n] (c : ℕ) (L : List Entry) (hL : checkGroup n c L = true)
    (k : ℕ) (hk : k = 4 ∨ k = 5) (A Z : Finset (ZMod n)) (h0 : (0 : ZMod n) ∈ A) (hZA : Z ⊆ A)
    (hZ3 : 3 ≤ Z.card) (hgen : ∀ g : ℕ, 1 < g → g ∣ n → ∃ a ∈ A, ¬ g ∣ a.val)
    (hcard : 2 * n / (k + 3) ≤ A.card)
    (havoid : ∀ z ∈ Z, ∀ z' ∈ Z, ∀ l : List (ZMod n), l.length + 2 = k → (∀ a ∈ l, a ∈ A) →
      z + z' + l.sum ≠ (c : ZMod n))
    {h x B : ℝ} {w u f : ZMod n → ℝ} (H : Hyp n (c : ZMod n) k A Z h x B w u f) :
    (∑ i ∈ A, f i) ≤ n * B := by
  have hn : 0 < n := Nat.pos_of_neZero n
  unfold checkGroup at hL
  simp only [Bool.and_eq_true, List.all_eq_true] at hL
  obtain ⟨hent, hsearch⟩ := hL
  set T := mkTable L with hT
  set t : ℕ × ℕ × ℕ := (z1 Z hZ3, z2 Z hZ3, z3 Z hZ3) with ht
  have hz3n : z3 Z hZ3 < n := mem_Zv_lt Z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (z3_mem' Z hZ3)))
  have h12 := z12 Z hZ3
  have h23 := z23 Z hZ3
  have htm : t ∈ triples n := by
    unfold triples
    simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
    exact ⟨z1 Z hZ3, by omega, z2 Z hZ3, by omega, z3 Z hZ3, hz3n, by simp [ht, h12, h23]⟩
  have hs := hsearch t htm
  -- membership facts for the triple
  have hz1Z : ((z1 Z hZ3 : ℕ) : ZMod n) ∈ Z := cast_mem_of_Zv Z (z1_mem Z hZ3)
  have hz2Z : ((z2 Z hZ3 : ℕ) : ZMod n) ∈ Z :=
    cast_mem_of_Zv Z (Finset.mem_of_mem_erase (z2_mem' Z hZ3))
  have hz3Z : ((z3 Z hZ3 : ℕ) : ZMod n) ∈ Z :=
    cast_mem_of_Zv Z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (z3_mem' Z hZ3)))
  -- prefix sets are inside A, Z
  have hpZ : ∀ j, ∀ y ∈ pZ t ((path n A Z).take j), (y : ZMod n) ∈ Z := by
    intro j y hy
    unfold pZ triple at hy
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hy
    rcases hy with rfl | rfl | rfl | hy
    · exact hz1Z
    · exact hz2Z
    · exact hz3Z
    · have hy' := idxs_take _ _ _ y hy
      obtain ⟨hlt, hP⟩ := (mem_idxs _ _ y).1 hy'
      rw [path_get] at hP
      unfold stOf isZ at hP
      split_ifs at hP with h1 <;> simp_all
  have hpA : ∀ j, ∀ y ∈ pA t ((path n A Z).take j), (y : ZMod n) ∈ A := by
    intro j y hy
    unfold pA at hy
    rw [List.cons_append, List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | hy | hy
    · simpa using h0
    · exact hZA (hpZ j y (by unfold pZ; exact List.mem_append_left _ hy))
    · have hy' := idxs_take _ _ _ y hy
      obtain ⟨hlt, hP⟩ := (mem_idxs _ _ y).1 hy'
      rw [path_get] at hP
      unfold stOf isIn at hP
      split_ifs at hP with h1 h2
      · exact hZA h1
      · exact h2
      · simp at hP
  -- the violation contradicts avoidance
  have hviol : ∀ z a z' a' : ℕ, (z : ZMod n) ∈ Z → (a : ZMod n) ∈ A → (z' : ZMod n) ∈ Z →
      (a' : ZMod n) ∈ A → (z + a + z' + a') % n = c % n → False := by
    intro z a z' a' hz ha hz' ha' he
    have he' : ((z + a + z' + a' : ℕ) : ZMod n) = (c : ZMod n) := by
      rw [← ZMod.natCast_mod, he, ZMod.natCast_mod]
    push_cast at he'
    rcases hk with rfl | rfl
    · exact havoid _ hz _ hz' [(a : ZMod n), a'] rfl (by simp [ha, ha']) (by simp; rw [← he']; ring)
    · exact havoid _ hz _ hz' [(a : ZMod n), a', 0] rfl (by simp [ha, ha', h0])
        (by simp; rw [← he']; ring)
  have hleaf := search_sound (allowed t) (prune n c t) (leaf T n c) n [] (path n A Z) hs
    (path_length A Z) (by
      intro i hi
      rw [path_get]
      have hin : i < n := by rwa [path_length] at hi
      simp only [List.length_nil, Nat.zero_add]
      unfold allowed stOf
      simp only [ht]
      by_cases hT3 : i = z1 Z hZ3 ∨ i = z2 Z hZ3 ∨ i = z3 Z hZ3
      · rw [if_pos hT3]
        rcases hT3 with rfl | rfl | rfl
        · simp [hz1Z]
        · simp [hz2Z]
        · simp [hz3Z]
      · rw [if_neg hT3]
        have hnZ : i < z3 Z hZ3 → (i : ZMod n) ∉ Z := fun hlt hm => by
          rcases below_z3 Z hZ3 hlt hin hm with h | h <;> exact hT3 (by simp [h])
        by_cases hi0 : i = 0
        · rw [if_pos hi0]
          subst hi0
          have : ((0 : ℕ) : ZMod n) ∉ Z := hnZ (by omega)
          simp only [Nat.cast_zero] at this ⊢
          simp [this, h0]
        · rw [if_neg hi0]
          by_cases hlt : i < z3 Z hZ3
          · rw [if_pos hlt, if_neg (hnZ hlt)]
            split_ifs <;> simp
          · rw [if_neg hlt]
            split_ifs <;> simp)
    (by
      intro j _ _
      simp only [List.nil_append]
      unfold prune
      split
      · rfl
      · rename_i z a z' a' _
        simp only [decide_eq_false_iff_not]
        rintro ⟨hz, ha, hz', ha', he⟩
        exact hviol z a z' a' (hpZ j z hz) (hpA j a ha) (hpZ j z' hz') (hpA j a' ha') he)
  simp only [List.nil_append] at hleaf
  -- decode the leaf
  set As := idxs isIn (path n A Z) with hAs
  set Zs := idxs isZ (path n A Z) with hZs
  have hAfin : toFin n As = A := toFin_idxs_in hZA
  have hZfin : toFin n Zs = Z := toFin_idxs_Z
  have hAlt : ∀ a ∈ As, a < n := fun a ha => by
    have := idxs_lt _ _ a ha; rwa [path_length] at this
  have hZlt : ∀ a ∈ Zs, a < n := fun a ha => by
    have := idxs_lt _ _ a ha; rwa [path_length] at this
  have hAnd : As.Nodup := idxs_nodup _ _
  have hAcard : As.length = A.card := by
    rw [← hAfin]
    unfold toFin
    rw [List.toFinset_card_of_nodup]
    · simp
    · refine hAnd.map_on ?_
      intro a ha b hb he
      exact cast_inj (hAlt a ha) (hAlt b hb) he
  have hmemA : ∀ a : ℕ, a < n → ((a : ZMod n) ∈ A ↔ a ∈ As) := fun a ha => by
    rw [← hAfin]; exact mem_toFin_iff hAlt ha
  have hmemZ : ∀ a : ℕ, a < n → ((a : ZMod n) ∈ Z ↔ a ∈ Zs) := fun a ha => by
    rw [← hZfin]; exact mem_toFin_iff hZlt ha
  have hcond : condOK n c k As Zs = true := by
    unfold condOK
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true']
    refine ⟨⟨by rw [hAcard]; exact hcard, ?_⟩, ?_⟩
    · by_contra hg
      obtain ⟨hgn, hgA⟩ := gcdList_dvd n As
      have hg0 : gcdList n As ≠ 0 := fun h0' => by
        rw [h0'] at hgn; exact (Nat.pos_iff_ne_zero.1 hn) (Nat.eq_zero_of_zero_dvd hgn)
      obtain ⟨a, ha, hna⟩ := hgen (gcdList n As) (by omega) hgn
      exact hna (hgA _ ((hmemA _ (ZMod.val_lt a)).1 (by simpa using ha)))
    · rw [Bool.and_eq_false_iff]
      by_cases hk5 : k = 5
      · right
        unfold viol5
        split
        · rfl
        · rename_i z z' a1 a2 a3 _
          simp only [decide_eq_false_iff_not]
          rintro ⟨hz, hz', h1, h2, h3, he⟩
          have he' : ((z + z' + a1 + a2 + a3 : ℕ) : ZMod n) = (c : ZMod n) := by
            rw [← ZMod.natCast_mod, he, ZMod.natCast_mod]
          push_cast at he'
          refine havoid (z : ZMod n) ((hmemZ z (hZlt z hz)).2 hz) (z' : ZMod n)
            ((hmemZ z' (hZlt z' hz')).2 hz') [(a1 : ZMod n), a2, a3] (by simp [hk5]) ?_ (by simp; rw [← he']; ring)
          intro y hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl
          · exact (hmemA _ (hAlt _ h1)).2 h1
          · exact (hmemA _ (hAlt _ h2)).2 h2
          · exact (hmemA _ (hAlt _ h3)).2 h3
      · left; simpa using hk5
  have hcov : covered T n c k As Zs = true := by
    unfold leaf at hleaf
    rw [List.all_eq_true] at hleaf
    have := hleaf k (by rcases hk with rfl | rfl <;> simp)
    rw [hcond] at this
    simpa using this
  unfold covered at hcov
  rw [List.any_eq_true] at hcov
  obtain ⟨v, hv, hget⟩ := hcov
  split at hget
  · cases hget
  · rename_i E hE
    simp only [Bool.and_eq_true, beq_iff_eq] at hget
    obtain ⟨⟨hEk, hEA⟩, hEZ⟩ := hget
    have hchk : checkEntry n c E = true := mkTable_sound L (fun E => checkEntry n c E = true) hent _ E hE
    -- the unit
    unfold unitsFix at hv
    rw [List.mem_filter] at hv
    simp only [Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨_, hcop, hvc⟩ := hv
    let U : (ZMod n)ˣ := ZMod.unitOfCoprime v hcop
    let e := mulAut U
    have he : ∀ y, e y = (v : ZMod n) * y := fun y => rfl
    have hec : e (c : ZMod n) = c := by
      rw [he]
      have := congrArg (fun m : ℕ => (m : ZMod n)) hvc
      simp only [ZMod.natCast_mod] at this
      push_cast at this
      exact this
    have H' := hyp_map H e hec
    have himA : toFin n E.A = A.map e.toEquiv.toEmbedding := by
      rw [hEA, cast_mapSort, hAfin, Finset.map_eq_image]; rfl
    have himZ : toFin n E.Z = Z.map e.toEquiv.toEmbedding := by
      rw [hEZ, cast_mapSort, hZfin, Finset.map_eq_image]; rfl
    rw [← himA, ← himZ, ← hEk] at H'
    have := checkEntry_sound hchk H'
    rw [himA, Finset.sum_map] at this
    simpa using this

end Shortcut.W8LOW.W8
