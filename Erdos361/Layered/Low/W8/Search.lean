import Erdos361.Layered.Low.W8.Sound

/-! # W8LOW: completeness of the Lemma 8.157 enumeration, unit transport, and the group theorem -/

set_option autoImplicit false

namespace Shortcut.W8LOW.W8

open Finset

/-! ## The generic search -/

theorem search_sound (allowed : ℕ → List St) (prune : List St → Bool) (leaf : List St → Bool) :
    ∀ (m : ℕ) (p e : List St), search allowed prune leaf m p = true → e.length = m →
      (∀ i (hi : i < e.length), e[i] ∈ allowed (p.length + i)) →
      (∀ j, 1 ≤ j → j ≤ m → prune (p ++ e.take j) = false) → leaf (p ++ e) = true := by
  intro m
  induction m with
  | zero =>
    intro p e hs he _ _
    rw [List.length_eq_zero_iff] at he
    subst he
    simpa [search] using hs
  | succ m ih =>
    intro p e hs he hal hpr
    obtain ⟨s, e', rfl⟩ : ∃ s e', e = s :: e' := by
      cases e with
      | nil => simp at he
      | cons s e' => exact ⟨s, e', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at he
    simp only [search, List.all_eq_true] at hs
    have hs0 := hal 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hs0
    have h1 := hs s hs0
    have hp1 := hpr 1 le_rfl (by omega)
    simp only [List.take_succ_cons, List.take_zero] at hp1
    rw [hp1, Bool.false_or] at h1
    have := ih (p ++ [s]) e' h1 he (by
      intro i hi
      have := hal (i + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this) (by
      intro j hj1 hjm
      have := hpr (j + 1) (by omega) (by omega)
      simpa using this)
    simpa using this

/-! ## Unit transport -/

theorem bv_comp {n : ℕ} (x : ℝ) (w : ZMod n → ℝ) (e : ZMod n ≃+ ZMod n) (y : ZMod n) :
    bv x (w ∘ e.symm) y = bv x w (e.symm y) := by
  unfold bv
  simp only [Function.comp_apply]
  congr 1
  apply propext
  constructor
  · intro h; rw [h, map_zero]
  · intro h; simpa using congrArg e h

theorem hyp_map {n : ℕ} {c : ZMod n} {k : ℕ} {A Z : Finset (ZMod n)} {h x B : ℝ} {w u f : ZMod n → ℝ}
    (H : Hyp n c k A Z h x B w u f) (e : ZMod n ≃+ ZMod n) (hc : e c = c) :
    Hyp n c k (A.map e.toEquiv.toEmbedding) (Z.map e.toEquiv.toEmbedding) h x B
      (w ∘ e.symm) (u ∘ e.symm) (f ∘ e.symm) := by
  have hc' : e.symm c = c := by rw [AddEquiv.symm_apply_eq]; exact hc.symm
  have memA : ∀ y, y ∈ A.map e.toEquiv.toEmbedding ↔ e.symm y ∈ A := fun y => by
    rw [Finset.mem_map_equiv]; rfl
  have memZ : ∀ y, y ∈ Z.map e.toEquiv.toEmbedding ↔ e.symm y ∈ Z := fun y => by
    rw [Finset.mem_map_equiv]; rfl
  refine ⟨H.h_nn, H.x_nn, H.B_nn, fun i => H.w_nn _, fun i => H.u_nn _, fun i => H.f_nn _, ?_,
    H.b0, H.b1, H.b2, H.b3, H.b4, H.b5, H.b6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [H.w0]
  · intro i j; simp only [Function.comp_apply, map_add]; exact H.sub _ _
  · intro z hz; exact H.ul _ ((memZ z).1 hz)
  · intro z hz; rw [bv_comp]; exact H.ub _ ((memZ z).1 hz)
  · intro z hz z' hz'
    have := H.uz _ ((memZ z).1 hz) _ ((memZ z').1 hz')
    simp only [Function.comp_apply, map_sub, hc']; exact this
  · intro z hz j hj hn
    rw [bv_comp]
    refine H.ua _ ((memZ z).1 hz) _ ((memA j).1 hj) ?_
    intro hm; apply hn; rw [memZ]; simpa using hm
  · intro i hi h0
    exact H.ba _ ((memA i).1 hi) (by simpa using h0)
  · intro i hi h0
    exact H.bo _ (fun hm => hi ((memA i).2 hm)) (by simpa using h0)
  · intro i hi; rw [bv_comp]; exact H.f1 _ ((memA i).1 hi)
  · intro i hi
    rw [bv_comp]
    have := H.f2 _ ((memA i).1 hi)
    simp only [Function.comp_apply, memZ]; exact this
  · intro i hi j hj z hz l hl hlA hsum
    have := H.f3 _ ((memA i).1 hi) _ ((memA j).1 hj) _ ((memZ z).1 hz) (l.map e.symm) (by simpa using hl)
      (by
        intro a ha
        rw [List.mem_map] at ha
        obtain ⟨b, hb, rfl⟩ := ha
        exact (memA b).1 (hlA b hb))
      (by
        have := congrArg e.symm hsum
        rw [hc'] at this
        rw [← this]
        simp only [map_add]
        congr 1
        exact (map_list_sum e.symm l).symm)
    simpa using this

/-- multiplication by a unit as an additive automorphism -/
def mulAut {n : ℕ} (U : (ZMod n)ˣ) : ZMod n ≃+ ZMod n where
  toFun x := (U : ZMod n) * x
  invFun x := ((U⁻¹ : (ZMod n)ˣ) : ZMod n) * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_add' x y := mul_add _ _ _

/-! ## Decoding -/

variable {n : ℕ}

theorem mem_idxsGo (P : St → Bool) (p : List St) (i j : ℕ) :
    j ∈ idxsGo P p i ↔ i ≤ j ∧ ∃ h : j - i < p.length, P p[j - i] = true := by
  induction p generalizing i with
  | nil => simp [idxsGo]
  | cons s p ih =>
    unfold idxsGo
    have key : (i ≤ j ∧ ∃ h : j - i < (s :: p).length, P (s :: p)[j - i] = true) ↔
        (j = i ∧ P s = true) ∨ (i + 1 ≤ j ∧ ∃ h : j - (i + 1) < p.length, P p[j - (i + 1)] = true) := by
      constructor
      · rintro ⟨hij, hl, hP⟩
        rcases Nat.eq_or_lt_of_le hij with rfl | hlt
        · left; simpa using hP
        · right
          refine ⟨hlt, by simp at hl; omega, ?_⟩
          have : j - i = (j - (i + 1)) + 1 := by omega
          simpa [this] using hP
      · rintro (⟨rfl, hP⟩ | ⟨hij, hl, hP⟩)
        · exact ⟨le_rfl, by simp, by simpa using hP⟩
        · refine ⟨by omega, by simp; omega, ?_⟩
          have : j - i = (j - (i + 1)) + 1 := by omega
          simpa [this] using hP
    rw [key]
    split_ifs with hs
    · rw [List.mem_cons, ih]
      constructor
      · rintro (rfl | h); · left; exact ⟨rfl, hs⟩
        · right; exact h
      · rintro (⟨rfl, _⟩ | h); · left; rfl
        · right; exact h
    · rw [ih]
      constructor
      · intro h; right; exact h
      · rintro (⟨rfl, h⟩ | h); · exact absurd h hs
        · exact h

theorem mem_idxs (P : St → Bool) (p : List St) (i : ℕ) :
    i ∈ idxs P p ↔ ∃ h : i < p.length, P p[i] = true := by
  unfold idxs
  rw [mem_idxsGo]
  simp

theorem idxs_lt (P : St → Bool) (p : List St) : ∀ i ∈ idxs P p, i < p.length := by
  intro i hi
  obtain ⟨h, _⟩ := (mem_idxs P p i).1 hi
  exact h

theorem idxsGo_nodup (P : St → Bool) (p : List St) (i : ℕ) : (idxsGo P p i).Nodup := by
  induction p generalizing i with
  | nil => simp [idxsGo]
  | cons s p ih =>
    unfold idxsGo
    split_ifs
    · refine List.nodup_cons.2 ⟨?_, ih _⟩
      intro hm
      have := ((mem_idxsGo P p (i + 1) i).1 hm).1
      omega
    · exact ih _

theorem idxs_nodup (P : St → Bool) (p : List St) : (idxs P p).Nodup := idxsGo_nodup P p 0

theorem idxs_take (P : St → Bool) (p : List St) (j : ℕ) : ∀ i ∈ idxs P (p.take j), i ∈ idxs P p := by
  intro i hi
  obtain ⟨h, hP⟩ := (mem_idxs P _ i).1 hi
  rw [mem_idxs]
  have h' : i < p.length := by simp at h; omega
  refine ⟨h', ?_⟩
  simpa [List.getElem_take] using hP

/-- the state of a class -/
def stOf (A Z : Finset (ZMod n)) (i : ℕ) : St :=
  if (i : ZMod n) ∈ Z then .inZ else if (i : ZMod n) ∈ A then .inA else .out

def path (n : ℕ) (A Z : Finset (ZMod n)) : List St := (List.range n).map (stOf A Z)

theorem path_length (A Z : Finset (ZMod n)) : (path n A Z).length = n := by simp [path]

theorem path_get (A Z : Finset (ZMod n)) (i : ℕ) (hi : i < (path n A Z).length) :
    (path n A Z)[i] = stOf A Z i := by
  simp [path]

theorem toFin_idxs_in [NeZero n] {A Z : Finset (ZMod n)} (hZA : Z ⊆ A) :
    toFin n (idxs isIn (path n A Z)) = A := by
  ext x
  unfold toFin
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hlt, hP⟩ := (mem_idxs _ _ i).1 hi
    rw [path_get] at hP
    unfold stOf isIn at hP
    split_ifs at hP with h1 h2
    · exact hZA h1
    · exact h2
    · simp at hP
  · intro hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    rw [mem_idxs]
    refine ⟨by rw [path_length]; exact ZMod.val_lt x, ?_⟩
    rw [path_get]
    unfold stOf isIn
    simp only [ZMod.natCast_zmod_val]
    split_ifs <;> simp

theorem toFin_idxs_Z [NeZero n] {A Z : Finset (ZMod n)} :
    toFin n (idxs isZ (path n A Z)) = Z := by
  ext x
  unfold toFin
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hlt, hP⟩ := (mem_idxs _ _ i).1 hi
    rw [path_get] at hP
    unfold stOf isZ at hP
    split_ifs at hP with h1 h2
    · exact h1
    · simp at hP
    · simp at hP
  · intro hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    rw [mem_idxs]
    refine ⟨by rw [path_length]; exact ZMod.val_lt x, ?_⟩
    rw [path_get]
    unfold stOf isZ
    simp [hx]

/-! ## Table -/

theorem mkTable_sound (L : List Entry) (P : Entry → Prop) (hP : ∀ E ∈ L, P E)
    (key : ℕ × List ℕ × List ℕ) (E : Entry) (h : (mkTable L).get? key = some E) : P E := by
  have gen : ∀ (L' : List Entry) (m : Table), (∀ E ∈ L', P E) →
      (∀ k E, m.get? k = some E → P E) → ∀ k E, (L'.foldl (fun m E => m.insert (E.k, E.A, E.Z) E) m).get? k
        = some E → P E := by
    intro L'
    induction L' with
    | nil => intro m _ hm; simpa using hm
    | cons E0 L' ih =>
      intro m hL hm
      simp only [List.foldl_cons]
      apply ih _ (fun E hE => hL E (by simp [hE]))
      intro k E hk
      rw [Std.HashMap.get?_insert] at hk
      split_ifs at hk
      · cases hk; exact hL E0 (by simp)
      · exact hm k E hk
  exact gen L {} hP (fun k E hk => by simp at hk) key E h

end Shortcut.W8LOW.W8
