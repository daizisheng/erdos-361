import Erdos361.Layered.Window.Ray.Rank
import Erdos361.Layered.Window.Ray.Select
import Erdos361.Layered.Window.Ray.Lift

/-! # WIN: the finite-group ray-price lemma (E361_Window §2, (1))

`ray_price`: `G` finite cyclic, `0 ≠ ν ∈ pG` for every prime `p ∣ |G|`, `n ≥ 6`, every
subgroup avoiding `ν` has index `≥ n+2`, `h ≥ n`,
`B ≥ max{1/(n+3), 1-h/(n+1), 1/[G:L] (ν ∉ L)}`; `w ≥ 0` subadditive, `w 0 = 0`, `w ν ≥ h`. Then
`∑ (1-w)_+ ≤ B |G|`. -/

set_option autoImplicit false
open scoped Pointwise
namespace Shortcut.WIN.Ray
open Finset

/-- The quotient by `U` as `ZMod [G:U]`. -/
theorem exists_quot_zmod' {G : Type*} [AddCommGroup G] [IsAddCyclic G] (U : AddSubgroup G) :
    ∃ φ : G →+ ZMod U.index, Function.Surjective φ ∧ φ.ker = U := by
  have hc : IsAddCyclic (G ⧸ U) :=
    isAddCyclic_of_surjective (QuotientAddGroup.mk' U) (QuotientAddGroup.mk'_surjective U)
  let e : ZMod (Nat.card (G ⧸ U)) ≃+ G ⧸ U := zmodAddCyclicAddEquiv hc
  refine ⟨e.symm.toAddMonoidHom.comp (QuotientAddGroup.mk' U), ?_, ?_⟩
  · exact e.symm.surjective.comp (QuotientAddGroup.mk'_surjective U)
  · ext x
    show e.symm (QuotientAddGroup.mk' U x) = 0 ↔ x ∈ U
    rw [AddEquiv.map_eq_zero_iff, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]

theorem exists_quot_zmod {G : Type*} [AddCommGroup G] [IsAddCyclic G] (U : AddSubgroup G) :
    ∃ (m : ℕ) (φ : G →+ ZMod m), m = U.index ∧ Function.Surjective φ ∧ φ.ker = U :=
  let ⟨φ, h1, h2⟩ := exists_quot_zmod' U
  ⟨U.index, φ, rfl, h1, h2⟩

theorem image_nsmul {G D : Type*} [AddCommGroup G] [DecidableEq G] [AddCommGroup D]
    [DecidableEq D] (φ : G →+ D) (s : Finset G) : ∀ k : ℕ, (k • s).image φ = k • (s.image φ)
  | 0 => by simp; rfl
  | k + 1 => by rw [succ_nsmul, succ_nsmul, Finset.image_add, image_nsmul φ s k]

/-- The case `c ≤ r` of (2): only `(n, m) = (6, 13)`. -/
theorem small_case (n r c m : ℕ) (hn : 6 ≤ n) (hc3 : 3 ≤ c) (hcr : c ≤ r)
    (hlow : (n - 1) * (r - 1) + c ≤ m) (hhigh : 2 * m < c * (n + 3)) : n = 6 ∧ m = 13 := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 6 := ⟨n - 6, by omega⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 3 := ⟨r - 3, by omega⟩
  have e1 : (n' + 6 - 1) * (r' + 3 - 1) = (n' + 5) * (r' + 2) := by congr 1
  rw [e1] at hlow
  have h1 : 2 * ((n' + 5) * (r' + 2)) < c * (n' + 7) := by nlinarith
  have h2 : 2 * ((n' + 5) * (r' + 2)) < (r' + 3) * (n' + 7) := by nlinarith
  have hn' : n' = 0 := by nlinarith
  have hr' : r' = 0 := by subst hn'; nlinarith
  subst hn' hr'
  omega

/-- Values of `w` on `(k+1) • A` stay below `k+1`. -/
theorem w_lt_on_nsmul {G : Type*} [AddCommGroup G] [DecidableEq G] {w : G → ℝ}
    (hsub : ∀ x y, w (x + y) ≤ w x + w y) {A : Finset G} (hA : ∀ x ∈ A, w x < 1) :
    ∀ k : ℕ, ∀ s ∈ (k + 1) • A, w s < k + 1
  | 0, s, hs => by simpa using hA s (by simpa using hs)
  | k + 1, s, hs => by
    rw [succ_nsmul, Finset.mem_add] at hs
    obtain ⟨u, hu, v, hv, rfl⟩ := hs
    have := w_lt_on_nsmul hsub hA k u hu
    have := hA v hv
    have := hsub u v
    push_cast; linarith

/-- `(p • y).val` is divisible by `p` when `p ∣ m`. -/
theorem dvd_val_nsmul {m p : ℕ} [NeZero m] (hp : p ∣ m) (y : ZMod m) : p ∣ (p • y).val := by
  rw [nsmul_eq_mul, ZMod.val_mul, ZMod.val_natCast]
  exact (Nat.dvd_mod_iff hp).2 (Dvd.dvd.mul_right ((Nat.dvd_mod_iff hp).2 dvd_rfl) _)

/-- The subgroup `{x : k ∣ (φ x).val}` has index `k`. -/
theorem index_dvd_sub {G : Type*} [AddCommGroup G] {m k : ℕ} [NeZero m] (φ : G →+ ZMod m)
    (hφ : Function.Surjective φ) (hk : k ∣ m) :
    ∃ L : AddSubgroup G, L.index = k ∧ ∀ x, x ∈ L ↔ k ∣ (φ x).val := by
  haveI : NeZero k := ⟨fun h => by subst h; exact NeZero.ne m (Nat.eq_zero_of_zero_dvd hk)⟩
  set ψ : G →+ ZMod k := (ZMod.castHom hk (ZMod k)).toAddMonoidHom.comp φ
  have hψ : Function.Surjective ψ := (ZMod.castHom_surjective hk).comp hφ
  refine ⟨ψ.ker, ?_, ?_⟩
  · rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hψ]
    simp [Nat.card_eq_fintype_card, ZMod.card]
  · intro x
    rw [AddMonoidHom.mem_ker]
    show ZMod.castHom hk (ZMod k) (φ x) = 0 ↔ _
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

/-- **The ray-price lemma (1).** -/
theorem ray_price {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [IsAddCyclic G]
    {ν : G} (hν : ν ≠ 0) (hrad : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → ∃ x : G, p • x = ν)
    {n : ℕ} (hn : 6 ≤ n) (hidx : ∀ L : AddSubgroup G, ν ∉ L → n + 2 ≤ L.index)
    {h B : ℝ} (hh : (n : ℝ) ≤ h) (hB1 : 1 / ((n : ℝ) + 3) ≤ B) (hB2 : 1 - h / ((n : ℝ) + 1) ≤ B)
    (hBL : ∀ L : AddSubgroup G, ν ∉ L → 1 / (L.index : ℝ) ≤ B)
    {w : G → ℝ} (hw : ∀ x, 0 ≤ w x) (hw0 : w 0 = 0) (hsub : ∀ x y, w (x + y) ≤ w x + w y)
    (hwν : h ≤ w ν) :
    ∑ x, max 0 (1 - w x) ≤ B * Fintype.card G := by
  classical
  by_contra hcon
  push_neg at hcon
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hB1
  -- the cheap labels
  set A := univ.filter (fun x => w x < 1) with hAdef
  have hAw : ∀ x ∈ A, w x < 1 := fun x hx => (mem_filter.mp hx).2
  have h0A : (0 : G) ∈ A := mem_filter.mpr ⟨mem_univ _, by rw [hw0]; norm_num⟩
  have hsumA : ∑ x, max 0 (1 - w x) = ∑ x ∈ A, (1 - w x) := by
    rw [hAdef, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · exact max_eq_right (by linarith)
    · exact max_eq_left (by push_neg at hx; linarith)
  -- choice of X, Y
  obtain ⟨X, Y, hXA, hYA, hX0, hY0, hXY, hcard⟩ := select A w h0A hw0 (fun x _ => hw x) hAw
    (K := 2 * B * Fintype.card G) (by positivity) (by rw [← hsumA]; linarith)
  have hXYA : X + Y ⊆ A := by
    intro s hs
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hs
    exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (hsub x y) (hXY x hx y hy)⟩
  -- the sumset S ⊆ nA
  set S := (n - 1) • A + (X + Y) with hSdef
  have hn1 : n = (n - 1) + 1 := by omega
  have hSn : S ⊆ n • A := by
    intro s hs
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hs
    rw [hn1, succ_nsmul]
    exact Finset.add_mem_add hu (hXYA hv)
  have hSw : ∀ s ∈ S, w s < n := by
    intro s hs
    have := w_lt_on_nsmul hsub hAw (n - 1) s (by rw [← hn1]; exact hSn hs)
    have hc : ((n - 1 : ℕ) : ℝ) + 1 = n := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    linarith
  have hνS : ν ∉ S := fun hs => by linarith [hSw ν hs]
  have hS0 : (0 : G) ∈ S := by
    have := Finset.add_mem_add (zero_mem_nsmul (C := G) h0A (n - 1)) (Finset.add_mem_add hX0 hY0)
    simpa using this
  -- the stabiliser U and the quotient map φ
  set U := AddAction.stabilizer G (S : Set G) with hU
  have hmemU : ∀ g, g ∈ U ↔ g +ᵥ (S : Set G) = S := fun g => AddAction.mem_stabilizer_iff
  have hνU : ν ∉ U := by
    intro hν'
    apply hνS
    have : ν + 0 ∈ (ν +ᵥ (S : Set G)) := Set.vadd_mem_vadd_set hS0
    rw [(hmemU ν).mp hν', add_zero] at this
    exact this
  obtain ⟨m, φ, hm, hφ, hker⟩ := exists_quot_zmod U
  haveI : NeZero m := ⟨hm ▸ U.index_ne_zero_of_finite⟩
  have hkerU : ∀ x, φ x = 0 ↔ x ∈ U := fun x => by rw [← hker]; exact AddMonoidHom.mem_ker.symm
  -- S is saturated
  have hsat : ∀ x s, s ∈ S → φ x = φ s → x ∈ S := by
    intro x s hs hxs
    have hU' : x - s ∈ U := (hkerU _).mp (by rw [map_sub, hxs, sub_self])
    have : (x - s) + s ∈ ((x - s) +ᵥ (S : Set G)) := Set.vadd_mem_vadd_set hs
    rw [(hmemU _).mp hU', sub_add_cancel] at this
    exact this
  -- images
  set A' := A.image φ
  set X' := X.image φ
  set Y' := Y.image φ
  set S' := S.image φ
  have hS' : S' = (n - 1) • A' + (X' + Y') := by
    simp only [S', A', X', Y', hSdef, Finset.image_add, image_nsmul]
  have hA'ne : A'.Nonempty := ⟨0, mem_image.mpr ⟨0, h0A, map_zero φ⟩⟩
  have hXY'ne : (X' + Y').Nonempty := ⟨0, by
    have := Finset.add_mem_add (mem_image_of_mem φ hX0) (mem_image_of_mem φ hY0)
    simpa using this⟩
  have hS'ne : S'.Nonempty := ⟨0, mem_image.mpr ⟨0, hS0, map_zero φ⟩⟩
  -- trivial stabiliser of S'
  have hstab : S'.addStab = 0 := by
    ext c
    rw [Finset.mem_zero]
    constructor
    · intro hc
      rw [Finset.mem_addStab hS'ne] at hc
      obtain ⟨g, rfl⟩ := hφ c
      have hgS : ∀ s ∈ S, g + s ∈ S := by
        intro s hs
        have : φ g + φ s ∈ φ g +ᵥ S' := Finset.vadd_mem_vadd_finset (mem_image_of_mem φ hs)
        rw [hc] at this
        obtain ⟨s', hs', he⟩ := mem_image.mp this
        exact hsat _ s' hs' (by rw [map_add, he])
      have hgS' : g +ᵥ S = S := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          obtain ⟨s, hs, rfl⟩ := Finset.mem_vadd_finset.mp hy
          exact hgS s hs
        · rw [Finset.card_vadd_finset]
      have : g ∈ U := by
        rw [hmemU, ← Finset.coe_vadd_finset, hgS']
      exact (hkerU g).mpr this
    · intro hc; rw [hc]; exact Finset.zero_mem_addStab.mpr hS'ne
  -- the target
  set γ := φ ν
  have hγ0 : γ ≠ 0 := fun h0 => hνU ((hkerU ν).mp h0)
  have hγS' : γ ∉ S' := by
    intro hγ
    obtain ⟨s, hs, he⟩ := mem_image.mp hγ
    exact hνS (hsat ν s hs he.symm)
  -- Kneser
  have k1 := kneser_iter hA'ne hXY'ne (n - 1) (by rw [← hS']; exact hstab)
  rw [← hS'] at k1
  have hstXY : (X' + Y').addStab = 0 := by
    apply stab_right_triv (P := (n - 1) • A') ⟨0, zero_mem_nsmul (mem_image.mpr ⟨0, h0A, map_zero φ⟩) _⟩
    rw [← hS']; exact hstab
  have k2 := kneser_triv hstXY
  have hXY'A' : X' + Y' ⊆ A' := by
    rw [show X' + Y' = (X + Y).image φ by simp [X', Y', Finset.image_add]]
    exact Finset.image_subset_image hXYA
  have k3 := Finset.card_le_card hXY'A'
  have k4 : S'.card + 1 ≤ m := by
    have h1 : S' ⊆ univ.erase γ := fun x hx => mem_erase.mpr ⟨fun h => hγS' (h ▸ hx), mem_univ _⟩
    have := Finset.card_le_card h1
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at this
    have : 0 < m := NeZero.pos m
    omega
  -- fibres: |G| = N m, |X| ≤ N |X'|
  set N := Avg.N φ
  have hNpos : 0 < N := Avg.N_pos
  have hGN : Fintype.card G = m * N := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := φ) (t := univ)
      (fun x _ => mem_coe.mpr (mem_univ _))]
    rw [Finset.sum_congr rfl (fun z _ => show (univ.filter fun a => φ a = z).card = N from
      Avg.fib_card hφ z), sum_const, card_univ, ZMod.card, smul_eq_mul]
  have hfib : ∀ T : Finset G, T.card ≤ N * (T.image φ).card := by
    intro T
    apply Finset.card_le_mul_card_image
    intro z _
    calc _ ≤ (Avg.fib φ z).card := by
          apply Finset.card_le_card
          intro x hx
          exact Avg.mem_fib.mpr (mem_filter.mp hx).2
      _ = N := Avg.fib_card hφ z
  have hcX := hfib X
  have hcY := hfib Y
  set c := X'.card + Y'.card with hc
  set r := A'.card with hr
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hmR : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hc2 : 2 * B * m < c := by
    have h1 : ((X.card + Y.card : ℕ) : ℝ) ≤ ((N * c : ℕ) : ℝ) := by
      exact_mod_cast (show X.card + Y.card ≤ N * c by rw [hc]; nlinarith)
    push_cast at h1
    rw [hGN] at hcard; push_cast at hcard
    have : (N : ℝ) * (2 * B * m) < N * c := by nlinarith
    exact lt_of_mul_lt_mul_left this hNR.le
  have hBm : 1 ≤ B * m := by
    have := hBL U hνU
    rw [← hm, div_le_iff₀ hmR] at this; linarith
  have hc3 : 3 ≤ c := by
    have : (2 : ℝ) < c := by linarith
    have : 2 < c := by exact_mod_cast this
    omega
  have hhigh : 2 * m < c * (n + 3) := by
    have h1 := hB1
    rw [div_le_iff₀ (by positivity)] at h1
    have : (2 * m : ℝ) < c * (n + 3) := by nlinarith
    exact_mod_cast this
  have hlow : (n - 1) * (r - 1) + c ≤ m := by
    have hr1 : 1 ≤ r := Finset.card_pos.mpr hA'ne
    have e1 : (n - 1) * r = (n - 1) * (r - 1) + (n - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega]
      ring
    rw [e1] at k1
    omega
  -- c = r + 1
  have hcr : c = r + 1 := by
    by_contra hne
    have hle : c ≤ r := by omega
    obtain ⟨-, h13⟩ := small_case n r c m hn hc3 hle hlow hhigh
    have hm13 : m ∣ Fintype.card G := ⟨N, hGN⟩
    obtain ⟨x, hx⟩ := hrad 13 (by norm_num) (h13 ▸ hm13)
    apply hγ0
    simp only [γ]
    rw [← hx, map_nsmul]
    subst h13
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hXYeq : X' + Y' = A' := Finset.eq_of_subset_of_card_le hXY'A' (by omega)
  have hnA : n • A' = S' := by
    rw [hS', hXYeq, hn1, succ_nsmul, ← hn1]
  -- the rank classification
  have S0 : Setup m n h B γ A' (Avg.a φ w) := {
    n6 := hn
    hh := hh
    B1 := hB1
    B2 := hB2
    γ0 := hγ0
    rad := by
      intro p hp hpm
      have hpG : p ∣ Fintype.card G := hpm.trans ⟨N, hGN⟩
      obtain ⟨x, hx⟩ := hrad p hp hpG
      simp only [γ]; rw [← hx, map_nsmul]
      exact dvd_val_nsmul hpm (φ x)
    div := by
      intro k hk hnk
      obtain ⟨L, hLi, hL⟩ := index_dvd_sub φ hφ hk
      have hνL : ν ∉ L := fun h' => hnk ((hL ν).mp h')
      exact ⟨hLi ▸ hidx L hνL, hLi ▸ hBL L hνL⟩
    zero := mem_image.mpr ⟨0, h0A, map_zero φ⟩
    avoid := by rw [hnA]; exact hγS'
    stab := by rw [hnA]; exact hstab
    low := by
      show n * (r - 1) + 2 ≤ m
      have hr1 : 1 ≤ r := Finset.card_pos.mpr hA'ne
      have e1 : (n - 1) * (r - 1) + (r - 1) = n * (r - 1) := by
        conv_rhs => rw [hn1]
        ring
      omega
    high := by
      have : ((r : ℕ) : ℝ) + 1 = (c : ℝ) := by rw [hcr]; push_cast; ring
      rw [← hr, this]; exact hc2
    a0 := fun z => Avg.a_nonneg z
    off := by
      intro z hz
      apply Avg.a_off
      intro x hx
      by_contra hlt
      push_neg at hlt
      exact hz (mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hlt⟩, hx⟩)
    H4 := Avg.H4 hφ hw hw0 hsub hwν
    H5 := fun L hL hLA hLs => Avg.H5 hφ hw hw0 hsub hwν L hL (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp (hLA y hy)
      exact ⟨x, rfl, hAw x hx⟩) hLs }
  have hcl := S0.classify
  have htot := Avg.total (φ := φ) (w := w) hφ
  have : ∑ x, Avg.F w x = ∑ x, max 0 (1 - w x) := rfl
  rw [this] at htot
  rw [hGN] at hcon
  push_cast at hcon
  have : (N : ℝ) * ∑ z, Avg.a φ w z ≤ N * (m * B) := mul_le_mul_of_nonneg_left hcl hNR.le
  linarith

end Shortcut.WIN.Ray
