import Erdos361.Paper.Defs

/-!
# From vacancies to the index bound, and the reflection gaps

Paper (E361_Unified): §4, "从空缺到除数界", formula (1), and §7, "反射缺口".

* elementary facts about `Phi x u = ∑_{j ≥ 0} (u - j x)₊`;
* `vacancy_phi`: formula (1) for a source `C` whose labels on `[0,d]` generate, and a family
  `B ⊆ C` with `B + C ⊆ B`;
* `row_beta_*`: the five facts about the vacancies `β i = (1 - μ(X_i;1)) / d` which are fields of
  `Rows`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open Erdos361.Final Erdos361.W0Contract
open CoreJia.RealFiniteGrowth (mass)
open CoreJia.MultiSourceAlgebra (sumFamilies)
open CoreJiaR7 (RelSource safe)
open CoreJiaR7Counted

namespace Erdos361.Paper

/-! ## Elementary facts about `Phi` -/

theorem Phi_eq_sum {x u : ℝ} (hx : 0 < x) {N : ℕ} (hN : u ≤ N * x) :
    Phi x u = ∑ j ∈ Finset.range N, max 0 (u - j * x) := by
  unfold Phi
  refine Finset.sum_subset (Finset.range_mono (Nat.ceil_le.mpr ((div_le_iff₀ hx).mpr hN)))
    fun j _ hj => ?_
  rw [Finset.mem_range, not_lt] at hj
  exact max_eq_left (by linarith [(div_le_iff₀ hx).mp (Nat.ceil_le.mp hj)])

theorem Phi_nonneg (x u : ℝ) : 0 ≤ Phi x u := Finset.sum_nonneg fun _ _ => le_max_left _ _

theorem Phi_of_nonpos {x u : ℝ} (hx : 0 < x) (hu : u ≤ 0) : Phi x u = 0 := by
  rw [Phi_eq_sum hx (N := 0) (by simpa using hu), Finset.sum_range_zero]

/-- Every finite partial sum is at most `Phi`. -/
theorem sum_le_Phi {x : ℝ} (hx : 0 < x) (u : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, max 0 (u - j * x) ≤ Phi x u := by
  have h : u ≤ (max N ⌈u / x⌉₊ : ℕ) * x :=
    (div_le_iff₀ hx).mp ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _))
  rw [Phi_eq_sum hx h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
    fun _ _ _ => le_max_left _ _

theorem Phi_mono {x : ℝ} (hx : 0 < x) : Monotone (Phi x) := fun u u' h => by
  refine le_trans ?_ (sum_le_Phi hx u' ⌈u / x⌉₊)
  exact Finset.sum_le_sum fun j _ => max_le_max le_rfl (by linarith)

theorem Phi_anti {x x' : ℝ} (hx : 0 < x) (h : x ≤ x') (u : ℝ) : Phi x' u ≤ Phi x u := by
  refine le_trans ?_ (sum_le_Phi hx u ⌈u / x'⌉₊)
  exact Finset.sum_le_sum fun j _ => max_le_max le_rfl
    (by linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) j)])

theorem Phi_two {x u : ℝ} (hx : 0 < x) (h : u ≤ 2 * x) :
    Phi x u = max 0 u + max 0 (u - x) := by
  rw [Phi_eq_sum hx (N := 2) (by exact_mod_cast h)]
  simp [Finset.sum_range_succ]

/-- Homogeneity of the partial sums. -/
theorem sum_scale {d : ℝ} (hd : 0 < d) (x u : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, max 0 (u - j * x) =
      d * ∑ j ∈ Finset.range N, max 0 (u / d - j * (x / d)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_max_of_nonneg _ _ hd.le, mul_zero]
  congr 1
  field_simp

/-! ## Formula (1) -/

section vacancy
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- The vacancy `t - μ(D;t)` is nondecreasing in `t`. -/
theorem vacancy_mono (D : Q → Set ℝ) {s t : ℝ} (h : s ≤ t) :
    s - prefixMass D s ≤ t - prefixMass D t := by
  have _ : Nonempty Q := ⟨0⟩
  linarith [CoreJia.prefixMass_increment D h]

omit [AddCommGroup Q] in
private theorem mass_le_prefix {K B : Q → Set ℝ} {t : ℝ} (h : ∀ q, K q ⊆ B q ∩ Icc 0 t) :
    mass K ≤ prefixMass B t := by
  unfold mass prefixMass intervalMass
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun g _ =>
    ENNReal.toReal_mono (CoreJia.intervalMass_finite _ _) (measure_mono (h g))) (Nat.cast_nonneg _)

omit [Fintype Q] in
private theorem sums_absorb [DecidableEq Q] {B E K : Q → Set ℝ} {ρ : ℝ}
    (hadd : ∀ g h s t, s ∈ B g → t ∈ E h → s + t ∈ B (g + h))
    (hE : ∀ q, E q ⊆ Icc 0 ρ) (hK : ∀ q, K q ⊆ B q ∩ Icc 0 ρ) (k : ℕ) :
    ∀ q, sumFamilies (List.replicate k E ++ [K]) q ⊆ B q ∩ Icc 0 (((k + 1 : ℕ) : ℝ) * ρ) := by
  induction k with
  | zero =>
    intro q x hx
    obtain ⟨g, y, hy, z, hz, hyz⟩ := mem_iUnion.mp hx
    have hyz' : y + z = x := hyz
    subst hyz'
    simp only [sumFamilies] at hz
    split_ifs at hz with hq
    · rw [mem_singleton_iff] at hz
      obtain rfl : q = g := sub_eq_zero.mp hq
      subst hz
      simpa using hK _ hy
    · exact absurd hz (notMem_empty z)
  | succ k ih =>
    intro q x hx
    rw [List.replicate_succ, List.cons_append] at hx
    obtain ⟨g, y, hy, z, hz, hyz⟩ := mem_iUnion.mp hx
    have hyz' : y + z = x := hyz
    subst hyz'
    have hz' := ih _ hz
    have hy' := hE g hy
    refine ⟨?_, add_nonneg hy'.1 hz'.2.1, ?_⟩
    · have := hadd _ _ _ _ hz'.1 hy
      rwa [sub_add_cancel, add_comm] at this
    · have h1 := hy'.2
      have h2 := hz'.2.2
      push_cast at h2 ⊢
      linarith

/-- The growth estimate behind (1), with the true maximal time `ρ` of `C[d]` already relaxed to
`d`, for a compact part `K` of `B[d]`. -/
private theorem growth_sum [DecidableEq Q] {E K : Q → Set ℝ} {ρ d : ℝ} (hρ : 0 < ρ) (hρd : ρ ≤ d)
    (hEc : ∀ q, IsCompact (E q)) (hKc : ∀ q, IsCompact (K q)) (hE : ∀ q, E q ⊆ Icc 0 ρ)
    (hK : ∀ q, K q ⊆ Icc 0 ρ) (h0 : (0 : ℝ) ∈ E 0) {σ : Q} (hσ : ρ ∈ E σ)
    (hgen : AddSubgroup.closure {q | (E q).Nonempty} = ⊤) (hne : ∃ q, (K q).Nonempty) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * ρ - mass (sumFamilies (List.replicate k E ++ [K])) ≤
      ∑ j ∈ Finset.range (k + 1), max 0 (d - mass K - j * mass E) := by
  induction k with
  | zero =>
    have h1 : mass (sumFamilies [K]) = mass K := by
      rw [CoreJia.MultiSourceAlgebra.sumFamilies_singleton]
    have h2 := le_max_right 0 (d - mass K)
    simp only [List.replicate_zero, List.nil_append, zero_add, Finset.sum_range_one,
      Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, sub_zero]
    linarith
  | succ k ih =>
    have h := CoreJia.MultiSourceGrowth.mixed_repeated_increment hρ E K hEc hKc hE hK h0 hσ hgen
      hne k
    rw [Finset.sum_range_succ]
    have h3 : ρ - min ρ (mass K + ((k + 1 : ℕ) : ℝ) * mass E) ≤
        max 0 (d - mass K - ((k + 1 : ℕ) : ℝ) * mass E) := by
      rcases min_cases ρ (mass K + ((k + 1 : ℕ) : ℝ) * mass E) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
      · simp
      · exact le_max_of_le_right (by linarith)
    have e : ((k + 1 + 1 : ℕ) : ℝ) * ρ = ((k + 1 : ℕ) : ℝ) * ρ + ρ := by push_cast; ring
    rw [e]
    linarith

/-- **Formula (1)** of §4. -/
theorem vacancy_phi {C B : Q → Set ℝ} (hC : RelSource C) {d : ℝ} (hd : 0 < d)
    (hgen : Shortcut.W8UP.labels C d = ⊤) (hx : 0 < prefixMass C d)
    (hBm : ∀ q, MeasurableSet (B q)) (hBC : ∀ q, B q ⊆ C q)
    (hadd : ∀ g h s t, s ∈ B g → t ∈ C h → s + t ∈ B (g + h))
    (hy : 0 < prefixMass B d) (T : ℝ) :
    T - prefixMass B T ≤ d * Phi (prefixMass C d / d) (1 - prefixMass B d / d) := by
  classical
  have _ : Nonempty Q := ⟨0⟩
  have hTc : IsCompact (⋃ q, C q ∩ Icc 0 d) :=
    isCompact_iUnion fun q => isCompact_Icc.inter_left (hC.closed q)
  obtain ⟨ρ, hρm, hρ⟩ := hTc.exists_isGreatest
    ⟨0, mem_iUnion.mpr ⟨0, hC.origin, le_rfl, hd.le⟩⟩
  obtain ⟨σ, hσ, hρ0, hρd⟩ := mem_iUnion.mp hρm
  set E : Q → Set ℝ := fun q => C q ∩ Icc 0 d with hE
  have hEρ : ∀ q, E q ⊆ Icc 0 ρ := fun q x hx => ⟨hx.2.1, hρ (mem_iUnion.mpr ⟨q, hx⟩)⟩
  have hxE : mass E = prefixMass C d := rfl
  have hρpos : 0 < ρ := by
    have h1 : mass E ≤ prefixMass C ρ := mass_le_prefix fun q x hx => ⟨hx.1, hEρ q hx⟩
    linarith [prefixMass_le_self C hρ0]
  obtain ⟨k, hk⟩ := exists_nat_ge (T / ρ)
  have hkT : T ≤ ((k + 1 : ℕ) : ℝ) * ρ := by
    rw [div_le_iff₀ hρpos] at hk
    push_cast
    linarith
  set x := prefixMass C d with hxdef
  set y := prefixMass B d with hydef
  -- the estimate with an error `(k+1) ε`
  have key : ∀ ε, 0 < ε → ε < y → T - prefixMass B T ≤
      ∑ j ∈ Finset.range (k + 1), max 0 (d - y - j * x) + ((k + 1 : ℕ) : ℝ) * ε := by
    intro ε hε hεy
    obtain ⟨K, hKB, hKc, hKm⟩ := inner_compact hBm d hε
    have hKρ : ∀ q, K q ⊆ Icc 0 ρ := fun q t ht => hEρ q ⟨hBC q (hKB q ht).1, (hKB q ht).2⟩
    have hne : ∃ q, (K q).Nonempty := exists_nonempty_of_mass_pos (by linarith)
    have h1 := growth_sum hρpos hρd (fun q => isCompact_Icc.inter_left (hC.closed q)) hKc hEρ hKρ
      ⟨hC.origin, le_rfl, hd.le⟩ (σ := σ) ⟨hσ, hρ0, hρd⟩ hgen hne k
    have h2 := mass_le_prefix (sums_absorb (B := B) (E := E) (K := K)
      (fun g h s t hs ht => hadd g h s t hs ht.1) hEρ
      (fun q t ht => ⟨(hKB q ht).1, hKρ q ht⟩) k)
    have h3 := vacancy_mono B hkT
    have h4 : ∑ j ∈ Finset.range (k + 1), max 0 (d - mass K - j * mass E) ≤
        ∑ j ∈ Finset.range (k + 1), (max 0 (d - y - j * x) + ε) := by
      refine Finset.sum_le_sum fun j _ => max_le ?_ ?_
      · linarith [le_max_left 0 (d - y - j * x)]
      · rw [hxE]
        linarith [le_max_right 0 (d - y - j * x)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
    linarith
  have hlim : T - prefixMass B T ≤ ∑ j ∈ Finset.range (k + 1), max 0 (d - y - j * x) := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hk0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have h := key (min (δ / ((k + 1 : ℕ) : ℝ)) (y / 2)) (lt_min (by positivity) (by linarith))
      (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    have h5 := mul_le_mul_of_nonneg_left (min_le_left (δ / ((k + 1 : ℕ) : ℝ)) (y / 2)) hk0.le
    rw [mul_div_cancel₀ _ hk0.ne'] at h5
    linarith
  refine hlim.trans ?_
  rw [sum_scale hd, sub_div, div_self hd.ne']
  exact mul_le_mul_of_nonneg_left (sum_le_Phi (div_pos hx hd) _ _) hd.le

/-- The complement of a family fills the vacancy. -/
private theorem prefixMass_compl {X : Q → Set ℝ} (hX : ∀ q, MeasurableSet (X q)) {t : ℝ}
    (ht : 0 ≤ t) : prefixMass (fun q => (X q)ᶜ) t = t - prefixMass X t := by
  have hc : (0 : ℝ) < Fintype.card Q := by
    have _ : Nonempty Q := ⟨0⟩
    exact_mod_cast Fintype.card_pos
  have h : ∀ q, intervalMass (X q)ᶜ t = t - intervalMass (X q) t := by
    intro q
    have h1 := measure_inter_add_sdiff (μ := volume) (Icc (0 : ℝ) t) (hX q)
    have e : Icc (0 : ℝ) t \ X q = (X q)ᶜ ∩ Icc 0 t := by
      rw [sdiff_eq, inter_comm]
    rw [e, inter_comm] at h1
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add (CoreJia.intervalMass_finite _ _) (CoreJia.intervalMass_finite _ _),
      Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ht] at h2
    unfold intervalMass
    linarith
  unfold prefixMass
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- If `(c, η)` is not in `X + Y` then `c ≤ b_X(t) + b_Y(t)` for every `t ≥ c`. -/
theorem vacancy_of_hole {X Y : Q → Set ℝ} (hX : ∀ q, MeasurableSet (X q))
    (hY : ∀ q, MeasurableSet (Y q)) {c t : ℝ} (hc : 0 ≤ c) (hct : c ≤ t) (η : Q)
    (hno : ∀ q a b, a ∈ X q → b ∈ Y (η - q) → a + b ≠ c) :
    c ≤ (t - prefixMass X t) + (t - prefixMass Y t) := by
  have h := reflect_pair hX hY hc η fun q a b ha hb _ _ hab => hno q a b ha hb hab
  linarith [vacancy_mono X hct, vacancy_mono Y hct]

end vacancy

/-! ## The reflection gaps `β i` -/

section rows
variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]
variable {π : G →+ H} {M : G → Set ℝ} {ν : G} {d : ℝ}

theorem row_beta_nonneg (hd : 0 < d) (i : ℕ) : 0 ≤ (1 - prefixMass (layer π M i) 1) / d :=
  div_nonneg (sub_nonneg.mpr (prefixMass_le_self _ zero_le_one)) hd.le

theorem row_beta_mono (hd : 0 < d) :
    Monotone fun i : ℕ => (1 - prefixMass (layer π M i) 1) / d := fun _ _ hij =>
  div_le_div_of_nonneg_right
    (sub_le_sub_left (prefixMass_mono_set (fun h => layer_anti π M hij h) 1) 1) hd.le

theorem row_beta_le (hp : (Nat.card π.ker).Prime) (hM : RelSource M) (hd : 0 < d)
    (hgen : Shortcut.W8UP.labels (layer π M 0) d = ⊤) (i : ℕ) (hi : 0 < L π M d i / d) :
    (1 - prefixMass (layer π M i) 1) / d ≤ Phi (L π M d 0 / d) (1 - L π M d i / d) := by
  have hi' : 0 < L π M d i := (div_pos_iff_of_pos_right hd).mp hi
  have h := vacancy_phi (Shortcut.W8UP.layer_rel hM hp) hd hgen
    (hi'.trans_le (L_anti (Nat.zero_le i))) (B := layer π M i)
    (fun q => (C_closed hM i q).measurableSet) (fun q => layer_anti π M (Nat.zero_le i) q)
    (fun _ _ _ _ hs ht => layer_add_zero π hM.additive hs ht) hi' 1
  rw [div_le_iff₀ hd, mul_comm]
  exact h

theorem row_beta_add (hp : (Nat.card π.ker).Prime) (hM : RelSource M) (hd : 0 < d) (i j : ℕ)
    (hij : i + j ≤ Nat.card π.ker - 1) :
    (1 - prefixMass (layer π M (i + j)) 1) / d ≤
      (1 - prefixMass (layer π M i) 1) / d + (1 - prefixMass (layer π M j) 1) / d := by
  have hm : ∀ i q, MeasurableSet (layer π M i q) := fun i q => (C_closed hM i q).measurableSet
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ hd.le
  rw [← prefixMass_compl (hm (i + j)) zero_le_one]
  have h0 : ∀ i, 0 ≤ 1 - prefixMass (layer π M i) 1 := fun i =>
    sub_nonneg.mpr (prefixMass_le_self _ zero_le_one)
  rcases le_or_gt (prefixMass (fun q => (layer π M (i + j) q)ᶜ) 1) 0 with h | h
  · linarith [h0 i, h0 j]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨g, t, ht, ht1, hte⟩ := near_top h zero_le_one hε
  have h1 := prefixMass_le_self (fun q => (layer π M (i + j) q)ᶜ) ht1.1
  have h2 := vacancy_of_hole (hm i) (hm j) ht1.1 ht1.2 g fun q a b ha hb hab => ht (by
    have := layer_add π hp hM.additive ha hb
    rwa [min_eq_left hij, hab, add_sub_cancel] at this)
  linarith

theorem row_beta_reflect (hp : (Nat.card π.ker).Prime) (hM : RelSource M) (hd : 0 < d)
    (hd2 : d ≤ 1 / 2) (i j k : ℕ) (hj : 0 < V π M ν d j / d)
    (hijk : i + j + k = Nat.card π.ker - 1) :
    1 / d - 1 + V π M ν d j / d ≤
      (1 - prefixMass (layer π M i) 1) / d + (1 - prefixMass (layer π M k) 1) / d := by
  have hm : ∀ i q, MeasurableSet (layer π M i q) := fun i q => (C_closed hM i q).measurableSet
  have hj' : 0 < V π M ν d j := (div_pos_iff_of_pos_right hd).mp hj
  have e : 1 / d - 1 + V π M ν d j / d = (1 - d + V π M ν d j) / d := by field_simp
  rw [e, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hd.le
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨h₀, s, hs, hs0, hsd, hse⟩ := near_bottom hj' hd.le hε
  have hV : prefixMass (layer π (safe M ν) j) d = V π M ν d j := rfl
  rw [hV] at hse
  have h2 := vacancy_of_hole (hm i) (hm k) (c := 1 - s) (t := 1) (by linarith) (by linarith)
    (π ν - h₀) fun q a b ha hb hab => inclusion π M ν hs (by
      have := layer_add π hp hM.additive ha hb
      rwa [min_eq_left (by omega), hab, add_sub_cancel,
        show i + k = Nat.card π.ker - 1 - j by omega] at this)
  linarith

end rows

end Erdos361.Paper
end
