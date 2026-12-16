import Erdos361.Paper.Defs

/-!
# The divisor bound for safe points (paper §4 (2), end of §6, and §10)

* `safe_divisor_gen`: §6, "安全点的除数界", for a source whose labels up to `d` generate.  The
  convexity argument of the paper is replaced by an exact evaluation of the two sums `Φ`
  (`phi_pair_le`); no restriction on the cutoff is needed.
* `safe_divisor`: the same without the generation hypothesis, in the form `h_*(d) ≤ d/(n+1)`.
* `labels_top_of_failure`, `labels_layer_top`: §10, "源的截断标签生成全群".
* `row_short_low`: §10, "底层独占时的短反射".  Since `safe_divisor_gen` holds for every cutoff, the
  ranges `q = 1`, `1 < q < 2` and `q ≥ 2` of the paper are treated uniformly.

The growth formula (1) of §4 enters as the explicit hypothesis `VacancyPhi`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open Erdos361.Final Erdos361.W0Contract
open CoreJiaR7 (InMul RelSource safe)
open CoreJiaR7Counted (L V layer)
open Shortcut.W8UP (labels)

namespace Erdos361.Paper

/-- §4, formula (1): the vacancy up to `T` of an ideal `B` of a generating source `C`. -/
def VacancyPhi : Prop :=
  ∀ (Q : Type) [AddCommGroup Q] [Fintype Q] (C B : Q → Set ℝ) (d T : ℝ),
    RelSource C → 0 < d → labels C d = ⊤ →
    (∀ q, B q ⊆ C q) → (∀ g h s t, s ∈ B g → t ∈ C h → s + t ∈ B (g + h)) →
    (∀ q, MeasurableSet (B q)) → (∀ q t, t ∈ B q → 0 ≤ t) →
    0 < prefixMass B d → 0 ≤ T →
    T - prefixMass B T ≤ d * Phi (prefixMass C d / d) (1 - prefixMass B d / d)

/-! ## Numerical lemmas -/

/-- Evaluation of `Φ_x(u)` when its last positive term has index `K - 1`. -/
private theorem phi_le_of_mem {x u : ℝ} (hx : 0 < x) (K : ℕ) (h1 : ((K : ℝ) - 1) * x ≤ u)
    (h2 : u ≤ K * x) : Phi x u ≤ K * u - K * (K - 1) / 2 * x := by
  have hc : ⌈u / x⌉₊ ≤ K := Nat.ceil_le.mpr ((div_le_iff₀ hx).mpr h2)
  have hs : Phi x u ≤ ∑ j ∈ Finset.range K, max 0 (u - (j : ℝ) * x) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hc) fun _ _ _ => le_max_left _ _
  have he : ∑ j ∈ Finset.range K, max 0 (u - (j : ℝ) * x) =
      ∑ j ∈ Finset.range K, (u - (j : ℝ) * x) := by
    refine Finset.sum_congr rfl fun j hj => max_eq_right ?_
    have hj' : (j : ℝ) + 1 ≤ K := by exact_mod_cast Finset.mem_range.mp hj
    nlinarith
  have hf : ∀ n : ℕ, ∑ j ∈ Finset.range n, (u - (j : ℝ) * x) = n * u - n * (n - 1) / 2 * x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [he, hf] at hs
  exact hs

/-- The sum of the two vacancies is dominated by one of the lines defining `h_*`. -/
theorem phi_pair_le {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) (hx1 : x ≤ 1) :
    ∃ k : ℕ, 1 ≤ k ∧
      Phi x (1 - x) + Phi x (1 - y) ≤ 2 * k - k * (k + 1) * ((x + y) / 2) := by
  have hx : 0 < x := hy.trans_le hyx
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌊1 / x⌋₊ := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by
    rw [hK]; exact Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hx).mpr hx1)
  have hlo : (K : ℝ) * x ≤ 1 := by
    rw [hK]; exact (le_div_iff₀ hx).mp (Nat.floor_le (by positivity))
  have hhi : 1 < ((K : ℝ) + 1) * x := by
    rw [hK]; exact (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one _)
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have e1 := phi_le_of_mem (u := 1 - x) hx K (by linarith) (by linarith)
  rcases le_total (1 - y) (K * x) with h | h
  · have e2 := phi_le_of_mem (u := 1 - y) hx K (by linarith) h
    refine ⟨K, hK1, ?_⟩
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ K) (sub_nonneg.mpr hKR))
      (sub_nonneg.mpr hyx)]
  · have e2 := phi_le_of_mem (u := 1 - y) hx (K + 1) (by push_cast; linarith)
      (by push_cast; linarith)
    push_cast at e2
    by_cases hc : 1 ≤ K * (K + 1) / 2 * (x - y) + (K + 1) * y
    · exact ⟨K, hK1, by nlinarith⟩
    · push Not at hc
      refine ⟨K + 1, by omega, ?_⟩
      push_cast
      have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ K + 1) (sub_nonneg.mpr hKR))
        (sub_nonneg.mpr hyx)
      nlinarith

/-- `h_*(d) ≤ d/(n+1)` when `n d ≤ 1`, from `(k-n)(k-n-1) ≥ 0`. -/
theorem divisor_line_le {d : ℝ} (hd : 0 < d) {n k : ℕ} (hk : 1 ≤ k) (hn : (n : ℝ) * d ≤ 1) :
    (2 * k * d - 1) / (k * (k + 1)) ≤ d / (n + 1) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : (0 : ℝ) ≤ ((k : ℝ) - n) * (k - n - 1) := by
    rcases Nat.lt_or_ge n k with h | h
    · have : (n : ℝ) + 1 ≤ k := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
    · have : (k : ℝ) ≤ n := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  nlinarith [mul_nonneg hd.le key, mul_le_mul_of_nonneg_right hn (by linarith : (0 : ℝ) ≤ n + 1)]

/-- The lines `(2j-q)/(j(j+1))` are largest at `j = ⌊q⌋ + 1`. -/
theorem line_le_floor {q : ℝ} (hq : 0 ≤ q) {j : ℕ} (hj : 1 ≤ j) :
    (2 * j - q) / (j * (j + 1)) ≤
      (2 * ((⌊q⌋₊ : ℝ) + 1) - q) / (((⌊q⌋₊ : ℝ) + 1) * ((⌊q⌋₊ : ℝ) + 2)) := by
  have h1 : (⌊q⌋₊ : ℝ) ≤ q := Nat.floor_le hq
  have h2 : q < (⌊q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one q
  generalize ⌊q⌋₊ = N at h1 h2 ⊢
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  suffices h : 0 ≤ ((j : ℝ) - (N + 1)) * (2 * j * (N + 1) - q * (j + N + 2)) by nlinarith
  rcases lt_trichotomy j (N + 1) with h | h | h
  · have hj' : (j : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp h
    refine mul_nonneg_of_nonpos_of_nonpos (by linarith) ?_
    nlinarith [mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ j + N + 2),
      mul_nonneg (by linarith : (0 : ℝ) ≤ N + 2) (sub_nonneg.mpr hj')]
  · rw [h]; push_cast; simp
  · have hj' : (N : ℝ) + 2 ≤ j := by exact_mod_cast h
    refine mul_nonneg (by linarith) ?_
    nlinarith [mul_le_mul_of_nonneg_right h2.le (by linarith : (0 : ℝ) ≤ j + N + 2),
      mul_nonneg (by linarith : (0 : ℝ) ≤ N + 1) (sub_nonneg.mpr hj')]

/-- The two first-band lines of the envelope: `S(d) ≥ d/(n+3)`, `n = ⌊1/d⌋`. -/
theorem envelope_ge_floor {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    d / ((⌊1 / d⌋₊ : ℝ) + 3) ≤ envelope d := by
  have h1 : (⌊1 / d⌋₊ : ℝ) * d ≤ 1 := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
  have h2 : 1 < ((⌊1 / d⌋₊ : ℝ) + 1) * d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  have h3 : 1 ≤ ⌊1 / d⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hd).mpr hd1)
  obtain ⟨m, hm⟩ : ∃ m, ⌊1 / d⌋₊ = m + 1 := ⟨⌊1 / d⌋₊ - 1, by omega⟩
  rw [hm] at h1 h2 ⊢
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  push_cast at h1 h2 ⊢
  have a := Shortcut.W8UP.envelope_first_gamma m (b := d) (d := d)
    ((le_div_iff₀ (by positivity)).mpr (by linarith))
    ((div_le_iff₀ (by positivity)).mpr (by linarith)) le_rfl
  have b := Erdos361.W0SmallCutoff.first_band_lower (m + 1) hd.le
    (by push_cast; exact (div_le_iff₀ (by positivity)).mpr (by linarith))
  push_cast at b
  rcases le_total (d * ((m + 2) * (m + 3))) (m + 4) with h | h
  · refine le_trans ?_ b
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · refine le_trans ?_ a
    rw [div_le_iff₀ (by positivity), sub_mul, div_mul_eq_mul_div, le_sub_iff_add_le,
      ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    linarith

/-! ## The divisor bound -/

section Divisor
variable {Q : Type} [AddCommGroup Q] [Fintype Q]

private theorem safe_meas {M : Q → Set ℝ} (hM : RelSource M) (η g : Q) :
    MeasurableSet (safe M η g) := CoreJiaR7Counted.safe_measurable hM g

/-- **§6, divisor bound for safe points**, generating case (any positive cutoff). -/
theorem safe_divisor_gen (hVac : VacancyPhi) {M : Q → Set ℝ} (hM : RelSource M) {η : Q} {d : ℝ}
    (hd : 0 < d) (hJ : 0 < prefixMass (safe M η) d) (hgen : labels M d = ⊤) :
    ∃ k : ℕ, 1 ≤ k ∧ (prefixMass M d + prefixMass (safe M η) d) / 2 ≤
      (2 * k * d - 1) / (k * (k + 1)) := by
  have hle : prefixMass (safe M η) d ≤ prefixMass M d :=
    CoreJiaR7Counted.prefixMass_mono_set (CoreJiaR7.safe_subset M η) d
  have h1 := hVac Q M M d 1 hM hd hgen (fun _ => subset_rfl) hM.additive
    (fun q => (hM.closed q).measurableSet) hM.nonneg (hJ.trans_le hle) zero_le_one
  have h2 := hVac Q M (safe M η) d 1 hM hd hgen (CoreJiaR7.safe_subset M η)
    (fun _ _ _ _ hs ht => CoreJiaR7.safe_add hM hs ht) (safe_meas hM η)
    (fun q t ht => hM.nonneg q t ht.1) hJ zero_le_one
  have h3 := CoreJiaR7Counted.reflect_pair (safe_meas hM η)
    (fun q => (hM.closed q).measurableSet) zero_le_one η
    (fun h a b ha hb _ _ hab => ha.2 (by rwa [show 1 - a = b by linarith]))
  obtain ⟨k, hk, hp⟩ := phi_pair_le (x := prefixMass M d / d) (y := prefixMass (safe M η) d / d)
    (div_pos hJ hd) (div_le_div_of_nonneg_right hle hd.le)
    ((div_le_one hd).mpr (CoreJiaR7Counted.prefixMass_le_self M hd.le))
  refine ⟨k, hk, ?_⟩
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [le_div_iff₀ (by positivity)]
  have h4 := mul_le_mul_of_nonneg_left hp hd.le
  have e : d * (2 * k - k * (k + 1) * ((prefixMass M d / d + prefixMass (safe M η) d / d) / 2)) =
      2 * k * d - (prefixMass M d + prefixMass (safe M η) d) / 2 * (k * (k + 1)) := by
    field_simp
  rw [e] at h4
  linarith

/-- **§6, divisor bound for safe points**, target among the labels. -/
theorem safe_divisor_mem (hVac : VacancyPhi) {M : Q → Set ℝ} (hM : RelSource M) {η : Q} {d : ℝ}
    (hd : 0 < d) (hJ : 0 < prefixMass (safe M η) d) {n : ℕ} (hn : (n : ℝ) * d ≤ 1)
    (hη : η ∈ labels M d) :
    (prefixMass M d + prefixMass (safe M η) d) / 2 ≤ d / ((n + 1) * (labels M d).index) := by
  classical
  set K := labels M d with hK
  let _ : Fintype K := Fintype.ofFinite K
  have hs : ∀ g, (M g ∩ Icc 0 d).Nonempty → g ∈ K := fun g ⟨t, ht, htd⟩ =>
    Shortcut.W8UP.labels_mem ht htd
  have e1 := Shortcut.W8UP.restrict_mass' K hs
  have e2 := Shortcut.W8UP.restrict_mass' K (X := safe M η) (d := d)
    fun g ⟨t, ht, htd⟩ => hs g ⟨t, ht.1, htd⟩
  have hi := Shortcut.W8UP.one_le_index K
  have e3 : (fun k : K => safe M η k) = safe (fun k : K => M k) (⟨η, hη⟩ : K) := by
    funext k; ext t; simp [safe]
  rw [e3] at e2
  obtain ⟨k, hk, h⟩ := safe_divisor_gen hVac (Shortcut.W8UP.restrict_rel hM K)
    (η := (⟨η, hη⟩ : K)) hd (by rw [e2]; positivity) (AddSubgroup.closure_preimage_eq_top _)
  rw [e1, e2] at h
  have h' := h.trans (divisor_line_le hd hk hn)
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  rw [le_div_iff₀ hn1] at h'
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Target outside the labels: the index bound. -/
theorem safe_divisor_notMem {M : Q → Set ℝ} {η : Q} {d : ℝ} (hd : 0 ≤ d) :
    (prefixMass M d + prefixMass (safe M η) d) / 2 ≤ d / (labels M d).index := by
  have h1 := CoreJiaOrdinaryThird.support_capacity (Ω := M) (labels M d) hd
    (fun g hg => AddSubgroup.subset_closure hg)
  have h2 : prefixMass (safe M η) d ≤ prefixMass M d :=
    CoreJiaR7Counted.prefixMass_mono_set (CoreJiaR7.safe_subset M η) d
  linarith

/-- **§6, divisor bound for safe points.** -/
theorem safe_divisor (hVac : VacancyPhi) {M : Q → Set ℝ} (hM : RelSource M) {η : Q} {d : ℝ}
    (hd : 0 < d) (hJ : 0 < prefixMass (safe M η) d) {n : ℕ} (hn : (n : ℝ) * d ≤ 1) :
    (η ∈ labels M d → (prefixMass M d + prefixMass (safe M η) d) / 2 ≤
      d / ((n + 1) * (labels M d).index)) ∧
    (η ∉ labels M d → (prefixMass M d + prefixMass (safe M η) d) / 2 ≤
      d / (labels M d).index) :=
  ⟨safe_divisor_mem hVac hM hd hJ hn, fun _ => safe_divisor_notMem hd.le⟩

end Divisor

/-! ## §10: the labels of a counterexample generate -/

section Failure
variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

/-- §10: the labels up to `d` of a source violating the budget generate `G`. -/
theorem labels_top_of_failure (hVac : VacancyPhi) {M : G → Set ℝ} {ν : G} {d B : ℝ}
    (hP : Pays ν d B) (hd : 0 < d) (hd3 : d < 1 / 3) (hM : RelSource M)
    (hJ : 0 < prefixMass (safe M ν) d)
    (hfail : 2 * B < prefixMass M d + prefixMass (safe M ν) d) : labels M d = ⊤ := by
  by_contra hne
  obtain ⟨h1, h2⟩ := safe_divisor hVac hM (η := ν) hd hJ (n := ⌊1 / d⌋₊)
    ((le_div_iff₀ hd).mp (Nat.floor_le (by positivity)))
  by_cases hν : ν ∈ labels M d
  · have hi : (2 : ℝ) ≤ (labels M d).index := by
      have h0 := (labels M d).index_ne_zero_of_finite
      have h1 : (labels M d).index ≠ 1 := fun h => hne (AddSubgroup.index_eq_one.mp h)
      exact_mod_cast (by omega : 2 ≤ (labels M d).index)
    have hn : (1 : ℝ) ≤ ⌊1 / d⌋₊ := by
      exact_mod_cast Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hd).mpr (by linarith))
    have h3 : d / (((⌊1 / d⌋₊ : ℝ) + 1) * (labels M d).index) ≤ d / ((⌊1 / d⌋₊ : ℝ) + 3) :=
      div_le_div_of_nonneg_left hd.le (by positivity) (by nlinarith)
    linarith [h1 hν, envelope_ge_floor hd (by linarith), hP.env]
  · linarith [h2 hν, hP.index _ hν]

/-- Generation passes to the bottom layer of a quotient. -/
theorem labels_layer_top {π : G →+ H} (hπ : Function.Surjective π) {M : G → Set ℝ} {d : ℝ}
    (h : labels M d = ⊤) : labels (layer π M 0) d = ⊤ := by
  rw [eq_top_iff]
  have hle : labels M d ≤ (labels (layer π M 0) d).comap π := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro g ⟨t, ht, htd⟩
    exact Shortcut.W8UP.labels_mem
      ((CoreJiaR7Counted.mem_layer_zero_iff π M (π g) t).mpr ⟨g, rfl, ht⟩) htd
  intro y _
  obtain ⟨g, rfl⟩ := hπ y
  exact hle (h ▸ AddSubgroup.mem_top g)

/-- **§10, short reflection for `q = r/p ≥ 1`** (field `short_low` of `LowRows`).  Only the
generation of the quotient by the bottom layer is used: neither the budget, nor cyclicity, nor
`3 ≤ p`, nor `1 ≤ q` is needed. -/
theorem row_short_low (hVac : VacancyPhi) {π : G →+ H} {M : G → Set ℝ} {ν : G} {d : ℝ}
    (hp : (Nat.card π.ker).Prime) (hM : RelSource M) (hd : 0 < d)
    (hν : InMul (Nat.card π.ker) ν) (hgen : labels (layer π M 0) d = ⊤)
    (hV : 0 < V π M ν d 0) :
    L π M d 0 / d + V π M ν d 0 / d ≤
      2 * (2 * ((⌊1 / d / (Nat.card π.ker : ℝ)⌋₊ : ℝ) + 1) - 1 / d / (Nat.card π.ker : ℝ)) /
        (((⌊1 / d / (Nat.card π.ker : ℝ)⌋₊ : ℝ) + 1) *
          ((⌊1 / d / (Nat.card π.ker : ℝ)⌋₊ : ℝ) + 2)) := by
  obtain ⟨g₁, hg₁⟩ := hν
  have hpR : (0 : ℝ) < Nat.card π.ker := by exact_mod_cast hp.pos
  set p : ℝ := (Nat.card π.ker : ℝ) with hpdef
  set τ : ℝ := 1 / p with hτdef
  have hτ : 0 < τ := by positivity
  -- the bottom layer in the unit of time `1/p`
  set X : H → Set ℝ := fun h => (fun x => τ * x) ⁻¹' layer π M 0 h with hX
  set Y : H → Set ℝ := fun h => (fun x => τ * x) ⁻¹' layer π (safe M ν) 0 h with hY
  have hXrel : RelSource X := Shortcut.W8UP.scaled_rel (Shortcut.W8UP.layer_rel hM hp) hτ
  have hXm : prefixMass X (d / τ) = L π M d 0 / τ := CoreJiaR7Counted.prefixMass_scaled _ hτ d
  have hYm : prefixMass Y (d / τ) = V π M ν d 0 / τ := CoreJiaR7Counted.prefixMass_scaled _ hτ d
  have hYsafe : ∀ h, Y h ⊆ safe X (π g₁) h := by
    intro h t ht
    refine ⟨CoreJiaR7Counted.layer_mono_source π (CoreJiaR7.safe_subset M ν) 0 h ht, fun hc => ?_⟩
    refine CoreJiaR7Counted.short_point hM hp.pos hg₁ ht ?_
    have hc' : τ * (1 - t) ∈ layer π M 0 (π g₁ - h) := hc
    rwa [mul_sub, mul_one] at hc'
  have hmono := CoreJiaR7Counted.prefixMass_mono_set hYsafe (d / τ)
  rw [hYm] at hmono
  have hgen' : labels X (d / τ) = ⊤ := by
    rw [eq_top_iff, ← hgen]
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro h ⟨t, ht, ht0, htd⟩
    refine Shortcut.W8UP.labels_mem (t := t / τ) ?_
      ⟨div_nonneg ht0 hτ.le, div_le_div_of_nonneg_right htd hτ.le⟩
    change τ * (t / τ) ∈ layer π M 0 h
    rwa [mul_div_cancel₀ t hτ.ne']
  obtain ⟨k, hk, h⟩ := safe_divisor_gen hVac hXrel (η := π g₁) (div_pos hd hτ)
    ((div_pos hV hτ).trans_le hmono) hgen'
  rw [hXm] at h
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hline := line_le_floor (q := 1 / d / p) (by positivity) hk
  have h1 : (L π M d 0 / τ + V π M ν d 0 / τ) / 2 ≤ (2 * k * (d / τ) - 1) / (k * (k + 1)) := by
    linarith
  have h2 : L π M d 0 / d + V π M ν d 0 / d ≤ 2 * ((2 * k - 1 / d / p) / (k * (k + 1))) := by
    have e1 : L π M d 0 / d + V π M ν d 0 / d =
        2 * (τ / d) * ((L π M d 0 / τ + V π M ν d 0 / τ) / 2) := by field_simp
    have e2 : 2 * ((2 * k - 1 / d / p) / (k * (k + 1))) =
        2 * (τ / d) * ((2 * k * (d / τ) - 1) / (k * (k + 1))) := by
      rw [hτdef]; field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  rw [mul_div_assoc]
  linarith

end Failure

end Erdos361.Paper
end
