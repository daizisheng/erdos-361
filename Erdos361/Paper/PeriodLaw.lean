import Erdos361.Paper.Period
import Mathlib.Probability.UniformOn
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# The limiting distribution (`cor:period` (iii))

`lawUpTo N x` is the law of `x n` when `n` is uniform on `{1, …, N+1}`.  For
`x n = F_c(n)/n - (c - 1/2)₊` these laws converge weakly, as `N → ∞`, to a probability measure with
distribution function `0` for `t < S(d)` and `1/L(t)` for `t ≥ S(d)`.
-/

set_option autoImplicit false
noncomputable section
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations Filter MeasureTheory Topology
open scoped BoundedContinuousFunction
namespace Erdos361.Paper

/-- The law of `x n` for `n` uniform on `{1, …, N+1}`. -/
def lawUpTo (N : ℕ) (x : ℕ → ℝ) : ProbabilityMeasure ℝ :=
  ⟨(ProbabilityTheory.uniformOn (Set.Icc 1 (N + 1))).map x, by
    have : IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.Icc 1 (N + 1))) :=
      ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.finite_Icc 1 (N + 1)) ⟨1, by simp⟩
    infer_instance⟩

theorem lawUpTo_integral (N : ℕ) (x : ℕ → ℝ) (f : ℝ →ᵇ ℝ) :
    ∫ t, f t ∂(lawUpTo N x : Measure ℝ) =
      ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (N + 1), f (x (i + 1)) := by
  have hm : Measurable x := measurable_of_countable x
  change ∫ t, f t ∂((ProbabilityTheory.uniformOn (Set.Icc 1 (N + 1))).map x) = _
  rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
  have e : ProbabilityTheory.uniformOn (Set.Icc 1 (N + 1)) =
      ((N + 1 : ℕ) : ENNReal)⁻¹ • (Measure.count.restrict (Set.Icc 1 (N + 1)) : Measure ℕ) := by
    unfold ProbabilityTheory.uniformOn ProbabilityTheory.cond
    congr 2
    rw [← Finset.coe_Icc, Measure.count_apply_finset, Nat.card_Icc, Nat.add_sub_cancel]
  rw [e, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    ← Finset.coe_Icc, setIntegral_finset _ (by
      rw [← (Finset.Icc 1 (N + 1) : Set ℕ).biUnion_of_singleton]
      exact integrableOn_finset_iUnion.mpr fun i _ => by simp)]
  congr 1
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun i => f (x i)) 0 (N + 1) 1]
  rfl

/-- Averages of a periodic sequence. -/
theorem tendsto_average_periodic {h : ℕ → ℝ} {L : ℕ} (hL : 0 < L) (hp : Function.Periodic h L) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, h i) atTop
      (𝓝 ((L : ℝ)⁻¹ * ∑ i ∈ Finset.range L, h i)) := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  set H := ∑ i ∈ Finset.range L, h i with hH
  set E : ℕ → ℝ := fun N => ∑ i ∈ Finset.range N, h i - N * ((L : ℝ)⁻¹ * H) with hE
  have hshift : ∀ N, ∑ i ∈ Finset.range (N + L), h i = ∑ i ∈ Finset.range N, h i + H := by
    intro N
    induction N with
    | zero => simp [hH]
    | succ N ih =>
      rw [show N + 1 + L = N + L + 1 by ring, Finset.sum_range_succ, ih, Finset.sum_range_succ,
        hp N]
      ring
  have hEp : Function.Periodic E L := by
    intro N
    simp only [hE]
    rw [hshift]; push_cast; field_simp; ring
  set C := ∑ j ∈ Finset.range L, |E j| with hC
  have hbound : ∀ N, |E N| ≤ C := by
    intro N
    rw [← hEp.map_mod_nat N]
    exact Finset.single_le_sum (f := fun j => |E j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.mod_lt N hL))
  have h0 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * E N) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_) (tendsto_const_div_atTop_nhds_zero_nat C)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hbound N) (by positivity)
  have h1 := h0.add_const ((L : ℝ)⁻¹ * H)
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [hE]; field_simp; ring

/-- Two sequences with `x n - y n → 0`, `y` bounded: `f (x n) - f (y n) → 0`. -/
theorem tendsto_sub_of_bounded {x y : ℕ → ℝ} {a b : ℝ} (hy : ∀ n, y n ∈ Set.Icc a b)
    (h : Tendsto (fun n => x n - y n) atTop (𝓝 0)) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => f (x n) - f (y n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hu := (isCompact_Icc (a := a) (b := b)).uniformContinuousAt_of_continuousAt (f := f)
    (fun t _ => f.continuous.continuousAt) (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h δ hδ
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_sub_comm] at h1
  have h2 := hd (a := y n) (b := x n) (by rw [Real.dist_eq]; exact h1) (hy n)
  rw [Real.dist_eq, sub_zero, abs_sub_comm]
  exact h2

theorem mPrime_le {n : ℕ} {d : ℝ} (hd : 0 ≤ d) : mPrime n d ≤ d := by
  refine max_le ?_ (max_le ?_ ?_)
  · rcases Nat.eq_zero_or_pos (snd n) with h | h
    · rw [h]; simpa using hd
    · exact div_le_self hd (by exact_mod_cast h)
  · refine csSup_le (primeValues_nonempty n d) ?_
    rintro x (rfl | ⟨p, hp, -, rfl⟩)
    · exact hd
    · exact stair_le hp.pos hd
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro x ⟨k, rfl⟩
    exact intervalMass_le_self _ hd

/-- `cor:period` (iii).  For `n` uniform on `{1, …, N}` the law of `F_c(n)/n - (c - 1/2)₊`
converges weakly, as `N → ∞`, to the probability measure with distribution function `0` for
`t < S(d)` and `1/L(t)` for `t ≥ S(d)`. -/
theorem period_iii {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {d : ℝ} (hd : d = min c (1 - c)) :
    ∃ μ : ProbabilityMeasure ℝ,
      (∀ t, ProbabilityTheory.cdf (μ : Measure ℝ) t =
        if t < envelope d then 0 else (1 : ℝ) / periodL d t) ∧
      Tendsto (fun N => lawUpTo N
        fun n => (subsetSumAvoidanceNumber c n : ℝ) / n - max 0 (c - 1 / 2)) atTop (𝓝 μ) := by
  have h0 : 0 < d := by rw [hd]; exact lt_min hc (by linarith)
  have h2 : d ≤ 1 / 2 := by
    rw [hd]
    rcases le_total c (1 / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  set L := periodL d (envelope d) with hLdef
  have hL : 0 < L := periodL_pos h0 h2 le_rfl
  have hLe : L - 1 + 1 = L := by omega
  refine ⟨lawUpTo (L - 1) (fun n => mPrime n d), fun t => ?_, ?_⟩
  · -- the distribution function
    rw [ProbabilityTheory.cdf_eq_real]
    change ((ProbabilityTheory.uniformOn (Set.Icc 1 (L - 1 + 1))).map _).real _ = _
    rw [hLe, Measure.real, Measure.map_apply (measurable_of_countable _) measurableSet_Iic]
    classical
    have hcoe : (fun n => mPrime n d) ⁻¹' Set.Iic t ∩ Set.Icc 1 L =
        (((Finset.Icc 1 L).filter fun n => mPrime n d ≤ t : Finset ℕ) : Set ℕ) := by
      ext n; simp [and_comm]
    rw [← ProbabilityTheory.uniformOn_inter_self (Set.finite_Icc 1 L), Set.inter_comm, hcoe,
      ← Finset.coe_Icc, ProbabilityTheory.uniformOn_apply_finset, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.card_Icc, Nat.add_sub_cancel,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    split_ifs with ht
    · rw [Finset.filter_eq_empty_iff.mpr fun n _ =>
        not_le.mpr (ht.trans_le (envelope_le_mPrime n d))]
      simp
    · have ht := not_lt.mp ht
      have e : (Finset.Icc 1 L).filter (fun n => mPrime n d ≤ t) =
          (Finset.Ioc 0 L).filter (fun n => periodL d t ∣ n) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        constructor
        · exact fun h => ⟨h.1, (mPrime_le_iff h0 h2 ht h.1.1).mp h.2⟩
        · exact fun h => ⟨h.1, (mPrime_le_iff h0 h2 ht h.1.1).mpr h.2⟩
      obtain ⟨k, hk⟩ := periodL_anti h0 h2 le_rfl ht
      have hpos := periodL_pos h0 h2 ht
      have hk0 : 0 < k := Nat.pos_of_ne_zero (by
        rintro rfl; rw [mul_zero] at hk; rw [← hLdef] at hk; omega)
      rw [e, Nat.Ioc_filter_dvd_card_eq_div, hLdef, hk, Nat.mul_div_cancel_left _ hpos]
      have h1 : (periodL d t : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
      have h3 : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
      push_cast; field_simp
  · -- convergence
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    simp only [lawUpTo_integral]
    rw [hLe]
    set x : ℕ → ℝ := fun n => (subsetSumAvoidanceNumber c n : ℝ) / n - max 0 (c - 1 / 2) with hx
    have hdiff : Tendsto (fun n => x n - mPrime n d) atTop (𝓝 0) := by
      refine (erdos361_unconditional c hc).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp only [hx, fNorm]
      rw [finalMainTerm_eq_mPrime hc hc1 hn, ← hd]; ring
    have h3 := tendsto_sub_of_bounded (a := 0) (b := d)
      (fun n => ⟨mPrime_nonneg n d, mPrime_le h0.le⟩) hdiff f
    have h4 := ((tendsto_add_atTop_iff_nat 1).mpr h3).cesaro
    have hper : Function.Periodic (fun i => f (mPrime (i + 1) d)) L := fun i => by
      show f (mPrime (i + L + 1) d) = f (mPrime (i + 1) d)
      rw [show i + L + 1 = i + 1 + L by ring, hLdef, mPrime_periodic h0 h2 (by omega)]
    have h5 := h4.add (tendsto_average_periodic hL hper)
    rw [zero_add] at h5
    refine ((tendsto_add_atTop_iff_nat 1).mpr h5).congr fun N => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

end Erdos361.Paper
end

run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Paper.period_iii
#print axioms Erdos361.Paper.period_iii
