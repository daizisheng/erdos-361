import Erdos361.Layered.Upper.Lib.ScalarR4.Packing
import Erdos361.Layered.Upper.Lib.ScalarR4.Anchor23
import Erdos361.Layered.Upper.Lib.ScalarR4.PhysSem
import Erdos361.Layered.Upper.Lib.ScalarR4.WordCheck
import Erdos361.Layered.Upper.Lib.ScalarR4.Pays
import Erdos361.Layered.Upper.Lib.ScalarR4.PhysCheck
import Erdos361.Layered.Upper.Lib.ScalarR4.CJFamGScalarFast
import Erdos361.Layered.Upper.Lib.ScalarR4.Data.A59UPT2
import Erdos361.Layered.Upper.Lib.ScalarR4.A23
import Erdos361.Layered.Upper.Lib.ScalarR4.A59_Mg0
import Erdos361.Layered.Upper.Lib.ScalarR4.Data.A59LR

/-! merged module `Leanify.ScalarR4.A59` (cj_cluster): `Leanify.ScalarR4.BirthPacking`, `Leanify.ScalarR4.A59High`, `Leanify.ScalarR4.Data.A59RSW0`, `Leanify.ScalarR4.Data.A59RSW1`, `Leanify.ScalarR4.Data.A59RSW2`, `Leanify.ScalarR4.Data.A59RSCover`, `Leanify.ScalarR4.Data.A59REW0`, `Leanify.ScalarR4.Data.A59RECover`, `Leanify.ScalarR4.Data.A59MIW0`, `Leanify.ScalarR4.Data.A59MICover`, `Leanify.ScalarR4.Data.A59UPW0`, `Leanify.ScalarR4.Data.A59UPT0`, `Leanify.ScalarR4.Data.A59UPT1`, `Leanify.ScalarR4.Data.A59UPT3`, `Leanify.ScalarR4.Data.A59UPCover`, `Leanify.ScalarR4.Data.A59MP`, `Leanify.ScalarR4.Data.A59WS`, `Leanify.ScalarR4.A59` -/

section
-- from `Leanify.ScalarR4.BirthPacking`
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Set intervalIntegral

namespace Leanify.ScalarR4
open Erdos361.W0Contract

section
variable {M : Set ℝ} {τ a : ℝ} (W : WCtx M τ a)
include W

theorem WCtx.lines (hpk : PackingIntegral) {d : ℝ} (hτd : τ < d) (hd : d ≤ 1 / 2)
    (ha : a ≤ 1 - 2 * d) :
    ∃ K : ℝ, 0 ≤ K ∧ K * (1 + a - τ) ≤ a ∧
      a * (intervalMass M d + intervalMass (Jset M) d) ≤ K * (d + a) ^ 2 ∧
      ∀ y0 : ℝ, 0 ≤ y0 → y0 ≤ d + a - τ →
        a * (intervalMass M d + intervalMass (Jset M) d) ≤
          K * (d + a) ^ 2 / 2 + y0 ^ 2 / 2 + (a - K * (1 + a - τ)) * (d + a - τ - y0) +
            K * ((d + a - τ) ^ 2 - y0 ^ 2) / 2 := by
  set C := 1 + a with hCdef
  set x := d + a with hxdef
  have hd0 : 0 < d := lt_trans W.C.τpos hτd
  have ha0 := W.apos
  have hx0 : 0 < x := by linarith
  have hC : 0 < C := by linarith
  set P := strip M a
  set Q := strip (Jset M) a
  have Pc := W.P_cont
  have Qc := W.Q_cont
  set A := ∫ s in (0 : ℝ)..x, P s with hAdef
  set B := ∫ s in (0 : ℝ)..x, Q s with hBdef
  have hsP := W.sample M (Or.inl rfl) hd0.le
  have hsQ := W.sample (Jset M) (Or.inr rfl) hd0.le
  have hPn : ∀ s, 0 ≤ P s := fun s => strip_nonneg s
  have hQn : ∀ s, 0 ≤ Q s := fun s => strip_nonneg s
  have hQP : ∀ s, Q s ≤ P s := fun s =>
    ENNReal.toReal_mono (ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (measure_mono inter_subset_right)) (measure_mono (inter_subset_inter_left _ (Jset_subset W.C.toMon)))
  have hQ0 : ∀ z, z ≤ τ → Q z ≤ 0 := fun z hz => by
    have := W.strip_J_le_T z; rw [W.T_small hz] at this; exact this
  have hBA : B ≤ A := intervalIntegral.integral_mono_on hx0.le (Qc.intervalIntegrable _ _)
    (Pc.intervalIntegrable _ _) (fun s _ => hQP s)
  have hQz : ∀ z, τ ≤ z → z ≤ x → Q z * x ^ 2 ≤ a * x ^ 2 - 2 * A * (C - z) := by
    intro z hz1 hz2
    have hCz : 0 < C - z := by linarith
    have hp := hpk P (a - Q z) (C - z) Pc (fun s _ => hPn s) hCz (fun l hl hls => by
      have := W.C.Q_word_budget W.amem W.apos hz1 (by linarith) l hl
      rw [max_eq_left (by linarith)] at this; linarith) x hx0.le (by linarith)
    rw [le_div_iff₀ (by positivity)] at hp
    nlinarith
  have hxx : 0 < x ^ 2 := by positivity
  set K := 2 * A / x ^ 2 with hKdef
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hx0.le (fun s _ => hPn s)
  have hK0 : 0 ≤ K := by positivity
  have hKA : K * x ^ 2 = 2 * A := by rw [hKdef]; field_simp
  have hKτ : K * (C - τ) ≤ a := by
    have h := hQz τ le_rfl (by linarith)
    have := hQn τ
    have h2 : 2 * A * (C - τ) ≤ a * x ^ 2 := by nlinarith
    rw [hKdef, div_mul_eq_mul_div, div_le_iff₀ hxx]; linarith
  have hline : ∀ z, τ ≤ z → z ≤ x → Q z ≤ (a - K * (C - τ)) + K * (z - τ) := by
    intro z hz1 hz2
    have h := hQz z hz1 hz2
    have e : (a - K * (C - τ)) + K * (z - τ) = (a * x ^ 2 - 2 * A * (C - z)) / x ^ 2 := by
      rw [hKdef]; field_simp; ring
    rw [e, le_div_iff₀ hxx]; exact h
  have hlip : ∀ z, τ ≤ z → Q z ≤ z - τ := by
    intro z hz
    have := W.C.Q_lip W.amem W.apos hz
    linarith [hQ0 τ le_rfl]
  have hV : a * (intervalMass M d + intervalMass (Jset M) d) ≤ A + B := by linarith
  refine ⟨K, hK0, hKτ, by linarith, fun y0 hy0 hy0r => ?_⟩
  set b := a - K * (C - τ) with hb
  have hτ0 : 0 < τ := W.C.τpos
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := τ) (c := x)
    (Qc.intervalIntegrable (μ := volume) _ _) (Qc.intervalIntegrable (μ := volume) _ _)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (a := τ) (b := τ + y0) (c := x)
    (Qc.intervalIntegrable (μ := volume) _ _) (Qc.intervalIntegrable (μ := volume) _ _)
  have hlow : ∫ s in (0 : ℝ)..τ, Q s ≤ 0 := by
    have := intervalIntegral.integral_mono_on hτ0.le (Qc.intervalIntegrable (μ := volume) 0 τ)
      (intervalIntegrable_const (c := (0 : ℝ))) (fun z hz => hQ0 z hz.2)
    simpa using this
  have hmid : ∫ s in τ..(τ + y0), Q s ≤ ∫ s in τ..(τ + y0), (s - τ) :=
    intervalIntegral.integral_mono_on (by linarith) (Qc.intervalIntegrable _ _)
      ((continuous_id.sub continuous_const).intervalIntegrable _ _) (fun z hz => hlip z hz.1)
  have hhigh : ∫ s in (τ + y0)..x, Q s ≤ ∫ s in (τ + y0)..x, (b + K * (s - τ)) :=
    intervalIntegral.integral_mono_on (by linarith) (Qc.intervalIntegrable _ _)
      ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _)
      (fun z hz => hline z (by linarith [hz.1]) hz.2)
  have hlin : ∀ (c k u v : ℝ), ∫ s in u..v, (c + k * (s - τ)) =
      (c * v + k * (v - τ) ^ 2 / 2) - (c * u + k * (u - τ) ^ 2 / 2) := by
    intro c k u v
    have hc : Continuous fun s : ℝ => c + k * (s - τ) := by fun_prop
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => c * s + k * (s - τ) ^ 2 / 2)
      (fun s _ => ?_) (hc.intervalIntegrable _ _)
    have h := ((hasDerivAt_id s).const_mul c).add
      (((((hasDerivAt_id s).sub_const τ).pow 2).const_mul k).div_const 2)
    convert h using 1
    · funext x; simp
    · simp; ring
  have i1 : ∫ s in τ..(τ + y0), (s - τ) = y0 ^ 2 / 2 := by
    have := hlin 0 1 τ (τ + y0)
    simp only [zero_add, one_mul, zero_mul] at this
    rw [this]; ring
  have i2 : ∫ s in (τ + y0)..x, (b + K * (s - τ)) =
      b * (x - τ - y0) + K * ((x - τ) ^ 2 - y0 ^ 2) / 2 := by
    rw [hlin]; ring
  rw [i1] at hmid
  rw [i2] at hhigh
  have hAK : A = K * x ^ 2 / 2 := by linarith
  have : B ≤ y0 ^ 2 / 2 + b * (x - τ - y0) + K * ((x - τ) ^ 2 - y0 ^ 2) / 2 := by linarith
  linarith

/-- **(BA) as a rational test**: the crossing value and the endpoint value are both `≤ β`
(`BIRTH_AWARE_GENERATOR_PACKING.md` §3). -/
theorem WCtx.ba_bound (hpk : PackingIntegral) {d β : ℝ} (hτd : τ < d) (hd : d ≤ 1 / 2)
    (ha : a ≤ 1 - 2 * d)
    (hc1 : (d + a) ^ 2 * (d + a - τ) ≤ β * ((1 + a) * (d + a - τ) + τ ^ 2 / 2))
    (hc2 : (d + a) ^ 2 - (d + a) * τ + τ ^ 2 / 2 ≤ β * (1 + a - τ)) :
    intervalMass M d + intervalMass (Jset M) d ≤ β := by
  obtain ⟨K, hK0, hKτ, h1, h2⟩ := W.lines hpk hτd hd ha
  have h3 := h2 0 le_rfl (by linarith [W.apos])
  have ha0 := W.apos
  have hCt : 0 < 1 + a - τ := by linarith [W.C.τlt]
  set V := intervalMass M d + intervalMass (Jset M) d
  set x := d + a with hx
  set r := d + a - τ with hr
  have hr0 : 0 < r := by linarith
  have hx0 : 0 < x := by linarith [W.C.τpos]
  set H := x ^ 2 - τ ^ 2 / 2 - (1 + a) * r with hH
  have h3' : a * V ≤ a * r + K * H := by
    have e : K * x ^ 2 / 2 + 0 ^ 2 / 2 + (a - K * (1 + a - τ)) * (r - 0) +
      K * (r ^ 2 - 0 ^ 2) / 2 = a * r + K * H := by rw [hH, hr, hx]; ring
    linarith
  by_contra hne
  push Not at hne
  have hV : a * β < a * V := mul_lt_mul_of_pos_left hne ha0
  rcases le_total 0 H with hH0 | hH0
  · have hKH : K * H * (1 + a - τ) ≤ a * H := by
      have := mul_le_mul_of_nonneg_right hKτ hH0; linarith
    have : (a * r + K * H) * (1 + a - τ) ≤ a * β * (1 + a - τ) := by
      have e : r * (1 + a - τ) + H = x ^ 2 - x * τ + τ ^ 2 / 2 := by rw [hH, hr, hx]; ring
      nlinarith
    have := le_of_mul_le_mul_right this hCt
    linarith
  · have hK : a * β < K * x ^ 2 := by linarith
    have e : x ^ 2 - H = (1 + a) * r + τ ^ 2 / 2 := by rw [hH, hr, hx]; ring
    -- `(a r + K H) x² ≤ a r x² + a β H` since `K x² > a β` and `H ≤ 0`
    have h4 : (a * r + K * H) * x ^ 2 ≤ a * r * x ^ 2 + a * β * H := by nlinarith
    have h5 : a * r * x ^ 2 + a * β * H ≤ a * β * x ^ 2 := by
      have := mul_le_mul_of_nonneg_left hc1 ha0.le
      have e2 : a * β * (x ^ 2 - H) = a * (β * ((1 + a) * r + τ ^ 2 / 2)) := by rw [e]; ring
      nlinarith
    have : a * V * x ^ 2 ≤ a * β * x ^ 2 := by nlinarith
    have := le_of_mul_le_mul_right this (by positivity)
    linarith

/-- **(LB) as a rational test**, square-root free: `R = √(x² + (1-d)²)` is bounded below by the
Cauchy–Schwarz tangent `(x x₀ + (1-d) K₀)/R₀` for any `R₀ ≥ √(x₀² + K₀²)`. -/
theorem WCtx.lb_bound (hpk : PackingIntegral) {d β x0 K0 R0 : ℝ} (hτd : τ < d) (hd : d ≤ 1 / 2)
    (ha : a ≤ 1 - 2 * d) (hR0 : 0 < R0) (hR : x0 ^ 2 + K0 ^ 2 ≤ R0 ^ 2)
    (hv : 0 ≤ x0 * (d + a) + K0 * (1 - d))
    (hmain : (d + a) ^ 2 - (d + a) + (1 + a) - (1 + a) * τ + τ ^ 2 / 2 - β * a ≤
      (1 - τ) * (x0 * (d + a) + K0 * (1 - d)) / R0) :
    intervalMass M d + intervalMass (Jset M) d ≤ β := by
  obtain ⟨K, hK0, hKτ, -, h2⟩ := W.lines hpk hτd hd ha
  have ha0 := W.apos
  have hτ1 := W.C.τlt
  have hτ0 := W.C.τpos
  set V := intervalMass M d + intervalMass (Jset M) d
  set x := d + a with hx
  set r := d + a - τ with hr
  set c := 1 - τ with hc
  have hc0 : 0 < c := by linarith
  have hK1 : K < 1 := by
    by_contra h; push Not at h
    have : 1 * (1 + a - τ) ≤ K * (1 + a - τ) := mul_le_mul_of_nonneg_right h (by linarith)
    linarith
  set w := 1 - K with hw
  have hw0 : 0 < w := by linarith
  set b := a - K * (1 + a - τ) with hb
  have hb0 : 0 ≤ b := by linarith
  have hy0r : b / w ≤ r := by
    rw [div_le_iff₀ hw0]
    have : K * a ≤ K * (1 + a - τ) := mul_le_mul_of_nonneg_left (by linarith) hK0
    nlinarith
  have h3 := h2 (b / w) (div_nonneg hb0 hw0.le) hy0r
  set R2 := x ^ 2 + (1 - d) ^ 2 with hR2
  set S := (R2 * w + c ^ 2 / w) / 2 with hS
  set E := x ^ 2 - x + (1 + a) - (1 + a) * τ + τ ^ 2 / 2 with hE
  have hid : K * x ^ 2 / 2 + (b / w) ^ 2 / 2 + b * (r - b / w) + K * (r ^ 2 - (b / w) ^ 2) / 2 =
      E - S := by
    rw [hS, hE, hR2, hb, hr, hx, hc, hw]; field_simp [show (1 : ℝ) - K ≠ 0 by linarith]; ring
  rw [hid] at h3
  set v := x0 * x + K0 * (1 - d) with hvdef
  have hS0 : 0 ≤ S := by positivity
  have hSsq : c ^ 2 * R2 ≤ S ^ 2 := by
    have e : S ^ 2 - c ^ 2 * R2 = ((R2 * w - c ^ 2 / w) / 2) ^ 2 := by
      rw [hS]; field_simp; ring
    nlinarith [sq_nonneg ((R2 * w - c ^ 2 / w) / 2)]
  have hcs : v ^ 2 ≤ R2 * R0 ^ 2 := by
    have : v ^ 2 ≤ (x ^ 2 + (1 - d) ^ 2) * (x0 ^ 2 + K0 ^ 2) := by
      rw [hvdef]; nlinarith [sq_nonneg (x0 * (1 - d) - K0 * x)]
    have hR2n : 0 ≤ R2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hR hR2n]
  have hsq : (c * v) ^ 2 ≤ (S * R0) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hcs (sq_nonneg c)
    have h4 := mul_le_mul_of_nonneg_right hSsq (sq_nonneg R0)
    nlinarith
  have hcv : c * v ≤ S * R0 :=
    (pow_le_pow_iff_left₀ (mul_nonneg hc0.le hv) (mul_nonneg hS0 hR0.le) two_ne_zero).mp hsq
  have : c * v / R0 ≤ S := by rw [div_le_iff₀ hR0]; exact hcv
  have hm : E - β * a ≤ c * v / R0 := by rw [hE, hc, hvdef]; exact hmain
  have : a * V ≤ a * β := by nlinarith
  exact le_of_mul_le_mul_left this ha0

end

end Leanify.ScalarR4
end
end

section
-- from `Leanify.ScalarR4.A59High`
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set

namespace Leanify.ScalarR4
open Erdos361.W0Contract

section
variable {M : Set ℝ} {τ a : ℝ} (W : WCtx M τ a)
include W

theorem WCtx.F_le (s : ℝ) : intervalMass M s ≤ max 0 (s - a) := by
  rcases le_total s a with h | h
  · rw [W.F_small h]; exact le_max_left _ _
  · have := intervalMass_lip M h
    rw [W.F_small le_rfl] at this
    exact this.trans (by linarith [le_max_right 0 (s - a)])

theorem WCtx.T_le (s : ℝ) : intervalMass (Jset M) s ≤ max 0 (s - τ) := by
  rcases le_total s τ with h | h
  · rw [W.T_small h]; exact le_max_left _ _
  · have := intervalMass_lip (Jset M) h
    rw [W.T_small le_rfl] at this
    exact this.trans (by linarith [le_max_right 0 (s - τ)])

theorem WCtx.QP (s : ℝ) : strip (Jset M) a s ≤ strip M a s :=
  ENNReal.toReal_mono (ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    (measure_mono inter_subset_right)) (measure_mono (inter_subset_inter_left _ (Jset_subset W.C.toMon)))

/-- Two-word clock bound (2) of `HIGH_TAU.md`. -/
theorem WCtx.hi_two {d : ℝ} (hτd : τ < d) (h2a : 2 * a ≤ d) (hc1 : 3 * d - 2 * a ≤ 1 + a)
    (hc2 : 2 * d - 2 * a ≤ 1 - τ + a) (hd2 : d - 2 * a ≤ τ) :
    intervalMass M d + intervalMass (Jset M) d ≤
      3 / 2 * a + max 0 (d - 4 * a) + max 0 (d - a - τ) := by
  have ha := W.apos
  have hF1 := W.F_split d
  have hF2 := W.F_split (d - a)
  have hF3 := W.F_split (d - a - a)
  have hF4 := W.F_le (d - a - a - a)
  have hT1 := W.T_split d
  have hT2 := W.T_le (d - a)
  have hw1 := W.C.Q_word_budget W.amem W.apos (z := d) hτd.le (by linarith) [d, d - a - a]
    (by intro s hs; simp at hs; rcases hs with rfl | rfl <;> linarith)
  have hw2 := W.C.P_word_budget W.amem W.apos [d - a, d - a]
    (by intro s hs; simp at hs; rcases hs with rfl | rfl <;> linarith)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hw1 hw2
  rw [max_eq_left (by linarith)] at hw1 hw2
  have hF4' : intervalMass M (d - a - a - a) ≤ max 0 (d - 4 * a) := by
    rw [show d - a - a - a - a = d - 4 * a by ring] at hF4; exact hF4
  linarith

/-- One relative word (3) of `HIGH_TAU.md`. -/
theorem WCtx.hi_one {d : ℝ} (hτd : τ < d) (had : a ≤ d) (hda : d - a ≤ τ)
    (hc : 3 * d - a ≤ 1 + a) :
    intervalMass M d + intervalMass (Jset M) d ≤ a + max 0 (d - 3 * a) := by
  have ha := W.apos
  have hF1 := W.F_split d
  have hF2 := W.F_split (d - a)
  have hF3 := W.F_le (d - a - a)
  have hT1 := W.T_split d
  have hT2 := W.T_small hda
  have hw := W.C.Q_word_budget W.amem W.apos (z := d) hτd.le (by linarith) [d, d - a]
    (by intro s hs; simp at hs; rcases hs with rfl | rfl <;> linarith)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hw
  rw [max_eq_left (by linarith)] at hw
  rw [show d - a - a - a = d - 3 * a by ring] at hF3
  linarith

/-- Q-overrun at the fixed safe clock (4) of `HIGH_TAU.md`. -/
theorem WCtx.hi_over {d : ℝ} (hτd : τ < d) (had : a ≤ d) (hda : d - a ≤ τ) :
    intervalMass M d + intervalMass (Jset M) d ≤
      2 / 3 * (a + max 0 (3 * d - 1 - a)) + max 0 (d - 2 * a) := by
  have ha := W.apos
  have hF1 := W.F_split d
  have hF2 := W.F_le (d - a)
  have hT1 := W.T_split d
  have hT2 := W.T_small hda
  have hτ1 := W.C.τlt
  have hw := W.C.Q_word_budget W.amem W.apos (z := d) hτd.le (by linarith) [d, d]
    (by intro s hs; simp at hs; linarith)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hw
  have hQP := W.QP d
  rw [show d - a - a = d - 2 * a by ring] at hF2
  have e : d + (d + d) - (1 + a) = 3 * d - 1 - a := by ring
  rw [e] at hw
  linarith

/-- Conductor reflection (5) of `HIGH_TAU.md`. -/
theorem WCtx.hi_cond {d : ℝ} (hτd : τ < d) (had : a ≤ d) (hca : 1 - τ - d ≤ a) :
    intervalMass M d + intervalMass (Jset M) d ≤ 2 * d - 1 / 2 - τ / 2 := by
  have ha := W.apos
  have hT := W.T_le d
  rw [max_eq_right (by linarith)] at hT
  have hF : intervalMass M d ≤ d - (1 - τ) / 2 := by
    rcases le_total a ((1 - τ) / 2) with h | h
    · have hrefl := W.refl_le false (u := a) (v := 1 - τ - a) (by linarith)
      simp only [Xk, Bool.false_eq_true, ↓reduceIte] at hrefl
      rw [show 1 - τ - (1 - τ - a) = a by ring] at hrefl
      have hs1 := ivm_split W.Mm (u := 0) (v := a) (w := d) ha.le had
      have hs2 := ivm_split W.Mm (u := a) (v := 1 - τ - a) (w := d) (by linarith) (by linarith)
      have h0 : ivm M 0 a = 0 := W.F_small le_rfl
      have hl := ivm_le_len M (u := 1 - τ - a) (v := d) (by linarith)
      have : intervalMass M d = ivm M 0 d := rfl
      linarith
    · have := W.F_le d
      rw [max_eq_right (by linarith)] at this
      linarith
  linarith

end

/-- Branch statement for the 59/140 anchor. -/
def A59Branch (P : ℝ → ℝ → Prop) : Prop :=
  ∀ (M : Set ℝ) (τ a : ℝ), WCtx M τ a → a ≤ τ → τ < 59 / 140 → P a τ →
    0 < Tset M (59 / 140) → intervalMass M (59 / 140) + Tset M (59 / 140) ≤ 1 / 5

/-- **High safe roots** `τ ≥ 61/200` (`HIGH_TAU.md`), from the packing lemma. -/
theorem a59_high (hpk : PackingIntegral) : A59Branch fun _ τ => 61 / 200 ≤ τ := by
  intro M τ a W haτ hτd hτ hT
  unfold Tset
  have ha := W.apos
  rcases le_total (20 / 49) τ with hb | hb
  · have := canon_birth W.C (by linarith) hτd (by norm_num) hT
    unfold Tset at this; linarith
  rcases le_total (3 / 10) a with h5 | h5
  · have := W.hi_cond hτd (by linarith) (by linarith); linarith
  rcases le_total (1 / 5) a with h4 | h4
  · have := W.hi_over hτd (by linarith) (by linarith)
    refine this.trans ?_
    simp only [max_def]; split_ifs <;> linarith
  rcases le_total (2 / 15) a with h3 | h3
  · have := W.hi_one hτd (by linarith) (by linarith) (by linarith)
    refine this.trans ?_
    simp only [max_def]; split_ifs <;> linarith
  have h0 : (0 : ℝ) ≤ a := ha.le
  rcases le_total τ (1 / 3) with ht | ht
  · rcases le_total a (1 / 12) with h1 | h1
    · refine W.ba_bound hpk hτd (by norm_num) (by linarith) ?_ ?_
      · nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 hτ) (sub_nonneg.2 ht),
          mul_nonneg h0 (sub_nonneg.2 hτ), mul_nonneg h0 (sub_nonneg.2 ht),
          mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hτ), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ht),
          mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 ht)]
      · nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 hτ) (sub_nonneg.2 ht),
          mul_nonneg h0 (sub_nonneg.2 hτ), mul_nonneg h0 (sub_nonneg.2 ht),
          mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hτ), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ht)]
    rcases le_total a (473 / 4900) with h2 | h2
    · refine W.lb_bound hpk (x0 := 7517 / 14700) (K0 := 81 / 140) (R0 := 772163 / 1000000) hτd
        (by norm_num) (by linarith) (by norm_num) (by norm_num) (by nlinarith) ?_
      rw [le_div_iff₀ (by norm_num)]
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), mul_nonneg (sub_nonneg.2 hτ) (sub_nonneg.2 ht),
        mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hτ), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ht),
        mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hτ), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 ht)]
    · have := W.hi_two hτd (by linarith) (by linarith) (by linarith) (by linarith)
      refine this.trans ?_
      simp only [max_def]; split_ifs <;> linarith
  · rcases le_total a (31 / 350) with h1 | h1
    · refine W.ba_bound hpk hτd (by norm_num) (by linarith) ?_ ?_
      · nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 hb),
          mul_nonneg h0 (sub_nonneg.2 ht), mul_nonneg h0 (sub_nonneg.2 hb),
          mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ht), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hb),
          mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 hb)]
      · nlinarith [mul_nonneg h0 (sub_nonneg.2 h1), mul_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 hb),
          mul_nonneg h0 (sub_nonneg.2 ht), mul_nonneg h0 (sub_nonneg.2 hb),
          mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ht), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hb)]
    · have := W.hi_two hτd (by linarith) (by linarith) (by linarith) (by linarith)
      refine this.trans ?_
      simp only [max_def]; split_ifs <;> linarith

end Leanify.ScalarR4
end
end

section
-- from `Leanify.ScalarR4.Data.A59RSW0`
set_option maxRecDepth 100000
set_option linter.style.longLine false

namespace Leanify.ScalarR4.Data
open Leanify.ScalarR4

/-- `reduction_small/01_01_n12_m3.json` -/
def a59rsw0_000 : WCert :=
  { d := (59/140 : ℚ), alo := (33/1000 : ℚ), ahi := (59/1680 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 12, m := 3, guard := 0, bound := (384621/2529380 : ℚ),
    rows := [
      ((5910/18067 : ℚ), .plast),
      ((985/18067 : ℚ), .P [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 3] [(0, (82 : ℚ)), (3, (1 : ℚ))]),
      ((611/18067 : ℚ), .P [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 4] [(0, (82 : ℚ)), (3, (1 : ℚ))]),
      ((3/7 : ℚ), .P [0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0] [(0, (31 : ℚ)), (3, (1 : ℚ))]),
      ((8728/18067 : ℚ), .P [0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 1, 0] [(0, (31 : ℚ)), (3, (1 : ℚ))]),
      ((1/7 : ℚ), .P [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0] [(0, (31 : ℚ)), (3, (1 : ℚ))]),
      ((3379/18067 : ℚ), .P [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2] [(0, (31 : ℚ)), (3, (1 : ℚ))]),
      ((1 : ℚ), .overQ 0 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((1 : ℚ), .overQ 1 [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((1 : ℚ), .overQ 2 [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))])] }
theorem a59rsw0_000_ok : a59rsw0_000.ok = true := by decide +kernel

/-- `reduction_small/02_02_n12_m4.json` -/
def a59rsw0_001 : WCert :=
  { d := (59/140 : ℚ), alo := (33/1000 : ℚ), ahi := (59/1680 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 12, m := 4, guard := 0, bound := (15816897/104382320 : ℚ),
    rows := [
      ((59904/186397 : ℚ), .plast),
      ((117369/745588 : ℚ), .P [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 2] [(0, (72 : ℚ)), (8, (1 : ℚ))]),
      ((130363/1118382 : ℚ), .P [0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0] [(0, (21 : ℚ)), (8, (1 : ℚ))]),
      ((91099/2236764 : ℚ), .P [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0] [(0, (21 : ℚ)), (8, (1 : ℚ))]),
      ((988019/2236764 : ℚ), .overQ 0 [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((1248745/2236764 : ℚ), .overQ 0 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((59951/372794 : ℚ), .overQ 1 [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((889039/2236764 : ℚ), .overQ 1 [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((988019/2236764 : ℚ), .overQ 1 [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((15621/372794 : ℚ), .overQ 2 [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((1874431/2236764 : ℚ), .overQ 2 [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((268607/2236764 : ℚ), .overQ 2 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((9769/186397 : ℚ), .Q 3 [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 5, 0] [(0, (72 : ℚ))]),
      ((135617/745588 : ℚ), .Q 3 [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1, 2] [(0, (72 : ℚ))]),
      ((1347725/2236764 : ℚ), .Q 3 [0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0] [(0, (21 : ℚ))]),
      ((362333/2236764 : ℚ), .Q 3 [0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0] [(0, (21 : ℚ))]),
      ((2627/2236764 : ℚ), .Q 3 [0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0] [(0, (21 : ℚ))])] }
theorem a59rsw0_001_ok : a59rsw0_001.ok = true := by decide +kernel

/-- `reduction_small/03_03_n12_m5.json` -/
def a59rsw0_002 : WCert :=
  { d := (59/140 : ℚ), alo := (33/1000 : ℚ), ahi := (59/1680 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 12, m := 5, guard := 0, bound := (1186018/7515305 : ℚ),
    rows := [
      ((108719/214723 : ℚ), .incl 4),
      ((109899/429446 : ℚ), .plast),
      ((172227/429446 : ℚ), .overQ 0 [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((1/2 : ℚ), .overQ 0 [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((21248/214723 : ℚ), .overQ 0 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((3187/429446 : ℚ), .Q 1 [0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0] [(0, (21 : ℚ))]),
      ((193475/214723 : ℚ), .overQ 1 [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((39309/429446 : ℚ), .overQ 1 [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((21248/214723 : ℚ), .overQ 2 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((193475/214723 : ℚ), .overQ 2 [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((48515/1288338 : ℚ), .overQ 3 [0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 3, 0] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((163610/644169 : ℚ), .overQ 3 [0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 2] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((304201/1288338 : ℚ), .overQ 3 [0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 1, 1] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((104824/644169 : ℚ), .overQ 3 [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 4, 0] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((66459/214723 : ℚ), .overQ 3 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((45211/429446 : ℚ), .Q 4 [0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0] [(0, (21 : ℚ))]),
      ((124301/429446 : ℚ), .Q 4 [0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0] [(0, (21 : ℚ))]),
      ((21248/214723 : ℚ), .Q 4 [0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0] [(0, (21 : ℚ))])] }
theorem a59rsw0_002_ok : a59rsw0_002.ok = true := by decide +kernel

/-- `reduction_small/04_04_n12_m6.json` -/
def a59rsw0_003 : WCert :=
  { d := (59/140 : ℚ), alo := (33/1000 : ℚ), ahi := (59/1680 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 12, m := 6, guard := 0, bound := (328689/1974020 : ℚ),
    rows := [
      ((25541/98701 : ℚ), .incl 1),
      ((1 : ℚ), .incl 5),
      ((52985/197402 : ℚ), .plast),
      ((40693/197402 : ℚ), .overQ 0 [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((91255/197402 : ℚ), .overQ 0 [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((32727/98701 : ℚ), .overQ 0 [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((59308/98701 : ℚ), .overQ 1 [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((13852/98701 : ℚ), .overQ 1 [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((106147/197402 : ℚ), .overQ 2 [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((32207/98701 : ℚ), .overQ 2 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((26841/197402 : ℚ), .overQ 2 [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((26061/98701 : ℚ), .Q 3 [0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0] [(0, (21 : ℚ))]),
      ((52985/197402 : ℚ), .Q 3 [0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0] [(0, (21 : ℚ))]),
      ((92295/197402 : ℚ), .overQ 3 [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((1/6 : ℚ), .overQ 4 [0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((250387/1184412 : ℚ), .overQ 4 [0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((144417/394804 : ℚ), .overQ 4 [0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1, 2] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((25281/98701 : ℚ), .overQ 4 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))])] }
theorem a59rsw0_003_ok : a59rsw0_003.ok = true := by decide +kernel

/-- `reduction_small/05_05_n12_m7.json` -/
def a59rsw0_004 : WCert :=
  { d := (59/140 : ℚ), alo := (33/1000 : ℚ), ahi := (59/1680 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 12, m := 7, guard := 0, bound := (3429434/19697615 : ℚ),
    rows := [
      ((1 : ℚ), .incl 3),
      ((112439/562789 : ℚ), .incl 5),
      ((474247/562789 : ℚ), .incl 6),
      ((157177/562789 : ℚ), .plast),
      ((287061/562789 : ℚ), .overQ 0 [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((11333/562789 : ℚ), .overQ 0 [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((264395/562789 : ℚ), .overQ 0 [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((298394/562789 : ℚ), .overQ 1 [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((264395/562789 : ℚ), .overQ 1 [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((551456/562789 : ℚ), .overQ 2 [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((11333/562789 : ℚ), .overQ 2 [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((88542/562789 : ℚ), .Q 4 [0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0] [(0, (21 : ℚ))]),
      ((187186/562789 : ℚ), .Q 4 [0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0] [(0, (21 : ℚ))]),
      ((287061/562789 : ℚ), .overQ 4 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((247544/1688367 : ℚ), .overQ 5 [0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 1, 0] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((382649/1688367 : ℚ), .overQ 5 [0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 3, 0] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((224878/1688367 : ℚ), .overQ 5 [0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 1, 1] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((427981/1688367 : ℚ), .overQ 5 [0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 0, 2] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((22666/562789 : ℚ), .overQ 5 [0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 1, 2] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((88542/562789 : ℚ), .Q 6 [0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0] [(0, (21 : ℚ))])] }
theorem a59rsw0_004_ok : a59rsw0_004.ok = true := by decide +kernel

/-- `reduction_small/06_06_n12_m8.json` -/
def a59rsw0_005 : WCert :=
  { d := (59/140 : ℚ), alo := (33/1000 : ℚ), ahi := (59/1680 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 12, m := 8, guard := 0, bound := (4114837/22786400 : ℚ),
    rows := [
      ((79557/162760 : ℚ), .incl 1),
      ((72119/162760 : ℚ), .incl 3),
      ((66103/81380 : ℚ), .incl 5),
      ((9261/81380 : ℚ), .incl 6),
      ((1 : ℚ), .incl 7),
      ((9261/32552 : ℚ), .plast),
      ((1823/81380 : ℚ), .overQ 0 [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((94287/162760 : ℚ), .overQ 0 [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((64827/162760 : ℚ), .overQ 0 [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((83203/162760 : ℚ), .overQ 1 [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((68473/162760 : ℚ), .overQ 2 [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((94287/162760 : ℚ), .overQ 2 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((12907/81380 : ℚ), .Q 3 [0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0] [(0, (21 : ℚ))]),
      ((64827/162760 : ℚ), .Q 3 [0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0] [(0, (21 : ℚ))]),
      ((1 : ℚ), .overQ 4 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((15277/81380 : ℚ), .Q 5 [0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0] [(0, (21 : ℚ))]),
      ((27783/162760 : ℚ), .overQ 6 [0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 0] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((53597/244140 : ℚ), .overQ 6 [0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 1, 1] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((134977/488280 : ℚ), .overQ 6 [0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 1] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((53597/244140 : ℚ), .overQ 6 [0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 2, 1] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))])] }
theorem a59rsw0_005_ok : a59rsw0_005.ok = true := by decide +kernel

/-- `reduction_small/07_07_n12_m9.json` -/
def a59rsw0_006 : WCert :=
  { d := (59/140 : ℚ), alo := (33/1000 : ℚ), ahi := (59/1680 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 12, m := 9, guard := 0, bound := (1018281/5477080 : ℚ),
    rows := [
      ((1 : ℚ), .incl 4),
      ((14554/19561 : ℚ), .incl 5),
      ((190429/234732 : ℚ), .incl 6),
      ((35399/234732 : ℚ), .incl 7),
      ((1 : ℚ), .incl 8),
      ((5450/19561 : ℚ), .plast),
      ((11111/19561 : ℚ), .overQ 0 [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((8450/19561 : ℚ), .overQ 0 [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((2661/19561 : ℚ), .overQ 1 [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((10329/19561 : ℚ), .overQ 1 [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((6571/19561 : ℚ), .overQ 1 [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((8450/19561 : ℚ), .overQ 2 [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((9232/19561 : ℚ), .overQ 2 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((1879/19561 : ℚ), .overQ 2 [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((8450/19561 : ℚ), .Q 3 [0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0] [(0, (21 : ℚ))]),
      ((11111/19561 : ℚ), .overQ 3 [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((5007/19561 : ℚ), .Q 5 [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0] [(0, (21 : ℚ))]),
      ((1727/78244 : ℚ), .overQ 6 [0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 0, 2] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((1/6 : ℚ), .overQ 6 [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 4, 0] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((6934/19561 : ℚ), .overQ 7 [0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 1] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((1/3 : ℚ), .overQ 7 [0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 1, 0] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((12627/78244 : ℚ), .overQ 7 [0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 2] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))])] }
theorem a59rsw0_006_ok : a59rsw0_006.ok = true := by decide +kernel

/-- `reduction_small/08_08_n12_m10.json` -/
def a59rsw0_007 : WCert :=
  { d := (59/140 : ℚ), alo := (33/1000 : ℚ), ahi := (59/1680 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 12, m := 10, guard := 0, bound := (3123991/16431240 : ℚ),
    rows := [
      ((182005/352098 : ℚ), .incl 0),
      ((139648/176049 : ℚ), .incl 1),
      ((1 : ℚ), .incl 5),
      ((2393389/5281470 : ℚ), .incl 6),
      ((2173198/2640735 : ℚ), .incl 7),
      ((1 : ℚ), .incl 9),
      ((140243/528147 : ℚ), .plast),
      ((97291/1056294 : ℚ), .overQ 0 [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((206494/528147 : ℚ), .overQ 0 [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((36401/176049 : ℚ), .overQ 1 [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((85379/1056294 : ℚ), .Q 2 [0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0] [(0, (21 : ℚ))]),
      ((970915/1056294 : ℚ), .overQ 2 [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((522191/1056294 : ℚ), .overQ 3 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((534103/1056294 : ℚ), .overQ 3 [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((959003/1056294 : ℚ), .overQ 4 [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((97291/1056294 : ℚ), .overQ 4 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((522191/1056294 : ℚ), .Q 6 [0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0] [(0, (21 : ℚ))]),
      ((138563/2640735 : ℚ), .overQ 6 [0, 0, 0, 0, 0, 0, 1, 0, 1, 2, 2, 0] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((467537/2640735 : ℚ), .overQ 7 [0, 0, 0, 0, 0, 0, 0, 0, 4, 1, 1, 0] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((565633/1760490 : ℚ), .overQ 8 [0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 0, 0] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((1558517/5281470 : ℚ), .overQ 8 [0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((127001/880245 : ℚ), .overQ 8 [0, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 1] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((632024/2640735 : ℚ), .overQ 8 [0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 3, 0] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))])] }
theorem a59rsw0_007_ok : a59rsw0_007.ok = true := by decide +kernel

/-- `reduction_small/09_09_n12_m11.json` -/
def a59rsw0_008 : WCert :=
  { d := (59/140 : ℚ), alo := (33/1000 : ℚ), ahi := (59/1680 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 12, m := 11, guard := 0, bound := (75579/391220 : ℚ),
    rows := [
      ((44374/176049 : ℚ), .incl 3),
      ((1 : ℚ), .incl 4),
      ((129235/176049 : ℚ), .incl 5),
      ((121025/176049 : ℚ), .incl 6),
      ((52360/176049 : ℚ), .incl 7),
      ((1 : ℚ), .incl 8),
      ((92962/176049 : ℚ), .incl 9),
      ((1 : ℚ), .incl 10),
      ((42485/176049 : ℚ), .plast),
      ((1 : ℚ), .overQ 0 [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((22187/176049 : ℚ), .overQ 1 [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((3143/19561 : ℚ), .overQ 1 [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((125575/176049 : ℚ), .overQ 1 [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((50474/176049 : ℚ), .overQ 2 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((125575/176049 : ℚ), .overQ 2 [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((2440/58683 : ℚ), .Q 3 [0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0] [(0, (21 : ℚ))]),
      ((8209/19561 : ℚ), .overQ 3 [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((50474/176049 : ℚ), .overQ 3 [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((46814/176049 : ℚ), .Q 5 [0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0] [(0, (21 : ℚ))]),
      ((9875/176049 : ℚ), .overQ 6 [0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 1, 1] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((45149/176049 : ℚ), .overQ 6 [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 3, 0] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((123689/176049 : ℚ), .overQ 7 [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((49696/176049 : ℚ), .overQ 9 [0, 0, 0, 0, 0, 0, 0, 1, 4, 0, 1, 0] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((33391/176049 : ℚ), .overQ 9 [0, 0, 0, 0, 0, 0, 2, 0, 0, 3, 1, 0] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))])] }
theorem a59rsw0_008_ok : a59rsw0_008.ok = true := by decide +kernel

/-- `reduction_small/10_10_n12_m12.json` -/
def a59rsw0_009 : WCert :=
  { d := (59/140 : ℚ), alo := (33/1000 : ℚ), ahi := (59/1680 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 12, m := 12, guard := 0, bound := (10455213/53579120 : ℚ),
    rows := [
      ((1/4 : ℚ), .incl 3),
      ((1 : ℚ), .incl 4),
      ((1624683/3827080 : ℚ), .incl 5),
      ((1 : ℚ), .incl 7),
      ((1 : ℚ), .incl 8),
      ((2943267/3827080 : ℚ), .incl 9),
      ((1 : ℚ), .incl 10),
      ((1 : ℚ), .incl 11),
      ((81129/382708 : ℚ), .plast),
      ((1 : ℚ), .overQ 0 [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((1/8 : ℚ), .overQ 1 [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((1/4 : ℚ), .overQ 1 [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((5/8 : ℚ), .overQ 1 [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((3/8 : ℚ), .overQ 2 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((5/8 : ℚ), .overQ 2 [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((3/8 : ℚ), .overQ 3 [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((3/8 : ℚ), .overQ 3 [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] ⟨(59/12460 : ℚ), (-12/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (12/89 : ℚ))] [(0, (700/89 : ℚ))]),
      ((13635/382708 : ℚ), .Q 5 [0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0] [(0, (21 : ℚ))]),
      ((146131/956770 : ℚ), .overQ 5 [0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 2, 1] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((671101/3827080 : ℚ), .overQ 5 [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 3, 0] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((405211/1913540 : ℚ), .overQ 5 [0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 3] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((1016541/1913540 : ℚ), .overQ 6 [0, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 1] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((307027/765416 : ℚ), .overQ 6 [0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 2, 1] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((258863/3827080 : ℚ), .overQ 6 [0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 1] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))]),
      ((883813/3827080 : ℚ), .overQ 9 [0, 0, 0, 0, 0, 0, 0, 1, 4, 0, 1, 0] ⟨(177/3560 : ℚ), (-126/89 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (126/89 : ℚ))] [(0, (5125/89 : ℚ))])] }
theorem a59rsw0_009_ok : a59rsw0_009.ok = true := by decide +kernel

/-- `reduction_small/11_11_n11_m11.json` -/
def a59rsw0_010 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1680 : ℚ), ahi := (1357/36960 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 11, m := 11, guard := 0, bound := (462737/2380440 : ℚ),
    rows := [
      ((1167491/1170383 : ℚ), .incl 5),
      ((1 : ℚ), .incl 6),
      ((828538/1170383 : ℚ), .incl 7),
      ((1 : ℚ), .incl 8),
      ((1 : ℚ), .incl 9),
      ((1 : ℚ), .incl 10),
      ((156416/1170383 : ℚ), .Q 0 [0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 3] [(0, (56 : ℚ))]),
      ((1237023/2340766 : ℚ), .Q 0 [0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] [(0, (20 : ℚ))]),
      ((790911/2340766 : ℚ), .Q 0 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1] [(0, (20 : ℚ))]),
      ((1/2 : ℚ), .Q 1 [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((1/2 : ℚ), .Q 1 [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((505522/1170383 : ℚ), .Q 2 [0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 2] [(0, (44 : ℚ))]),
      ((664861/1170383 : ℚ), .Q 2 [0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0] [(0, (20 : ℚ))]),
      ((605451/2340766 : ℚ), .Q 3 [0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0] [(0, (20 : ℚ))]),
      ((1103743/2340766 : ℚ), .Q 3 [0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0] [(0, (20 : ℚ))]),
      ((315786/1170383 : ℚ), .Q 3 [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 1] [(0, (32 : ℚ))]),
      ((695227/2340766 : ℚ), .Q 4 [0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 0] [(0, (44 : ℚ))]),
      ((123096/1170383 : ℚ), .Q 4 [0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 1] [(0, (32 : ℚ))]),
      ((189736/1170383 : ℚ), .Q 4 [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((1019875/2340766 : ℚ), .overQ 4 [1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0] ⟨(713/1680 : ℚ), (-682/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (682/59 : ℚ))] [(0, (439/59 : ℚ))]),
      ((2892/1170383 : ℚ), .overQ 5 [0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1] ⟨(713/1680 : ℚ), (-682/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (682/59 : ℚ))] [(0, (1147/59 : ℚ))]),
      ((637201/2340766 : ℚ), .Q 7 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((46489/2340766 : ℚ), .overQ 7 [1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] ⟨(713/1680 : ℚ), (-682/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (682/59 : ℚ))] [(0, (1147/59 : ℚ))])] }
theorem a59rsw0_010_ok : a59rsw0_010.ok = true := by decide +kernel

/-- `reduction_small/12_12_n11_m3.json` -/
def a59rsw0_011 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1680 : ℚ), ahi := (59/1540 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 11, m := 3, guard := 0, bound := (236/1477 : ℚ),
    rows := [
      ((247/211 : ℚ), .nonneg 13),
      ((80/211 : ℚ), .plast),
      ((36/211 : ℚ), .Q 0 [0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0] [(0, (20 : ℚ))]),
      ((268/633 : ℚ), .Q 0 [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((257/633 : ℚ), .Q 0 [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1] [(0, (20 : ℚ))]),
      ((350/633 : ℚ), .Q 1 [0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0] [(0, (20 : ℚ))]),
      ((136/633 : ℚ), .Q 1 [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1] [(0, (20 : ℚ))]),
      ((49/211 : ℚ), .Q 1 [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((54/211 : ℚ), .Q 2 [0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0] [(0, (20 : ℚ))]),
      ((121/633 : ℚ), .Q 2 [0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0] [(0, (20 : ℚ))]),
      ((67/633 : ℚ), .Q 2 [0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0] [(0, (32 : ℚ))]),
      ((283/633 : ℚ), .Q 2 [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((365/633 : ℚ), .Q 2 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((175/633 : ℚ), .Q 2 [1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0] [(0, (20 : ℚ))]),
      ((67/211 : ℚ), .Q 2 [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] [(0, (8 : ℚ))])] }
theorem a59rsw0_011_ok : a59rsw0_011.ok = true := by decide +kernel

/-- `reduction_small/13_13_n11_m4.json` -/
def a59rsw0_012 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1680 : ℚ), ahi := (59/1540 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 11, m := 4, guard := 0, bound := (4897/31080 : ℚ),
    rows := [
      ((83/222 : ℚ), .plast),
      ((25/222 : ℚ), .P [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] [(0, (8 : ℚ)), (8, (1 : ℚ))]),
      ((13/296 : ℚ), .Q 0 [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1] [(0, (20 : ℚ))]),
      ((283/888 : ℚ), .Q 0 [0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0] [(0, (20 : ℚ))]),
      ((283/444 : ℚ), .Q 0 [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((283/888 : ℚ), .Q 1 [0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0] [(0, (20 : ℚ))]),
      ((135/296 : ℚ), .Q 1 [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((25/111 : ℚ), .Q 1 [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0] [(0, (20 : ℚ))]),
      ((13/296 : ℚ), .Q 2 [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 2] [(0, (32 : ℚ))]),
      ((83/444 : ℚ), .Q 2 [0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0] [(0, (20 : ℚ))]),
      ((13/148 : ℚ), .Q 2 [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1] [(0, (20 : ℚ))]),
      ((605/888 : ℚ), .Q 2 [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((161/444 : ℚ), .Q 3 [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1] [(0, (44 : ℚ))]),
      ((61/222 : ℚ), .Q 3 [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((13/296 : ℚ), .Q 3 [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1] [(0, (20 : ℚ))]),
      ((283/888 : ℚ), .Q 3 [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] [(0, (8 : ℚ))])] }
theorem a59rsw0_012_ok : a59rsw0_012.ok = true := by decide +kernel

/-- `reduction_small/14_14_n11_m5.json` -/
def a59rsw0_013 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1680 : ℚ), ahi := (59/1540 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 11, m := 5, guard := 0, bound := (7493/44940 : ℚ),
    rows := [
      ((208/321 : ℚ), .incl 2),
      ((127/321 : ℚ), .plast),
      ((77/321 : ℚ), .Q 0 [0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0] [(0, (20 : ℚ))]),
      ((18/107 : ℚ), .Q 0 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1] [(0, (20 : ℚ))]),
      ((190/321 : ℚ), .Q 0 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] [(0, (8 : ℚ))]),
      ((190/321 : ℚ), .Q 1 [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((131/321 : ℚ), .Q 1 [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((113/321 : ℚ), .Q 2 [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((12/107 : ℚ), .Q 3 [0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1] [(0, (32 : ℚ))]),
      ((95/321 : ℚ), .Q 3 [0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0] [(0, (20 : ℚ))]),
      ((104/321 : ℚ), .Q 3 [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1] [(0, (20 : ℚ))]),
      ((86/321 : ℚ), .Q 3 [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((95/321 : ℚ), .Q 4 [0, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0] [(0, (32 : ℚ))]),
      ((149/321 : ℚ), .Q 4 [0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0] [(0, (20 : ℚ))]),
      ((77/321 : ℚ), .Q 4 [0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0] [(0, (20 : ℚ))])] }
theorem a59rsw0_013_ok : a59rsw0_013.ok = true := by decide +kernel

/-- `reduction_small/15_15_n11_m6.json` -/
def a59rsw0_014 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1680 : ℚ), ahi := (59/1540 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 11, m := 6, guard := 0, bound := (3953/22470 : ℚ),
    rows := [
      ((1910/2247 : ℚ), .incl 3),
      ((418/749 : ℚ), .incl 4),
      ((134/321 : ℚ), .plast),
      ((86/749 : ℚ), .Q 0 [0, 0, 0, 0, 0, 1, 0, 0, 1, 2, 0] [(0, (32 : ℚ))]),
      ((248/749 : ℚ), .Q 0 [0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0] [(0, (20 : ℚ))]),
      ((81/749 : ℚ), .Q 0 [0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 2] [(0, (32 : ℚ))]),
      ((166/749 : ℚ), .Q 0 [0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0] [(0, (20 : ℚ))]),
      ((87/749 : ℚ), .Q 0 [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((81/749 : ℚ), .Q 0 [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1] [(0, (20 : ℚ))]),
      ((81/749 : ℚ), .Q 1 [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1] [(0, (20 : ℚ))]),
      ((668/749 : ℚ), .Q 1 [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((337/2247 : ℚ), .Q 2 [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1] [(0, (20 : ℚ))]),
      ((1910/2247 : ℚ), .Q 2 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((337/2247 : ℚ), .Q 3 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((331/749 : ℚ), .Q 4 [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0] [(0, (20 : ℚ))]),
      ((253/749 : ℚ), .Q 5 [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0] [(0, (20 : ℚ))]),
      ((496/749 : ℚ), .Q 5 [0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0] [(0, (20 : ℚ))])] }
theorem a59rsw0_014_ok : a59rsw0_014.ok = true := by decide +kernel

/-- `reduction_small/16_16_n11_m7.json` -/
def a59rsw0_015 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1680 : ℚ), ahi := (59/1540 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 11, m := 7, guard := 0, bound := (59/321 : ℚ),
    rows := [
      ((191/642 : ℚ), .incl 3),
      ((1 : ℚ), .incl 4),
      ((581/642 : ℚ), .incl 5),
      ((140/321 : ℚ), .plast),
      ((19/214 : ℚ), .Q 0 [0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 1] [(0, (32 : ℚ))]),
      ((2/107 : ℚ), .Q 0 [0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0] [(0, (20 : ℚ))]),
      ((61/642 : ℚ), .Q 0 [0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 1] [(0, (32 : ℚ))]),
      ((1/2 : ℚ), .Q 0 [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((191/642 : ℚ), .Q 0 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] [(0, (8 : ℚ))]),
      ((191/642 : ℚ), .Q 1 [0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0] [(0, (20 : ℚ))]),
      ((61/642 : ℚ), .Q 1 [0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0] [(0, (20 : ℚ))]),
      ((65/107 : ℚ), .Q 1 [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((451/642 : ℚ), .Q 2 [0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0] [(0, (20 : ℚ))]),
      ((23/107 : ℚ), .Q 2 [0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0] [(0, (20 : ℚ))]),
      ((53/642 : ℚ), .Q 2 [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1] [(0, (20 : ℚ))]),
      ((451/642 : ℚ), .Q 3 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((61/642 : ℚ), .Q 5 [1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0] [(0, (20 : ℚ))]),
      ((451/642 : ℚ), .Q 6 [0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0] [(0, (20 : ℚ))]),
      ((191/642 : ℚ), .Q 6 [0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1] [(0, (32 : ℚ))])] }
theorem a59rsw0_015_ok : a59rsw0_015.ok = true := by decide +kernel

/-- `reduction_small/17_17_n11_m8.json` -/
def a59rsw0_016 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1680 : ℚ), ahi := (59/1540 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 11, m := 8, guard := 0, bound := (1711/8988 : ℚ),
    rows := [
      ((1147/3531 : ℚ), .incl 3),
      ((1 : ℚ), .incl 4),
      ((1 : ℚ), .incl 5),
      ((2494/3531 : ℚ), .incl 7),
      ((145/321 : ℚ), .plast),
      ((1253/3531 : ℚ), .Q 0 [0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0] [(0, (20 : ℚ))]),
      ((381/1177 : ℚ), .Q 0 [0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0] [(0, (20 : ℚ))]),
      ((1135/3531 : ℚ), .Q 0 [0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1] [(0, (20 : ℚ))]),
      ((593/3531 : ℚ), .Q 1 [0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0] [(0, (20 : ℚ))]),
      ((796/1177 : ℚ), .Q 1 [0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0] [(0, (20 : ℚ))]),
      ((50/321 : ℚ), .Q 1 [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((1088/3531 : ℚ), .Q 2 [0, 0, 0, 0, 0, 1, 0, 0, 3, 0, 0] [(0, (32 : ℚ))]),
      ((2443/3531 : ℚ), .Q 2 [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((2117/3531 : ℚ), .Q 3 [0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0] [(0, (20 : ℚ))]),
      ((89/1177 : ℚ), .Q 3 [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 3] [(0, (44 : ℚ))]),
      ((1 : ℚ), .Q 6 [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((72/1177 : ℚ), .Q 7 [0, 0, 0, 0, 0, 1, 2, 1, 0, 0, 0] [(0, (32 : ℚ))]),
      ((821/3531 : ℚ), .Q 7 [0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] [(0, (20 : ℚ))])] }
theorem a59rsw0_016_ok : a59rsw0_016.ok = true := by decide +kernel

/-- `reduction_small/18_18_n11_m9.json` -/
def a59rsw0_017 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1680 : ℚ), ahi := (59/1540 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 11, m := 9, guard := 0, bound := (8791/44940 : ℚ),
    rows := [
      ((1 : ℚ), .incl 4),
      ((374/1605 : ℚ), .incl 5),
      ((1 : ℚ), .incl 6),
      ((287/321 : ℚ), .incl 7),
      ((1231/1605 : ℚ), .incl 8),
      ((149/321 : ℚ), .plast),
      ((134/321 : ℚ), .Q 0 [0, 0, 0, 0, 0, 0, 1, 0, 2, 1, 0] [(0, (32 : ℚ))]),
      ((26/535 : ℚ), .Q 0 [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 2] [(0, (32 : ℚ))]),
      ((857/1605 : ℚ), .Q 0 [0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((178/535 : ℚ), .Q 1 [0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0] [(0, (20 : ℚ))]),
      ((34/321 : ℚ), .Q 1 [0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0] [(0, (20 : ℚ))]),
      ((527/1605 : ℚ), .Q 1 [0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0] [(0, (20 : ℚ))]),
      ((374/1605 : ℚ), .Q 1 [1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((68/535 : ℚ), .Q 2 [0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0] [(0, (20 : ℚ))]),
      ((119/1605 : ℚ), .Q 2 [0, 0, 0, 0, 1, 0, 0, 1, 0, 2, 0] [(0, (32 : ℚ))]),
      ((704/1605 : ℚ), .Q 2 [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1] [(0, (20 : ℚ))]),
      ((578/1605 : ℚ), .Q 2 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0] [(0, (20 : ℚ))]),
      ((1 : ℚ), .Q 3 [0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0] [(0, (20 : ℚ))]),
      ((1231/1605 : ℚ), .Q 5 [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((34/321 : ℚ), .Q 7 [0, 1, 0, 0, 0, 0, 0, 1, 2, 0, 0] [(0, (32 : ℚ))]),
      ((374/1605 : ℚ), .Q 8 [0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0] [(0, (20 : ℚ))])] }
theorem a59rsw0_017_ok : a59rsw0_017.ok = true := by decide +kernel

/-- `reduction_small/19_19_n11_m10.json` -/
def a59rsw0_018 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1680 : ℚ), ahi := (59/1540 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 11, m := 10, guard := 0, bound := (2242/11235 : ℚ),
    rows := [
      ((1 : ℚ), .incl 4),
      ((1 : ℚ), .incl 5),
      ((6991/7383 : ℚ), .incl 6),
      ((6830/7383 : ℚ), .incl 8),
      ((6787/7383 : ℚ), .incl 9),
      ((152/321 : ℚ), .plast),
      ((6046/7383 : ℚ), .Q 0 [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((1337/7383 : ℚ), .Q 0 [0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((4124/7383 : ℚ), .Q 1 [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((3259/7383 : ℚ), .Q 1 [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] [(0, (20 : ℚ))]),
      ((2214/2461 : ℚ), .Q 2 [0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0] [(0, (20 : ℚ))]),
      ((247/2461 : ℚ), .Q 2 [0, 0, 1, 0, 0, 0, 0, 0, 0, 3, 0] [(0, (32 : ℚ))]),
      ((3968/7383 : ℚ), .Q 3 [0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0] [(0, (20 : ℚ))]),
      ((628/7383 : ℚ), .Q 3 [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1] [(0, (20 : ℚ))]),
      ((179/2461 : ℚ), .Q 3 [0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0] [(0, (20 : ℚ))]),
      ((750/2461 : ℚ), .Q 3 [1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0] [(0, (20 : ℚ))]),
      ((392/7383 : ℚ), .Q 6 [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] [(0, (8 : ℚ))]),
      ((1967/2461 : ℚ), .Q 7 [0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0] [(0, (32 : ℚ))]),
      ((145/7383 : ℚ), .Q 7 [1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0] [(0, (20 : ℚ))]),
      ((1337/7383 : ℚ), .Q 7 [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0] [(0, (20 : ℚ))]),
      ((553/7383 : ℚ), .Q 8 [0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0] [(0, (20 : ℚ))]),
      ((596/7383 : ℚ), .Q 9 [0, 0, 0, 0, 0, 0, 0, 1, 0, 7, 0] [(0, (80 : ℚ))])] }
theorem a59rsw0_018_ok : a59rsw0_018.ok = true := by decide +kernel

/-- `reduction_small/20_20_n11_m11.json` -/
def a59rsw0_019 : WCert :=
  { d := (59/140 : ℚ), alo := (1357/36960 : ℚ), ahi := (59/1540 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 11, m := 11, guard := 0, bound := (85668/440195 : ℚ),
    rows := [
      ((29786/62885 : ℚ), .incl 0),
      ((39117/62885 : ℚ), .incl 1),
      ((1 : ℚ), .incl 6),
      ((1 : ℚ), .incl 7),
      ((51852/62885 : ℚ), .incl 8),
      ((1 : ℚ), .incl 9),
      ((1 : ℚ), .incl 10),
      ((28479/62885 : ℚ), .plast),
      ((6018/62885 : ℚ), .Q 0 [0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0] [(0, (19 : ℚ))]),
      ((27081/62885 : ℚ), .Q 0 [0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0] [(0, (19 : ℚ))]),
      ((23768/62885 : ℚ), .Q 1 [0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0] [(0, (19 : ℚ))]),
      ((18054/62885 : ℚ), .Q 2 [0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0] [(0, (19 : ℚ))]),
      ((9027/62885 : ℚ), .Q 2 [0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0] [(0, (19 : ℚ))]),
      ((35804/62885 : ℚ), .Q 2 [0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0] [(0, (19 : ℚ))]),
      ((1 : ℚ), .Q 3 [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1] [(0, (19 : ℚ))]),
      ((5714/62885 : ℚ), .Q 4 [0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0] [(0, (19 : ℚ))]),
      ((57171/62885 : ℚ), .Q 4 [0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0] [(0, (19 : ℚ))]),
      ((15349/62885 : ℚ), .Q 5 [0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0] [(0, (19 : ℚ))]),
      ((3550/12577 : ℚ), .Q 5 [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0] [(0, (19 : ℚ))]),
      ((17446/62885 : ℚ), .Q 5 [1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0] [(0, (19 : ℚ))]),
      ((2468/12577 : ℚ), .Q 5 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1] [(0, (19 : ℚ))]),
      ((11033/62885 : ℚ), .overQ 8 [0, 0, 0, 0, 0, 0, 0, 0, 2, 6, 2] ⟨(3/140 : ℚ), (-33/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (33/59 : ℚ))] [(0, (5808/59 : ℚ))])] }
theorem a59rsw0_019_ok : a59rsw0_019.ok = true := by decide +kernel

/-- `reduction_small/21_21_n10_m10.json` -/
def a59rsw0_020 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1540 : ℚ), ahi := (1/25 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 10, m := 10, guard := 0, bound := (689/3584 : ℚ),
    rows := [
      ((1097/3584 : ℚ), .incl 3),
      ((1 : ℚ), .incl 5),
      ((1 : ℚ), .incl 6),
      ((1591/1792 : ℚ), .incl 7),
      ((1 : ℚ), .incl 8),
      ((1 : ℚ), .incl 9),
      ((1 : ℚ), .Q 0 [1, 0, 0, 0, 0, 0, 1, 0, 0, 0] [(0, (7 : ℚ))]),
      ((8851/21504 : ℚ), .Q 1 [0, 0, 0, 0, 0, 0, 1, 3, 0, 0] [(0, (29 : ℚ))]),
      ((5989/21504 : ℚ), .Q 1 [0, 0, 0, 0, 0, 2, 1, 0, 0, 0] [(0, (18 : ℚ))]),
      ((2269/10752 : ℚ), .Q 1 [0, 0, 0, 0, 1, 0, 0, 0, 2, 2] [(0, (40 : ℚ))]),
      ((1063/10752 : ℚ), .overQ 1 [0, 0, 0, 0, 1, 1, 0, 0, 1, 1] ⟨(53/65 : ℚ), (-265/13 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (265/13 : ℚ))] [(0, (99/13 : ℚ))]),
      ((1/2 : ℚ), .Q 2 [0, 0, 0, 0, 0, 2, 0, 0, 2, 0] [(0, (29 : ℚ))]),
      ((1/2 : ℚ), .Q 2 [0, 0, 2, 0, 0, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((155/896 : ℚ), .Q 3 [0, 0, 0, 0, 2, 0, 1, 0, 0, 0] [(0, (18 : ℚ))]),
      ((4129/10752 : ℚ), .Q 3 [0, 1, 0, 0, 0, 0, 0, 0, 1, 3] [(0, (40 : ℚ))]),
      ((23/168 : ℚ), .overQ 3 [0, 0, 0, 0, 1, 1, 1, 0, 0, 1] ⟨(53/65 : ℚ), (-265/13 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (265/13 : ℚ))] [(0, (99/13 : ℚ))]),
      ((73/768 : ℚ), .Q 4 [0, 0, 0, 0, 1, 1, 0, 0, 1, 2] [(0, (40 : ℚ))]),
      ((4681/7168 : ℚ), .Q 4 [0, 0, 0, 2, 0, 0, 0, 1, 0, 0] [(0, (18 : ℚ))]),
      ((5417/21504 : ℚ), .Q 4 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((201/1792 : ℚ), .Q 7 [0, 1, 0, 0, 1, 1, 0, 0, 0, 0] [(0, (18 : ℚ))])] }
theorem a59rsw0_020_ok : a59rsw0_020.ok = true := by decide +kernel

/-- `reduction_small/22_22_n10_m3.json` -/
def a59rsw0_021 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1540 : ℚ), ahi := (59/1400 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 10, m := 3, guard := 0, bound := (1003/6370 : ℚ),
    rows := [
      ((67/91 : ℚ), .nonneg 12),
      ((34/91 : ℚ), .plast),
      ((1/4 : ℚ), .Q 0 [0, 0, 0, 0, 0, 0, 0, 4, 0, 0] [(0, (29 : ℚ))]),
      ((19/91 : ℚ), .Q 0 [0, 1, 0, 0, 0, 0, 0, 0, 0, 3] [(0, (29 : ℚ))]),
      ((1/2 : ℚ), .Q 0 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0] [(0, (18 : ℚ))]),
      ((15/364 : ℚ), .Q 0 [0, 1, 0, 0, 0, 1, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((1/2 : ℚ), .Q 1 [0, 0, 1, 1, 0, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((1/4 : ℚ), .Q 1 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((1/4 : ℚ), .Q 1 [1, 0, 0, 0, 0, 1, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((43/182 : ℚ), .Q 2 [0, 0, 0, 0, 0, 3, 0, 0, 0, 0] [(0, (18 : ℚ))]),
      ((1/2 : ℚ), .Q 2 [0, 0, 0, 1, 0, 0, 2, 0, 0, 0] [(0, (18 : ℚ))]),
      ((1/4 : ℚ), .Q 2 [0, 0, 2, 0, 0, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((3/4 : ℚ), .Q 2 [1, 0, 0, 0, 1, 0, 0, 0, 0, 0] [(0, (7 : ℚ))])] }
theorem a59rsw0_021_ok : a59rsw0_021.ok = true := by decide +kernel

/-- `reduction_small/23_23_n10_m4.json` -/
def a59rsw0_022 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1540 : ℚ), ahi := (59/1400 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 10, m := 4, guard := 0, bound := (6077/38080 : ℚ),
    rows := [
      ((29/136 : ℚ), .incl 3),
      ((103/272 : ℚ), .plast),
      ((31/136 : ℚ), .Q 0 [0, 0, 0, 0, 0, 1, 2, 0, 0, 0] [(0, (18 : ℚ))]),
      ((67/272 : ℚ), .Q 0 [0, 0, 0, 0, 1, 0, 0, 0, 3, 0] [(0, (29 : ℚ))]),
      ((25/136 : ℚ), .Q 0 [0, 0, 0, 0, 1, 0, 1, 1, 0, 0] [(0, (18 : ℚ))]),
      ((93/272 : ℚ), .Q 0 [0, 0, 0, 1, 0, 0, 0, 2, 0, 0] [(0, (18 : ℚ))]),
      ((31/136 : ℚ), .Q 1 [0, 0, 1, 1, 0, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((105/136 : ℚ), .Q 1 [1, 0, 0, 0, 0, 1, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((81/272 : ℚ), .Q 2 [0, 0, 2, 0, 0, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((129/272 : ℚ), .Q 2 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((31/136 : ℚ), .Q 2 [1, 0, 0, 0, 0, 0, 1, 0, 0, 1] [(0, (18 : ℚ))]),
      ((23/272 : ℚ), .Q 3 [0, 0, 0, 2, 0, 0, 0, 0, 1, 0] [(0, (18 : ℚ))]),
      ((3/17 : ℚ), .Q 3 [0, 0, 1, 0, 1, 0, 0, 0, 1, 0] [(0, (18 : ℚ))]),
      ((9/68 : ℚ), .Q 3 [0, 1, 0, 0, 0, 0, 1, 1, 0, 0] [(0, (18 : ℚ))]),
      ((107/272 : ℚ), .Q 3 [0, 1, 0, 0, 1, 0, 0, 0, 0, 1] [(0, (18 : ℚ))])] }
theorem a59rsw0_022_ok : a59rsw0_022.ok = true := by decide +kernel

/-- `reduction_small/24_24_n10_m5.json` -/
def a59rsw0_023 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1540 : ℚ), ahi := (59/1400 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 10, m := 5, guard := 0, bound := (649/3808 : ℚ),
    rows := [
      ((53/136 : ℚ), .incl 2),
      ((77/136 : ℚ), .incl 4),
      ((55/136 : ℚ), .plast),
      ((133/272 : ℚ), .Q 0 [0, 0, 1, 0, 1, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((39/136 : ℚ), .Q 0 [1, 0, 0, 0, 0, 0, 0, 0, 1, 1] [(0, (18 : ℚ))]),
      ((61/272 : ℚ), .Q 0 [1, 0, 0, 0, 0, 0, 1, 0, 0, 0] [(0, (7 : ℚ))]),
      ((3/16 : ℚ), .Q 1 [0, 0, 1, 0, 0, 0, 0, 2, 0, 0] [(0, (18 : ℚ))]),
      ((13/16 : ℚ), .Q 1 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((9/34 : ℚ), .Q 2 [0, 0, 0, 0, 1, 1, 1, 0, 0, 0] [(0, (18 : ℚ))]),
      ((47/136 : ℚ), .Q 2 [0, 0, 1, 0, 0, 1, 0, 0, 1, 0] [(0, (18 : ℚ))]),
      ((53/136 : ℚ), .Q 3 [0, 0, 0, 1, 0, 1, 1, 0, 0, 0] [(0, (18 : ℚ))]),
      ((33/272 : ℚ), .Q 3 [0, 1, 0, 0, 0, 0, 1, 0, 0, 2] [(0, (29 : ℚ))]),
      ((5/16 : ℚ), .Q 3 [1, 0, 0, 0, 0, 0, 0, 2, 0, 0] [(0, (18 : ℚ))]),
      ((3/17 : ℚ), .Q 3 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((25/68 : ℚ), .Q 4 [0, 0, 1, 1, 0, 0, 0, 0, 1, 0] [(0, (18 : ℚ))]),
      ((9/136 : ℚ), .Q 4 [0, 1, 0, 1, 0, 0, 0, 0, 0, 1] [(0, (18 : ℚ))])] }
theorem a59rsw0_023_ok : a59rsw0_023.ok = true := by decide +kernel

/-- `reduction_small/25_25_n10_m6.json` -/
def a59rsw0_024 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1540 : ℚ), ahi := (59/1400 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 10, m := 6, guard := 0, bound := (1711/9520 : ℚ),
    rows := [
      ((1 : ℚ), .incl 4),
      ((25/34 : ℚ), .incl 5),
      ((29/68 : ℚ), .plast),
      ((73/136 : ℚ), .Q 0 [0, 1, 0, 0, 0, 1, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((63/136 : ℚ), .Q 0 [1, 0, 0, 0, 0, 0, 0, 0, 1, 1] [(0, (18 : ℚ))]),
      ((121/272 : ℚ), .Q 1 [0, 0, 0, 0, 1, 0, 2, 0, 0, 0] [(0, (18 : ℚ))]),
      ((37/136 : ℚ), .Q 1 [0, 0, 0, 0, 2, 0, 0, 0, 1, 0] [(0, (18 : ℚ))]),
      ((15/136 : ℚ), .Q 1 [0, 1, 0, 0, 0, 0, 1, 0, 0, 1] [(0, (18 : ℚ))]),
      ((47/272 : ℚ), .Q 1 [1, 0, 0, 0, 0, 1, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((61/272 : ℚ), .Q 2 [0, 0, 0, 0, 0, 3, 0, 0, 0, 0] [(0, (18 : ℚ))]),
      ((3/34 : ℚ), .Q 2 [0, 0, 0, 1, 0, 1, 0, 1, 0, 0] [(0, (18 : ℚ))]),
      ((11/34 : ℚ), .Q 2 [0, 0, 2, 0, 0, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((9/34 : ℚ), .Q 2 [1, 0, 0, 0, 0, 0, 0, 1, 1, 0] [(0, (18 : ℚ))]),
      ((27/272 : ℚ), .Q 2 [1, 0, 0, 0, 1, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((11/17 : ℚ), .Q 3 [0, 0, 0, 1, 1, 0, 0, 1, 0, 0] [(0, (18 : ℚ))]),
      ((6/17 : ℚ), .Q 3 [0, 1, 1, 0, 0, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((9/34 : ℚ), .Q 5 [0, 0, 0, 1, 1, 1, 0, 0, 0, 0] [(0, (18 : ℚ))])] }
theorem a59rsw0_024_ok : a59rsw0_024.ok = true := by decide +kernel

def a59rsw0_all : List WCert := [a59rsw0_000, a59rsw0_001, a59rsw0_002, a59rsw0_003, a59rsw0_004, a59rsw0_005, a59rsw0_006, a59rsw0_007, a59rsw0_008, a59rsw0_009, a59rsw0_010, a59rsw0_011, a59rsw0_012, a59rsw0_013, a59rsw0_014, a59rsw0_015, a59rsw0_016, a59rsw0_017, a59rsw0_018, a59rsw0_019, a59rsw0_020, a59rsw0_021, a59rsw0_022, a59rsw0_023, a59rsw0_024]
theorem a59rsw0_all_ok : ∀ c ∈ a59rsw0_all, c.ok = true := by
  intro c hc
  simp only [a59rsw0_all, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a59rsw0_000_ok
  · exact a59rsw0_001_ok
  · exact a59rsw0_002_ok
  · exact a59rsw0_003_ok
  · exact a59rsw0_004_ok
  · exact a59rsw0_005_ok
  · exact a59rsw0_006_ok
  · exact a59rsw0_007_ok
  · exact a59rsw0_008_ok
  · exact a59rsw0_009_ok
  · exact a59rsw0_010_ok
  · exact a59rsw0_011_ok
  · exact a59rsw0_012_ok
  · exact a59rsw0_013_ok
  · exact a59rsw0_014_ok
  · exact a59rsw0_015_ok
  · exact a59rsw0_016_ok
  · exact a59rsw0_017_ok
  · exact a59rsw0_018_ok
  · exact a59rsw0_019_ok
  · exact a59rsw0_020_ok
  · exact a59rsw0_021_ok
  · exact a59rsw0_022_ok
  · exact a59rsw0_023_ok
  · exact a59rsw0_024_ok

end Leanify.ScalarR4.Data
end

section
-- from `Leanify.ScalarR4.Data.A59RSW1`
set_option maxRecDepth 100000
set_option linter.style.longLine false

namespace Leanify.ScalarR4.Data
open Leanify.ScalarR4

/-- `reduction_small/26_26_n10_m7.json` -/
def a59rsw1_000 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1540 : ℚ), ahi := (59/1400 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 10, m := 7, guard := 0, bound := (7139/38080 : ℚ),
    rows := [
      ((1 : ℚ), .incl 4),
      ((1 : ℚ), .incl 5),
      ((75/136 : ℚ), .incl 6),
      ((121/272 : ℚ), .plast),
      ((229/2448 : ℚ), .Q 0 [0, 0, 0, 0, 0, 0, 0, 1, 4, 0] [(0, (40 : ℚ))]),
      ((1/72 : ℚ), .Q 0 [0, 0, 0, 0, 2, 0, 0, 0, 0, 1] [(0, (18 : ℚ))]),
      ((1/2 : ℚ), .Q 0 [0, 0, 0, 2, 0, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((961/2448 : ℚ), .Q 0 [1, 0, 0, 0, 0, 0, 1, 0, 0, 0] [(0, (7 : ℚ))]),
      ((23/272 : ℚ), .Q 1 [0, 0, 0, 0, 0, 0, 2, 1, 1, 0] [(0, (29 : ℚ))]),
      ((1325/2448 : ℚ), .Q 1 [0, 0, 0, 0, 1, 0, 1, 0, 1, 1] [(0, (29 : ℚ))]),
      ((305/816 : ℚ), .Q 1 [0, 0, 0, 0, 1, 1, 0, 1, 0, 0] [(0, (18 : ℚ))]),
      ((1/2448 : ℚ), .Q 1 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((961/2448 : ℚ), .Q 2 [0, 0, 0, 0, 0, 3, 0, 0, 0, 0] [(0, (18 : ℚ))]),
      ((1487/2448 : ℚ), .Q 2 [1, 0, 0, 0, 1, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((1/2448 : ℚ), .Q 3 [0, 0, 0, 0, 2, 0, 1, 0, 0, 0] [(0, (18 : ℚ))]),
      ((1097/2448 : ℚ), .Q 3 [0, 1, 0, 0, 0, 0, 1, 1, 0, 0] [(0, (18 : ℚ))]),
      ((75/136 : ℚ), .Q 3 [0, 1, 1, 0, 0, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((61/136 : ℚ), .Q 6 [0, 0, 1, 0, 1, 1, 0, 0, 0, 0] [(0, (18 : ℚ))])] }
theorem a59rsw1_000_ok : a59rsw1_000.ok = true := by decide +kernel

/-- `reduction_small/27_27_n10_m8.json` -/
def a59rsw1_001 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1540 : ℚ), ahi := (59/1400 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 10, m := 8, guard := 0, bound := (1475/7616 : ℚ),
    rows := [
      ((1 : ℚ), .incl 4),
      ((55/136 : ℚ), .incl 5),
      ((1 : ℚ), .incl 6),
      ((1 : ℚ), .incl 7),
      ((125/272 : ℚ), .plast),
      ((263/340 : ℚ), .Q 0 [0, 0, 0, 0, 1, 0, 1, 1, 0, 0] [(0, (18 : ℚ))]),
      ((3/340 : ℚ), .Q 0 [0, 1, 0, 0, 0, 1, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((37/170 : ℚ), .Q 0 [1, 0, 0, 0, 0, 0, 1, 0, 0, 0] [(0, (7 : ℚ))]),
      ((165/272 : ℚ), .Q 1 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((107/272 : ℚ), .Q 1 [1, 0, 0, 0, 0, 1, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((837/1360 : ℚ), .Q 2 [0, 0, 1, 0, 0, 1, 0, 0, 1, 0] [(0, (18 : ℚ))]),
      ((311/1360 : ℚ), .Q 2 [0, 1, 0, 0, 0, 0, 0, 2, 0, 0] [(0, (18 : ℚ))]),
      ((53/340 : ℚ), .Q 2 [0, 1, 0, 0, 0, 1, 0, 0, 0, 1] [(0, (18 : ℚ))]),
      ((523/1360 : ℚ), .Q 3 [0, 0, 0, 1, 0, 0, 0, 2, 1, 0] [(0, (29 : ℚ))]),
      ((157/680 : ℚ), .Q 3 [0, 0, 0, 1, 0, 1, 1, 0, 0, 0] [(0, (18 : ℚ))]),
      ((523/1360 : ℚ), .Q 3 [0, 0, 1, 1, 0, 0, 0, 0, 0, 1] [(0, (18 : ℚ))]),
      ((281/1360 : ℚ), .Q 5 [0, 0, 0, 0, 3, 0, 0, 0, 0, 0] [(0, (18 : ℚ))]),
      ((529/1360 : ℚ), .Q 5 [1, 0, 0, 0, 0, 0, 2, 0, 0, 0] [(0, (18 : ℚ))])] }
theorem a59rsw1_001_ok : a59rsw1_001.ok = true := by decide +kernel

/-- `reduction_small/28_28_n10_m9.json` -/
def a59rsw1_002 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1540 : ℚ), ahi := (59/1400 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 10, m := 9, guard := 0, bound := (118/595 : ℚ),
    rows := [
      ((15/34 : ℚ), .incl 4),
      ((1 : ℚ), .incl 5),
      ((29/34 : ℚ), .incl 6),
      ((1 : ℚ), .incl 7),
      ((1 : ℚ), .incl 8),
      ((8/17 : ℚ), .plast),
      ((101/136 : ℚ), .Q 0 [0, 0, 0, 1, 0, 0, 0, 2, 0, 0] [(0, (18 : ℚ))]),
      ((35/136 : ℚ), .Q 0 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0] [(0, (18 : ℚ))]),
      ((9/136 : ℚ), .Q 1 [0, 1, 0, 0, 0, 0, 1, 0, 0, 1] [(0, (18 : ℚ))]),
      ((127/136 : ℚ), .Q 1 [1, 0, 0, 0, 0, 1, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((49/68 : ℚ), .Q 2 [0, 0, 0, 0, 1, 1, 1, 0, 0, 0] [(0, (18 : ℚ))]),
      ((19/68 : ℚ), .Q 2 [0, 0, 1, 0, 0, 1, 0, 0, 1, 0] [(0, (18 : ℚ))]),
      ((15/136 : ℚ), .Q 3 [0, 0, 0, 1, 0, 0, 1, 0, 2, 0] [(0, (29 : ℚ))]),
      ((49/68 : ℚ), .Q 3 [0, 0, 1, 0, 1, 0, 0, 0, 1, 0] [(0, (18 : ℚ))]),
      ((7/68 : ℚ), .Q 3 [0, 1, 0, 0, 0, 0, 1, 1, 0, 0] [(0, (18 : ℚ))]),
      ((9/136 : ℚ), .Q 3 [1, 0, 0, 0, 0, 1, 0, 0, 0, 1] [(0, (18 : ℚ))]),
      ((9/68 : ℚ), .Q 4 [0, 0, 0, 0, 0, 0, 0, 2, 2, 3] [(0, (62 : ℚ))]),
      ((29/68 : ℚ), .Q 4 [0, 1, 0, 0, 0, 0, 2, 0, 0, 0] [(0, (18 : ℚ))]),
      ((5/34 : ℚ), .Q 6 [0, 1, 0, 1, 0, 0, 0, 1, 0, 0] [(0, (18 : ℚ))])] }
theorem a59rsw1_002_ok : a59rsw1_002.ok = true := by decide +kernel

/-- `reduction_small/29_29_n10_m10.json` -/
def a59rsw1_003 : WCert :=
  { d := (59/140 : ℚ), alo := (1/25 : ℚ), ahi := (59/1400 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 10, m := 10, guard := 0, bound := (944/4795 : ℚ),
    rows := [
      ((33/137 : ℚ), .incl 1),
      ((1 : ℚ), .incl 2),
      ((1 : ℚ), .incl 3),
      ((12/137 : ℚ), .incl 4),
      ((1 : ℚ), .incl 6),
      ((1 : ℚ), .incl 8),
      ((1 : ℚ), .incl 9),
      ((1/137 : ℚ), .Q 0 [0, 0, 0, 0, 0, 0, 0, 0, 6, 0] [(0, (49 : ℚ))]),
      ((32/137 : ℚ), .Q 0 [0, 0, 1, 0, 1, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((104/137 : ℚ), .overQ 0 [0, 1, 0, 0, 0, 0, 0, 1, 1, 0] ⟨(59/525 : ℚ), (-8/3 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (8/3 : ℚ))] [(0, (43/3 : ℚ))]),
      ((104/137 : ℚ), .Q 1 [1, 0, 0, 0, 0, 1, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((7/137 : ℚ), .Q 4 [0, 0, 0, 1, 1, 0, 0, 0, 2, 0] [(0, (28 : ℚ))]),
      ((85/137 : ℚ), .Q 4 [0, 0, 1, 1, 0, 0, 0, 0, 0, 2] [(0, (28 : ℚ))]),
      ((33/137 : ℚ), .overQ 4 [0, 0, 1, 1, 0, 0, 0, 1, 0, 0] ⟨(59/525 : ℚ), (-8/3 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (8/3 : ℚ))] [(0, (43/3 : ℚ))]),
      ((26/137 : ℚ), .Q 5 [0, 0, 0, 0, 2, 0, 1, 0, 1, 0] [(0, (28 : ℚ))]),
      ((8/137 : ℚ), .Q 5 [0, 0, 1, 0, 0, 0, 2, 0, 1, 0] [(0, (28 : ℚ))]),
      ((33/137 : ℚ), .Q 5 [1, 1, 0, 0, 0, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((70/137 : ℚ), .overQ 5 [0, 0, 1, 1, 0, 0, 1, 0, 0, 0] ⟨(59/525 : ℚ), (-8/3 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (8/3 : ℚ))] [(0, (43/3 : ℚ))]),
      ((58/137 : ℚ), .Q 7 [0, 0, 0, 0, 1, 0, 2, 0, 2, 1] [(0, (49 : ℚ))]),
      ((46/137 : ℚ), .Q 7 [0, 0, 1, 1, 0, 0, 1, 0, 0, 1] [(0, (28 : ℚ))]),
      ((33/137 : ℚ), .overQ 7 [0, 1, 0, 1, 0, 1, 0, 0, 0, 0] ⟨(59/525 : ℚ), (-8/3 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (8/3 : ℚ))] [(0, (43/3 : ℚ))])] }
theorem a59rsw1_003_ok : a59rsw1_003.ok = true := by decide +kernel

/-- `reduction_small/30_30_n9_m9.json` -/
def a59rsw1_004 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1400 : ℚ), ahi := (61/1400 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 9, m := 9, guard := 0, bound := (6588/33775 : ℚ),
    rows := [
      ((101/386 : ℚ), .incl 2),
      ((101/386 : ℚ), .incl 4),
      ((1 : ℚ), .incl 5),
      ((1 : ℚ), .incl 6),
      ((1 : ℚ), .incl 7),
      ((1 : ℚ), .incl 8),
      ((65/193 : ℚ), .Q 0 [0, 0, 0, 0, 1, 0, 2, 0, 0] [(0, (17 : ℚ))]),
      ((20/193 : ℚ), .Q 0 [0, 0, 0, 0, 1, 1, 0, 1, 0] [(0, (17 : ℚ))]),
      ((108/193 : ℚ), .overQ 0 [0, 0, 0, 1, 1, 0, 0, 0, 1] ⟨(61/175 : ℚ), (-8 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (8 : ℚ))] [(0, (8 : ℚ))]),
      ((1 : ℚ), .Q 1 [1, 0, 0, 0, 0, 1, 0, 0, 0] [(0, (7 : ℚ))]),
      ((191/386 : ℚ), .Q 2 [0, 0, 0, 0, 0, 1, 2, 1, 0] [(0, (27 : ℚ))]),
      ((15/772 : ℚ), .Q 2 [0, 0, 0, 2, 0, 0, 0, 0, 1] [(0, (17 : ℚ))]),
      ((173/772 : ℚ), .Q 2 [0, 0, 1, 0, 1, 0, 0, 0, 1] [(0, (17 : ℚ))]),
      ((1 : ℚ), .Q 3 [0, 1, 1, 0, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((231/772 : ℚ), .Q 4 [0, 0, 0, 0, 0, 0, 1, 2, 4] [(0, (57 : ℚ))]),
      ((155/386 : ℚ), .Q 4 [0, 0, 0, 1, 0, 1, 0, 2, 0] [(0, (27 : ℚ))]),
      ((29/772 : ℚ), .Q 4 [0, 0, 1, 0, 1, 0, 1, 0, 0] [(0, (17 : ℚ))])] }
theorem a59rsw1_004_ok : a59rsw1_004.ok = true := by decide +kernel

/-- `reduction_small/31_31_n9_m8.json` -/
def a59rsw1_005 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1400 : ℚ), ahi := (9/200 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 9, m := 8, guard := 0, bound := (477/2425 : ℚ),
    rows := [
      ((1354/4559 : ℚ), .incl 0),
      ((1 : ℚ), .incl 3),
      ((1 : ℚ), .incl 4),
      ((1 : ℚ), .incl 6),
      ((1513/4559 : ℚ), .incl 7),
      ((3205/4559 : ℚ), .Q 0 [0, 0, 0, 2, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((1875/4559 : ℚ), .Q 1 [0, 0, 1, 0, 0, 1, 0, 0, 1] [(0, (17 : ℚ))]),
      ((386/4559 : ℚ), .Q 1 [0, 1, 0, 0, 1, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((2298/4559 : ℚ), .overQ 1 [0, 1, 0, 0, 0, 1, 0, 0, 1] ⟨(9/50 : ℚ), (-4 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (4 : ℚ))] [(0, (12 : ℚ))]),
      ((16/4559 : ℚ), .Q 2 [0, 0, 0, 0, 0, 0, 1, 2, 3] [(0, (47 : ℚ))]),
      ((843/4559 : ℚ), .Q 2 [0, 0, 0, 0, 0, 0, 4, 0, 0] [(0, (27 : ℚ))]),
      ((3020/4559 : ℚ), .Q 2 [1, 0, 0, 0, 0, 0, 0, 2, 0] [(0, (17 : ℚ))]),
      ((680/4559 : ℚ), .Q 2 [1, 0, 0, 0, 1, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((1875/4559 : ℚ), .Q 5 [1, 1, 0, 0, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((2684/4559 : ℚ), .overQ 5 [0, 0, 0, 0, 2, 0, 2, 0, 0] ⟨(9/50 : ℚ), (-4 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (4 : ℚ))] [(0, (22 : ℚ))]),
      ((24/4559 : ℚ), .Q 7 [0, 0, 0, 1, 0, 2, 1, 0, 0] [(0, (27 : ℚ))]),
      ((2684/4559 : ℚ), .Q 7 [0, 0, 1, 1, 1, 0, 0, 0, 0] [(0, (17 : ℚ))]),
      ((338/4559 : ℚ), .Q 7 [1, 0, 0, 0, 0, 1, 1, 0, 1] [(0, (27 : ℚ))])] }
theorem a59rsw1_005_ok : a59rsw1_005.ok = true := by decide +kernel

/-- `reduction_small/32_32_n9_m2.json` -/
def a59rsw1_006 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1400 : ℚ), ahi := (59/1260 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 9, m := 2, guard := 0, bound := (84547/552720 : ℚ),
    rows := [
      ((321/1316 : ℚ), .plast),
      ((190/987 : ℚ), .P [0, 0, 0, 0, 0, 0, 0, 5, 2] [(3, (27 : ℚ)), (7, (26 : ℚ))]),
      ((73/1316 : ℚ), .P [0, 0, 0, 0, 0, 0, 4, 0, 1] [(3, (35/2 : ℚ)), (7, (33/2 : ℚ))]),
      ((37/1974 : ℚ), .P [0, 0, 0, 0, 0, 1, 0, 2, 4] [(3, (27 : ℚ)), (7, (26 : ℚ))]),
      ((1 : ℚ), .P [1, 0, 0, 1, 0, 0, 0, 0, 0] [(3, (3 : ℚ)), (7, (2 : ℚ))]),
      ((1 : ℚ), .Q 0 [0, 1, 0, 0, 1, 0, 0, 0, 0] [(3, (3 : ℚ)), (7, (3 : ℚ))]),
      ((1/2 : ℚ), .Q 1 [0, 0, 2, 0, 0, 0, 0, 0, 0] [(3, (3 : ℚ)), (7, (3 : ℚ))]),
      ((256/987 : ℚ), .overQ 1 [0, 0, 0, 0, 0, 1, 3, 0, 0] ⟨(59/588 : ℚ), (-15/7 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (15/7 : ℚ))] [(3, (80/7 : ℚ)), (7, (80/7 : ℚ))]),
      ((475/1974 : ℚ), .overQ 1 [0, 0, 0, 0, 0, 3, 0, 0, 1] ⟨(59/588 : ℚ), (-15/7 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (15/7 : ℚ))] [(3, (80/7 : ℚ)), (7, (80/7 : ℚ))])] }
theorem a59rsw1_006_ok : a59rsw1_006.ok = true := by decide +kernel

/-- `reduction_small/33_33_n9_m3.json` -/
def a59rsw1_007 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1400 : ℚ), ahi := (59/1260 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 9, m := 3, guard := 0, bound := (13452/82705 : ℚ),
    rows := [
      ((18303/66164 : ℚ), .P [0, 0, 2, 0, 0, 0, 0, 0, 0] [(0, (5 : ℚ)), (3, (1 : ℚ))]),
      ((13029/66164 : ℚ), .P [1, 0, 0, 0, 1, 0, 0, 0, 0] [(0, (5 : ℚ)), (3, (1 : ℚ))]),
      ((4303/33082 : ℚ), .Q 0 [0, 1, 0, 0, 0, 1, 0, 0, 0] [(0, (7 : ℚ))]),
      ((14827/66164 : ℚ), .overQ 0 [0, 1, 0, 0, 1, 0, 0, 0, 0] ⟨(4/35 : ℚ), (-144/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (144/59 : ℚ))] [(0, (210/59 : ℚ))]),
      ((42731/66164 : ℚ), .overQ 0 [1, 0, 0, 0, 0, 1, 0, 0, 0] ⟨(4/35 : ℚ), (-144/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (144/59 : ℚ))] [(0, (210/59 : ℚ))]),
      ((14779/33082 : ℚ), .Q 1 [0, 0, 1, 1, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((4351/33082 : ℚ), .overQ 1 [0, 0, 0, 0, 0, 0, 1, 2, 3] ⟨(4/35 : ℚ), (-144/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (144/59 : ℚ))] [(0, (2570/59 : ℚ))]),
      ((6976/16541 : ℚ), .overQ 1 [0, 1, 0, 0, 0, 0, 1, 1, 0] ⟨(4/35 : ℚ), (-144/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (144/59 : ℚ))] [(0, (800/59 : ℚ))]),
      ((9577/33082 : ℚ), .Q 2 [0, 0, 0, 0, 2, 0, 1, 0, 0] [(0, (17 : ℚ))]),
      ((1738/16541 : ℚ), .Q 2 [0, 0, 0, 1, 0, 0, 0, 3, 0] [(0, (27 : ℚ))]),
      ((14827/66164 : ℚ), .Q 2 [0, 0, 0, 2, 0, 0, 0, 0, 1] [(0, (17 : ℚ))]),
      ((14827/66164 : ℚ), .Q 2 [0, 1, 0, 0, 0, 1, 0, 0, 1] [(0, (17 : ℚ))]),
      ((153/973 : ℚ), .Q 2 [1, 0, 0, 0, 0, 0, 1, 0, 1] [(0, (17 : ℚ))])] }
theorem a59rsw1_007_ok : a59rsw1_007.ok = true := by decide +kernel

/-- `reduction_small/34_34_n9_m4.json` -/
def a59rsw1_008 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1400 : ℚ), ahi := (59/1260 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 9, m := 4, guard := 0, bound := (20768/123025 : ℚ),
    rows := [
      ((1388/3515 : ℚ), .incl 3),
      ((919/3515 : ℚ), .Q 0 [1, 0, 0, 0, 0, 0, 1, 0, 0] [(0, (7 : ℚ))]),
      ((2596/3515 : ℚ), .overQ 0 [0, 1, 0, 0, 1, 0, 0, 0, 0] ⟨(4/35 : ℚ), (-144/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (144/59 : ℚ))] [(0, (210/59 : ℚ))]),
      ((2217/14060 : ℚ), .Q 1 [0, 0, 0, 0, 0, 0, 2, 1, 2] [(0, (37 : ℚ))]),
      ((1/3 : ℚ), .Q 1 [0, 0, 0, 0, 0, 3, 0, 0, 0] [(0, (17 : ℚ))]),
      ((19631/42180 : ℚ), .Q 1 [0, 0, 1, 1, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((919/21090 : ℚ), .Q 1 [0, 1, 0, 0, 0, 0, 0, 0, 3] [(0, (27 : ℚ))]),
      ((595/8436 : ℚ), .Q 2 [0, 0, 2, 0, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((8053/42180 : ℚ), .Q 2 [0, 1, 0, 1, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((2596/3515 : ℚ), .overQ 2 [1, 0, 0, 1, 0, 0, 0, 0, 0] ⟨(4/35 : ℚ), (-144/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (144/59 : ℚ))] [(0, (210/59 : ℚ))]),
      ((649/3515 : ℚ), .Q 3 [0, 0, 0, 0, 0, 0, 2, 1, 3] [(0, (47 : ℚ))]),
      ((1857/14060 : ℚ), .Q 3 [0, 0, 1, 0, 0, 0, 0, 3, 0] [(0, (27 : ℚ))]),
      ((919/3515 : ℚ), .Q 3 [0, 0, 1, 0, 1, 0, 0, 1, 0] [(0, (17 : ℚ))]),
      ((379/14060 : ℚ), .Q 3 [0, 1, 0, 0, 0, 0, 2, 0, 0] [(0, (17 : ℚ))])] }
theorem a59rsw1_008_ok : a59rsw1_008.ok = true := by decide +kernel

/-- `reduction_small/35_35_n9_m5.json` -/
def a59rsw1_009 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1400 : ℚ), ahi := (59/1260 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 9, m := 5, guard := 0, bound := (22184/123025 : ℚ),
    rows := [
      ((1 : ℚ), .incl 3),
      ((524/3515 : ℚ), .incl 4),
      ((10063/24605 : ℚ), .Q 0 [0, 0, 0, 1, 0, 0, 1, 1, 0] [(0, (17 : ℚ))]),
      ((14542/24605 : ℚ), .overQ 0 [1, 0, 0, 0, 0, 1, 0, 0, 0] ⟨(4/35 : ℚ), (-144/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (144/59 : ℚ))] [(0, (210/59 : ℚ))]),
      ((2161/7030 : ℚ), .Q 1 [1, 0, 0, 0, 0, 0, 0, 1, 1] [(0, (17 : ℚ))]),
      ((4609/49210 : ℚ), .overQ 1 [0, 0, 0, 1, 0, 0, 0, 3, 0] ⟨(4/35 : ℚ), (-144/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (144/59 : ℚ))] [(0, (1390/59 : ℚ))]),
      ((14737/24605 : ℚ), .overQ 1 [0, 1, 0, 1, 0, 0, 0, 0, 0] ⟨(4/35 : ℚ), (-144/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (144/59 : ℚ))] [(0, (210/59 : ℚ))]),
      ((1/2 : ℚ), .Q 2 [0, 0, 2, 0, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((13/4921 : ℚ), .Q 2 [0, 1, 0, 0, 0, 0, 1, 1, 0] [(0, (17 : ℚ))]),
      ((4999/49210 : ℚ), .Q 2 [0, 1, 0, 0, 0, 1, 0, 0, 1] [(0, (17 : ℚ))]),
      ((4999/49210 : ℚ), .Q 2 [1, 0, 0, 0, 1, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((14477/49210 : ℚ), .overQ 2 [0, 0, 0, 1, 0, 0, 2, 0, 1] ⟨(4/35 : ℚ), (-144/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (144/59 : ℚ))] [(0, (1390/59 : ℚ))]),
      ((1214/4921 : ℚ), .Q 4 [0, 0, 0, 0, 3, 0, 0, 0, 0] [(0, (17 : ℚ))]),
      ((2161/7030 : ℚ), .Q 4 [0, 0, 0, 1, 1, 1, 0, 0, 0] [(0, (17 : ℚ))]),
      ((14607/49210 : ℚ), .Q 4 [0, 1, 0, 1, 0, 0, 0, 0, 1] [(0, (17 : ℚ))])] }
theorem a59rsw1_009_ok : a59rsw1_009.ok = true := by decide +kernel

/-- `reduction_small/36_36_n9_m6.json` -/
def a59rsw1_010 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1400 : ℚ), ahi := (59/1260 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 9, m := 6, guard := 0, bound := (23364/123025 : ℚ),
    rows := [
      ((3319/3515 : ℚ), .incl 2),
      ((1 : ℚ), .incl 3),
      ((10179/59755 : ℚ), .Q 0 [0, 0, 0, 0, 0, 1, 0, 3, 0] [(0, (27 : ℚ))]),
      ((5322/59755 : ℚ), .Q 0 [1, 0, 0, 0, 0, 0, 1, 0, 0] [(0, (7 : ℚ))]),
      ((61/11951 : ℚ), .overQ 0 [0, 0, 0, 1, 1, 0, 0, 0, 1] ⟨(4/35 : ℚ), (-144/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (144/59 : ℚ))] [(0, (800/59 : ℚ))]),
      ((43949/59755 : ℚ), .overQ 0 [0, 0, 1, 1, 0, 0, 0, 0, 0] ⟨(4/35 : ℚ), (-144/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (144/59 : ℚ))] [(0, (210/59 : ℚ))]),
      ((8654/59755 : ℚ), .Q 1 [0, 0, 0, 1, 0, 0, 2, 0, 0] [(0, (17 : ℚ))]),
      ((36492/59755 : ℚ), .Q 1 [1, 0, 0, 0, 0, 1, 0, 0, 0] [(0, (7 : ℚ))]),
      ((14609/59755 : ℚ), .overQ 1 [1, 0, 0, 0, 0, 0, 0, 2, 0] ⟨(4/35 : ℚ), (-144/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (144/59 : ℚ))] [(0, (800/59 : ℚ))]),
      ((196/3515 : ℚ), .Q 2 [1, 0, 0, 0, 1, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((12779/59755 : ℚ), .Q 4 [0, 0, 2, 0, 0, 0, 0, 0, 1] [(0, (17 : ℚ))]),
      ((6542/59755 : ℚ), .Q 4 [0, 2, 0, 0, 0, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((2475/11951 : ℚ), .overQ 4 [0, 0, 0, 1, 0, 0, 3, 0, 0] ⟨(4/35 : ℚ), (-144/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (144/59 : ℚ))] [(0, (1390/59 : ℚ))]),
      ((28059/59755 : ℚ), .overQ 4 [0, 0, 0, 1, 2, 0, 0, 0, 0] ⟨(4/35 : ℚ), (-144/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (144/59 : ℚ))] [(0, (800/59 : ℚ))]),
      ((13084/59755 : ℚ), .Q 5 [0, 0, 0, 2, 0, 1, 0, 0, 0] [(0, (17 : ℚ))]),
      ((46671/59755 : ℚ), .Q 5 [0, 1, 1, 0, 0, 0, 0, 0, 1] [(0, (17 : ℚ))])] }
theorem a59rsw1_010_ok : a59rsw1_010.ok = true := by decide +kernel

/-- `reduction_small/37_37_n9_m7.json` -/
def a59rsw1_011 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1400 : ℚ), ahi := (59/1260 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 9, m := 7, guard := 0, bound := (24308/123025 : ℚ),
    rows := [
      ((1 : ℚ), .incl 3),
      ((45169/56240 : ℚ), .incl 4),
      ((54959/56240 : ℚ), .incl 5),
      ((8509/56240 : ℚ), .Q 0 [0, 0, 0, 0, 0, 2, 1, 0, 0] [(0, (17 : ℚ))]),
      ((4593/11248 : ℚ), .Q 0 [1, 0, 0, 0, 0, 0, 0, 0, 2] [(0, (17 : ℚ))]),
      ((3843/28120 : ℚ), .overQ 0 [0, 0, 0, 0, 0, 0, 0, 5, 0] ⟨(4/35 : ℚ), (-144/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (144/59 : ℚ))] [(0, (1980/59 : ℚ))]),
      ((427/1406 : ℚ), .overQ 0 [0, 0, 1, 1, 0, 0, 0, 0, 0] ⟨(4/35 : ℚ), (-144/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (144/59 : ℚ))] [(0, (210/59 : ℚ))]),
      ((1833/2812 : ℚ), .overQ 1 [0, 0, 0, 1, 0, 1, 1, 0, 0] ⟨(4/35 : ℚ), (-144/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (144/59 : ℚ))] [(0, (800/59 : ℚ))]),
      ((979/2812 : ℚ), .overQ 1 [0, 0, 2, 0, 0, 0, 0, 0, 0] ⟨(4/35 : ℚ), (-144/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (144/59 : ℚ))] [(0, (210/59 : ℚ))]),
      ((1781/5624 : ℚ), .Q 2 [0, 0, 0, 1, 1, 0, 0, 1, 0] [(0, (17 : ℚ))]),
      ((6655/11248 : ℚ), .Q 2 [1, 0, 0, 0, 1, 0, 0, 0, 0] [(0, (7 : ℚ))]),
      ((1031/11248 : ℚ), .overQ 2 [0, 0, 0, 1, 1, 0, 0, 0, 2] ⟨(4/35 : ℚ), (-144/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (144/59 : ℚ))] [(0, (1390/59 : ℚ))]),
      ((11071/56240 : ℚ), .overQ 4 [0, 0, 0, 2, 0, 1, 0, 0, 0] ⟨(4/35 : ℚ), (-144/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (144/59 : ℚ))] [(0, (800/59 : ℚ))]),
      ((1281/56240 : ℚ), .Q 5 [0, 0, 0, 2, 0, 1, 0, 0, 0] [(0, (17 : ℚ))]),
      ((45169/56240 : ℚ), .Q 6 [0, 1, 0, 0, 1, 1, 0, 0, 0] [(0, (17 : ℚ))]),
      ((11071/56240 : ℚ), .Q 6 [0, 1, 0, 1, 0, 0, 1, 0, 0] [(0, (17 : ℚ))])] }
theorem a59rsw1_011_ok : a59rsw1_011.ok = true := by decide +kernel

/-- `reduction_small/38_38_n9_m9.json` -/
def a59rsw1_012 : WCert :=
  { d := (59/140 : ℚ), alo := (61/1400 : ℚ), ahi := (9/200 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 9, m := 9, guard := 0, bound := (1377/7150 : ℚ),
    rows := [
      ((19/286 : ℚ), .incl 2),
      ((17/26 : ℚ), .incl 3),
      ((1 : ℚ), .incl 5),
      ((1 : ℚ), .incl 6),
      ((1 : ℚ), .incl 7),
      ((1 : ℚ), .incl 8),
      ((20/143 : ℚ), .overQ 0 [0, 0, 1, 1, 0, 0, 0, 0, 0] ⟨(9/100 : ℚ), (-2 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (2 : ℚ))] [(0, (4 : ℚ))]),
      ((123/143 : ℚ), .overQ 0 [1, 0, 0, 0, 0, 1, 0, 0, 0] ⟨(9/100 : ℚ), (-2 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (2 : ℚ))] [(0, (4 : ℚ))]),
      ((36/143 : ℚ), .Q 1 [0, 0, 0, 1, 0, 1, 1, 0, 0] [(0, (16 : ℚ))]),
      ((173/858 : ℚ), .Q 1 [0, 0, 0, 2, 0, 0, 0, 0, 1] [(0, (16 : ℚ))]),
      ((349/858 : ℚ), .overQ 1 [0, 1, 0, 1, 0, 0, 0, 0, 0] ⟨(9/100 : ℚ), (-2 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (2 : ℚ))] [(0, (4 : ℚ))]),
      ((20/143 : ℚ), .overQ 1 [1, 0, 0, 0, 1, 0, 0, 0, 0] ⟨(9/100 : ℚ), (-2 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (2 : ℚ))] [(0, (4 : ℚ))]),
      ((197/858 : ℚ), .Q 2 [0, 0, 0, 0, 0, 0, 3, 0, 3] [(0, (45 : ℚ))]),
      ((95/858 : ℚ), .Q 2 [0, 0, 0, 0, 0, 2, 0, 0, 4] [(0, (45 : ℚ))]),
      ((509/858 : ℚ), .overQ 2 [0, 1, 1, 0, 0, 0, 0, 0, 0] ⟨(9/100 : ℚ), (-2 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (2 : ℚ))] [(0, (4 : ℚ))]),
      ((41/143 : ℚ), .Q 3 [0, 0, 0, 0, 3, 0, 0, 0, 0] [(0, (16 : ℚ))]),
      ((17/286 : ℚ), .Q 3 [0, 0, 0, 2, 0, 0, 1, 0, 0] [(0, (16 : ℚ))]),
      ((2/3 : ℚ), .Q 4 [0, 0, 0, 0, 0, 1, 1, 3, 1] [(0, (45 : ℚ))]),
      ((1/3 : ℚ), .Q 4 [0, 0, 1, 1, 0, 0, 1, 0, 0] [(0, (16 : ℚ))])] }
theorem a59rsw1_012_ok : a59rsw1_012.ok = true := by decide +kernel

/-- `reduction_small/39_39_n9_m8.json` -/
def a59rsw1_013 : WCert :=
  { d := (59/140 : ℚ), alo := (9/200 : ℚ), ahi := (59/1260 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 9, m := 8, guard := 0, bound := (4189/21875 : ℚ),
    rows := [
      ((569/625 : ℚ), .incl 2),
      ((1 : ℚ), .incl 5),
      ((1 : ℚ), .incl 6),
      ((1 : ℚ), .incl 7),
      ((284/625 : ℚ), .plast),
      ((138/625 : ℚ), .Q 0 [0, 0, 0, 0, 0, 0, 2, 3, 0] [(0, (34 : ℚ))]),
      ((189/625 : ℚ), .Q 0 [0, 0, 1, 1, 0, 0, 0, 0, 0] [(0, (6 : ℚ))]),
      ((261/625 : ℚ), .Q 0 [0, 1, 0, 0, 1, 0, 0, 0, 0] [(0, (6 : ℚ))]),
      ((37/625 : ℚ), .Q 0 [1, 0, 0, 0, 0, 1, 0, 0, 0] [(0, (6 : ℚ))]),
      ((226/625 : ℚ), .Q 1 [0, 0, 2, 0, 0, 0, 0, 0, 0] [(0, (6 : ℚ))]),
      ((364/625 : ℚ), .Q 1 [0, 1, 0, 1, 0, 0, 0, 0, 0] [(0, (6 : ℚ))]),
      ((7/125 : ℚ), .Q 1 [1, 0, 0, 0, 1, 0, 0, 0, 0] [(0, (6 : ℚ))]),
      ((56/625 : ℚ), .Q 2 [0, 0, 0, 0, 0, 1, 2, 2, 0] [(0, (34 : ℚ))]),
      ((72/625 : ℚ), .Q 3 [0, 0, 0, 1, 0, 0, 2, 1, 1] [(0, (34 : ℚ))]),
      ((553/625 : ℚ), .Q 3 [1, 0, 1, 0, 0, 0, 0, 0, 0] [(0, (6 : ℚ))]),
      ((296/625 : ℚ), .Q 4 [0, 0, 0, 0, 0, 3, 0, 2, 0] [(0, (34 : ℚ))]),
      ((12/125 : ℚ), .Q 4 [0, 0, 0, 0, 1, 0, 3, 1, 0] [(0, (34 : ℚ))]),
      ((269/625 : ℚ), .Q 4 [0, 0, 0, 0, 1, 1, 2, 0, 1] [(0, (34 : ℚ))])] }
theorem a59rsw1_013_ok : a59rsw1_013.ok = true := by decide +kernel

/-- `reduction_small/40_40_n9_m9.json` -/
def a59rsw1_014 : WCert :=
  { d := (59/140 : ℚ), alo := (9/200 : ℚ), ahi := (59/1260 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 9, m := 9, guard := 0, bound := (4248/21875 : ℚ),
    rows := [
      ((79/125 : ℚ), .incl 0),
      ((138/625 : ℚ), .incl 4),
      ((1 : ℚ), .incl 5),
      ((1 : ℚ), .incl 6),
      ((1 : ℚ), .incl 7),
      ((1 : ℚ), .incl 8),
      ((288/625 : ℚ), .plast),
      ((46/125 : ℚ), .Q 0 [1, 0, 0, 0, 0, 1, 0, 0, 0] [(0, (6 : ℚ))]),
      ((1 : ℚ), .Q 1 [1, 0, 0, 0, 1, 0, 0, 0, 0] [(0, (6 : ℚ))]),
      ((23/125 : ℚ), .Q 2 [0, 0, 0, 1, 0, 0, 1, 2, 1] [(0, (34 : ℚ))]),
      ((102/125 : ℚ), .Q 2 [0, 1, 1, 0, 0, 0, 0, 0, 0] [(0, (6 : ℚ))]),
      ((23/125 : ℚ), .Q 3 [0, 0, 0, 0, 0, 0, 5, 0, 0] [(0, (34 : ℚ))]),
      ((138/625 : ℚ), .Q 3 [0, 0, 0, 0, 1, 2, 0, 0, 2] [(0, (34 : ℚ))]),
      ((257/625 : ℚ), .Q 3 [0, 0, 0, 1, 0, 0, 1, 3, 0] [(0, (34 : ℚ))]),
      ((13/125 : ℚ), .Q 3 [0, 0, 1, 0, 0, 0, 1, 2, 1] [(0, (34 : ℚ))]),
      ((2/25 : ℚ), .Q 3 [1, 0, 1, 0, 0, 0, 0, 0, 0] [(0, (6 : ℚ))]),
      ((119/625 : ℚ), .Q 4 [0, 0, 0, 0, 0, 2, 2, 1, 0] [(0, (34 : ℚ))]),
      ((253/625 : ℚ), .Q 4 [0, 0, 0, 1, 0, 2, 0, 0, 2] [(0, (34 : ℚ))]),
      ((23/125 : ℚ), .Q 4 [1, 1, 0, 0, 0, 0, 0, 0, 0] [(0, (6 : ℚ))])] }
theorem a59rsw1_014_ok : a59rsw1_014.ok = true := by decide +kernel

/-- `reduction_small/41_41_n8_m7.json` -/
def a59rsw1_015 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1260 : ℚ), ahi := (1/20 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 8, m := 7, guard := 0, bound := (817/4200 : ℚ),
    rows := [
      ((23/210 : ℚ), .incl 1),
      ((1 : ℚ), .incl 3),
      ((1 : ℚ), .incl 4),
      ((1 : ℚ), .incl 6),
      ((31/315 : ℚ), .Q 0 [0, 0, 0, 0, 0, 1, 1, 3] [(0, (33 : ℚ))]),
      ((377/630 : ℚ), .Q 0 [0, 1, 0, 0, 0, 0, 1, 1] [(0, (15 : ℚ))]),
      ((191/630 : ℚ), .overQ 0 [0, 0, 0, 1, 1, 0, 1, 0] ⟨(19/40 : ℚ), (-19/2 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (19/2 : ℚ))] [(0, (9/2 : ℚ))]),
      ((47/315 : ℚ), .Q 1 [0, 0, 0, 0, 2, 1, 0, 0] [(0, (15 : ℚ))]),
      ((29/126 : ℚ), .Q 1 [0, 0, 2, 0, 0, 0, 0, 0] [(0, (6 : ℚ))]),
      ((17/42 : ℚ), .Q 1 [0, 1, 0, 1, 0, 0, 0, 0] [(0, (6 : ℚ))]),
      ((67/630 : ℚ), .overQ 1 [0, 1, 0, 0, 1, 0, 0, 1] ⟨(19/40 : ℚ), (-19/2 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (19/2 : ℚ))] [(0, (9/2 : ℚ))]),
      ((79/105 : ℚ), .Q 2 [0, 0, 0, 1, 1, 1, 0, 0] [(0, (15 : ℚ))]),
      ((26/105 : ℚ), .Q 2 [1, 0, 0, 0, 0, 0, 2, 0] [(0, (15 : ℚ))]),
      ((53/630 : ℚ), .Q 5 [0, 0, 0, 0, 0, 0, 6, 0] [(0, (42 : ℚ))]),
      ((34/63 : ℚ), .Q 5 [0, 0, 1, 1, 1, 0, 0, 0] [(0, (15 : ℚ))]),
      ((79/210 : ℚ), .Q 5 [2, 0, 0, 0, 0, 0, 0, 0] [(0, (6 : ℚ))])] }
theorem a59rsw1_015_ok : a59rsw1_015.ok = true := by decide +kernel

/-- `reduction_small/42_42_n8_m8.json` -/
def a59rsw1_016 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1260 : ℚ), ahi := (1/20 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 8, m := 8, guard := 0, bound := (209/1050 : ℚ),
    rows := [
      ((1 : ℚ), .incl 1),
      ((2/105 : ℚ), .incl 2),
      ((1 : ℚ), .incl 4),
      ((1 : ℚ), .incl 6),
      ((1 : ℚ), .incl 7),
      ((569/1575 : ℚ), .Q 0 [0, 0, 1, 0, 0, 1, 0, 1] [(0, (15 : ℚ))]),
      ((283/525 : ℚ), .Q 0 [0, 1, 0, 0, 1, 0, 0, 0] [(0, (6 : ℚ))]),
      ((2/105 : ℚ), .overQ 0 [0, 0, 0, 1, 1, 0, 1, 0] ⟨(19/40 : ℚ), (-19/2 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (19/2 : ℚ))] [(0, (9/2 : ℚ))]),
      ((127/1575 : ℚ), .overQ 0 [0, 0, 1, 0, 1, 0, 0, 1] ⟨(19/40 : ℚ), (-19/2 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (19/2 : ℚ))] [(0, (9/2 : ℚ))]),
      ((596/1575 : ℚ), .Q 2 [0, 0, 0, 1, 0, 0, 3, 0] [(0, (24 : ℚ))]),
      ((446/1575 : ℚ), .Q 2 [0, 0, 0, 1, 1, 0, 0, 2] [(0, (24 : ℚ))]),
      ((503/1575 : ℚ), .overQ 2 [0, 0, 0, 1, 0, 2, 0, 1] ⟨(19/40 : ℚ), (-19/2 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (19/2 : ℚ))] [(0, (27/2 : ℚ))]),
      ((74/175 : ℚ), .Q 3 [0, 1, 0, 0, 0, 0, 2, 1] [(0, (24 : ℚ))]),
      ((101/175 : ℚ), .Q 3 [1, 0, 1, 0, 0, 0, 0, 0] [(0, (6 : ℚ))]),
      ((283/525 : ℚ), .Q 5 [0, 1, 0, 0, 2, 0, 0, 0] [(0, (15 : ℚ))]),
      ((131/525 : ℚ), .Q 5 [0, 2, 0, 0, 0, 0, 0, 1] [(0, (15 : ℚ))]),
      ((37/175 : ℚ), .Q 5 [2, 0, 0, 0, 0, 0, 0, 0] [(0, (6 : ℚ))])] }
theorem a59rsw1_016_ok : a59rsw1_016.ok = true := by decide +kernel

/-- `reduction_small/43_43_n8_m2.json` -/
def a59rsw1_017 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1260 : ℚ), ahi := (59/1120 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 8, m := 2, guard := 0, bound := (2773/17080 : ℚ),
    rows := [
      ((47/122 : ℚ), .plast),
      ((5/61 : ℚ), .P [0, 1, 1, 0, 0, 0, 0, 0] [(0, (4 : ℚ)), (3, (1 : ℚ))]),
      ((10/61 : ℚ), .P [1, 0, 0, 0, 0, 0, 0, 3] [(0, (22 : ℚ)), (3, (1 : ℚ))]),
      ((1/2 : ℚ), .P [1, 0, 0, 0, 0, 0, 2, 0] [(0, (13 : ℚ)), (3, (1 : ℚ))]),
      ((41/122 : ℚ), .P [1, 0, 0, 1, 0, 0, 0, 0] [(0, (4 : ℚ)), (3, (1 : ℚ))]),
      ((1/2 : ℚ), .Q 0 [0, 0, 0, 0, 1, 2, 0, 0] [(0, (15 : ℚ))]),
      ((15/122 : ℚ), .Q 0 [0, 0, 0, 1, 1, 0, 0, 1] [(0, (15 : ℚ))]),
      ((23/61 : ℚ), .Q 0 [0, 1, 0, 0, 1, 0, 0, 0] [(0, (6 : ℚ))]),
      ((28/61 : ℚ), .Q 1 [0, 0, 2, 0, 0, 0, 0, 0] [(0, (6 : ℚ))]),
      ((33/61 : ℚ), .Q 1 [0, 1, 0, 1, 0, 0, 0, 0] [(0, (6 : ℚ))])] }
theorem a59rsw1_017_ok : a59rsw1_017.ok = true := by decide +kernel

/-- `reduction_small/44_44_n8_m3.json` -/
def a59rsw1_018 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1260 : ℚ), ahi := (59/1120 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 8, m := 3, guard := 0, bound := (2773/17080 : ℚ),
    rows := [
      ((47/122 : ℚ), .plast),
      ((5/61 : ℚ), .P [1, 0, 0, 0, 0, 0, 2, 0] [(0, (15 : ℚ)), (8, (1 : ℚ))]),
      ((1/2 : ℚ), .Q 0 [0, 0, 0, 0, 1, 2, 0, 0] [(0, (15 : ℚ))]),
      ((15/122 : ℚ), .Q 0 [0, 0, 0, 1, 1, 0, 0, 1] [(0, (15 : ℚ))]),
      ((23/61 : ℚ), .Q 0 [0, 1, 0, 0, 1, 0, 0, 0] [(0, (6 : ℚ))]),
      ((28/61 : ℚ), .Q 1 [0, 0, 2, 0, 0, 0, 0, 0] [(0, (6 : ℚ))]),
      ((33/61 : ℚ), .Q 1 [0, 1, 0, 1, 0, 0, 0, 0] [(0, (6 : ℚ))]),
      ((5/61 : ℚ), .Q 2 [0, 1, 1, 0, 0, 0, 0, 0] [(0, (6 : ℚ))]),
      ((10/61 : ℚ), .Q 2 [1, 0, 0, 0, 0, 0, 0, 3] [(0, (24 : ℚ))]),
      ((51/122 : ℚ), .Q 2 [1, 0, 0, 0, 0, 0, 2, 0] [(0, (15 : ℚ))]),
      ((41/122 : ℚ), .Q 2 [1, 0, 0, 1, 0, 0, 0, 0] [(0, (6 : ℚ))])] }
theorem a59rsw1_018_ok : a59rsw1_018.ok = true := by decide +kernel

/-- `reduction_small/45_45_n8_m4.json` -/
def a59rsw1_019 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1260 : ℚ), ahi := (59/1120 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 8, m := 4, guard := 0, bound := (2183/12460 : ℚ),
    rows := [
      ((60/89 : ℚ), .incl 3),
      ((37/89 : ℚ), .plast),
      ((67/712 : ℚ), .Q 0 [0, 0, 0, 1, 0, 1, 1, 0] [(0, (15 : ℚ))]),
      ((189/356 : ℚ), .Q 0 [0, 0, 0, 1, 1, 0, 0, 1] [(0, (15 : ℚ))]),
      ((3/8 : ℚ), .Q 0 [1, 0, 0, 0, 0, 1, 0, 0] [(0, (6 : ℚ))]),
      ((19/356 : ℚ), .Q 1 [0, 0, 0, 0, 0, 3, 0, 1] [(0, (24 : ℚ))]),
      ((2/89 : ℚ), .Q 1 [0, 0, 0, 0, 2, 1, 0, 0] [(0, (15 : ℚ))]),
      ((151/356 : ℚ), .Q 1 [0, 0, 0, 1, 1, 0, 1, 0] [(0, (15 : ℚ))]),
      ((1/2 : ℚ), .Q 1 [0, 0, 2, 0, 0, 0, 0, 0] [(0, (6 : ℚ))]),
      ((19/712 : ℚ), .Q 2 [0, 0, 0, 0, 0, 0, 5, 0] [(0, (33 : ℚ))]),
      ((31/89 : ℚ), .Q 2 [0, 1, 0, 0, 0, 1, 1, 0] [(0, (15 : ℚ))]),
      ((5/8 : ℚ), .Q 2 [1, 0, 0, 1, 0, 0, 0, 0] [(0, (6 : ℚ))]),
      ((29/89 : ℚ), .Q 3 [0, 2, 0, 0, 0, 0, 0, 0] [(0, (6 : ℚ))])] }
theorem a59rsw1_019_ok : a59rsw1_019.ok = true := by decide +kernel

/-- `reduction_small/46_46_n8_m5.json` -/
def a59rsw1_020 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1260 : ℚ), ahi := (59/1120 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 8, m := 5, guard := 0, bound := (4661/24920 : ℚ),
    rows := [
      ((436/445 : ℚ), .incl 3),
      ((209/445 : ℚ), .incl 4),
      ((79/178 : ℚ), .plast),
      ((836/1335 : ℚ), .Q 0 [0, 0, 1, 1, 0, 0, 0, 0] [(0, (6 : ℚ))]),
      ((142/1335 : ℚ), .Q 0 [1, 0, 0, 0, 0, 0, 0, 2] [(0, (15 : ℚ))]),
      ((119/445 : ℚ), .Q 0 [1, 0, 0, 0, 0, 1, 0, 0] [(0, (6 : ℚ))]),
      ((917/2670 : ℚ), .Q 1 [0, 0, 0, 2, 0, 0, 0, 1] [(0, (15 : ℚ))]),
      ((499/2670 : ℚ), .Q 1 [0, 0, 2, 0, 0, 0, 0, 0] [(0, (6 : ℚ))]),
      ((209/445 : ℚ), .Q 1 [0, 1, 0, 0, 0, 0, 2, 0] [(0, (15 : ℚ))]),
      ((27/445 : ℚ), .Q 2 [0, 0, 0, 0, 0, 3, 1, 0] [(0, (24 : ℚ))]),
      ((418/1335 : ℚ), .Q 2 [0, 0, 0, 0, 3, 0, 0, 0] [(0, (15 : ℚ))]),
      ((836/1335 : ℚ), .Q 2 [1, 0, 0, 1, 0, 0, 0, 0] [(0, (6 : ℚ))]),
      ((9/445 : ℚ), .Q 3 [0, 0, 0, 2, 0, 1, 0, 0] [(0, (15 : ℚ))]),
      ((236/445 : ℚ), .Q 4 [0, 1, 0, 0, 1, 1, 0, 0] [(0, (15 : ℚ))])] }
theorem a59rsw1_020_ok : a59rsw1_020.ok = true := by decide +kernel

/-- `reduction_small/47_47_n8_m6.json` -/
def a59rsw1_021 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1260 : ℚ), ahi := (59/1120 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 8, m := 6, guard := 0, bound := (4897/24920 : ℚ),
    rows := [
      ((32/89 : ℚ), .incl 0),
      ((81/89 : ℚ), .incl 2),
      ((1 : ℚ), .incl 3),
      ((83/178 : ℚ), .plast),
      ((187/890 : ℚ), .Q 0 [0, 0, 0, 0, 0, 1, 3, 0] [(0, (24 : ℚ))]),
      ((63/890 : ℚ), .Q 0 [0, 0, 0, 0, 1, 0, 0, 4] [(0, (33 : ℚ))]),
      ((32/89 : ℚ), .Q 0 [1, 0, 0, 0, 0, 1, 0, 0] [(0, (6 : ℚ))]),
      ((223/890 : ℚ), .Q 1 [0, 0, 0, 0, 1, 1, 1, 1] [(0, (24 : ℚ))]),
      ((53/445 : ℚ), .Q 1 [0, 0, 0, 1, 1, 0, 1, 0] [(0, (15 : ℚ))]),
      ((561/890 : ℚ), .Q 1 [0, 0, 2, 0, 0, 0, 0, 0] [(0, (6 : ℚ))]),
      ((8/89 : ℚ), .Q 2 [0, 0, 1, 0, 0, 2, 0, 0] [(0, (15 : ℚ))]),
      ((1 : ℚ), .Q 4 [1, 1, 0, 0, 0, 0, 0, 0] [(0, (6 : ℚ))]),
      ((196/445 : ℚ), .Q 5 [0, 0, 0, 3, 0, 0, 0, 0] [(0, (15 : ℚ))]),
      ((249/445 : ℚ), .Q 5 [0, 0, 1, 1, 1, 0, 0, 0] [(0, (15 : ℚ))])] }
theorem a59rsw1_021_ok : a59rsw1_021.ok = true := by decide +kernel

/-- `reduction_small/48_48_n8_m7.json` -/
def a59rsw1_022 : WCert :=
  { d := (59/140 : ℚ), alo := (1/20 : ℚ), ahi := (59/1120 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 8, m := 7, guard := 0, bound := (1429/7308 : ℚ),
    rows := [
      ((94/783 : ℚ), .incl 1),
      ((1 : ℚ), .incl 3),
      ((223/261 : ℚ), .incl 4),
      ((248/783 : ℚ), .incl 5),
      ((1 : ℚ), .incl 6),
      ((91/261 : ℚ), .plast),
      ((86/261 : ℚ), .Q 0 [0, 0, 0, 1, 1, 0, 1, 0] [(0, (14 : ℚ))]),
      ((175/261 : ℚ), .Q 0 [0, 0, 1, 0, 0, 1, 1, 0] [(0, (14 : ℚ))]),
      ((461/783 : ℚ), .Q 1 [0, 0, 0, 2, 0, 0, 1, 0] [(0, (14 : ℚ))]),
      ((124/783 : ℚ), .Q 1 [0, 1, 0, 0, 1, 0, 0, 1] [(0, (14 : ℚ))]),
      ((104/783 : ℚ), .Q 1 [1, 0, 0, 0, 0, 0, 2, 0] [(0, (14 : ℚ))]),
      ((253/783 : ℚ), .Q 2 [0, 1, 0, 0, 0, 2, 0, 0] [(0, (14 : ℚ))]),
      ((386/783 : ℚ), .Q 2 [0, 1, 0, 1, 0, 0, 0, 1] [(0, (14 : ℚ))]),
      ((16/87 : ℚ), .overQ 2 [1, 0, 1, 0, 0, 0, 0, 0] ⟨(37/140 : ℚ), (-5 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (5 : ℚ))] []),
      ((38/261 : ℚ), .Q 4 [0, 1, 1, 0, 0, 0, 1, 0] [(0, (14 : ℚ))]),
      ((535/783 : ℚ), .Q 5 [1, 0, 0, 0, 2, 0, 0, 0] [(0, (14 : ℚ))])] }
theorem a59rsw1_022_ok : a59rsw1_022.ok = true := by decide +kernel

/-- `reduction_small/49_49_n8_m8.json` -/
def a59rsw1_023 : WCert :=
  { d := (59/140 : ℚ), alo := (1/20 : ℚ), ahi := (59/1120 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 8, m := 8, guard := 0, bound := (1711/8610 : ℚ),
    rows := [
      ((1 : ℚ), .incl 2),
      ((1 : ℚ), .incl 3),
      ((21/41 : ℚ), .incl 4),
      ((1 : ℚ), .incl 6),
      ((88/123 : ℚ), .incl 7),
      ((58/123 : ℚ), .plast),
      ((46/123 : ℚ), .Q 0 [0, 0, 0, 1, 0, 2, 0, 0] [(0, (14 : ℚ))]),
      ((77/123 : ℚ), .Q 0 [0, 1, 0, 0, 0, 0, 2, 0] [(0, (14 : ℚ))]),
      ((14/41 : ℚ), .Q 1 [0, 0, 0, 2, 0, 0, 1, 0] [(0, (14 : ℚ))]),
      ((27/41 : ℚ), .Q 1 [0, 0, 1, 1, 0, 0, 0, 1] [(0, (14 : ℚ))]),
      ((6/41 : ℚ), .Q 4 [0, 0, 1, 0, 1, 0, 0, 4] [(0, (39 : ℚ))]),
      ((31/123 : ℚ), .Q 4 [0, 0, 2, 0, 0, 1, 0, 0] [(0, (14 : ℚ))]),
      ((11/123 : ℚ), .Q 4 [0, 1, 0, 0, 2, 0, 0, 0] [(0, (14 : ℚ))]),
      ((73/123 : ℚ), .Q 5 [1, 0, 0, 0, 2, 0, 0, 0] [(0, (14 : ℚ))]),
      ((50/123 : ℚ), .Q 5 [1, 0, 1, 0, 0, 0, 1, 0] [(0, (14 : ℚ))]),
      ((35/123 : ℚ), .Q 7 [0, 1, 1, 1, 0, 0, 0, 0] [(0, (14 : ℚ))])] }
theorem a59rsw1_023_ok : a59rsw1_023.ok = true := by decide +kernel

/-- `reduction_small/50_50_n7_m6.json` -/
def a59rsw1_024 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1120 : ℚ), ahi := (11/200 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 7, m := 6, guard := 0, bound := (11033/59080 : ℚ),
    rows := [
      ((893/1477 : ℚ), .incl 3),
      ((1 : ℚ), .incl 4),
      ((1 : ℚ), .incl 5),
      ((1/2 : ℚ), .overQ 0 [0, 0, 2, 0, 0, 0, 0] ⟨(11/520 : ℚ), (-5/13 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (5/13 : ℚ))] [(0, (60/13 : ℚ))]),
      ((1/2 : ℚ), .overQ 0 [1, 0, 0, 0, 1, 0, 0] ⟨(11/520 : ℚ), (-5/13 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (5/13 : ℚ))] [(0, (60/13 : ℚ))]),
      ((3/4 : ℚ), .overQ 1 [0, 1, 0, 0, 0, 2, 0] ⟨(11/520 : ℚ), (-5/13 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (5/13 : ℚ))] [(0, (164/13 : ℚ))]),
      ((1/4 : ℚ), .overQ 1 [1, 0, 0, 1, 0, 0, 0] ⟨(11/520 : ℚ), (-5/13 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (5/13 : ℚ))] [(0, (60/13 : ℚ))]),
      ((447/1477 : ℚ), .overQ 2 [0, 0, 0, 0, 2, 0, 3] ⟨(11/520 : ℚ), (-5/13 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (5/13 : ℚ))] [(0, (372/13 : ℚ))]),
      ((447/5908 : ℚ), .overQ 2 [0, 0, 0, 0, 2, 2, 0] ⟨(11/520 : ℚ), (-5/13 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (5/13 : ℚ))] [(0, (268/13 : ℚ))]),
      ((3673/5908 : ℚ), .overQ 2 [0, 0, 0, 2, 1, 0, 0] ⟨(11/520 : ℚ), (-5/13 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (5/13 : ℚ))] [(0, (164/13 : ℚ))]),
      ((101/2954 : ℚ), .overQ 3 [0, 0, 0, 0, 2, 2, 1] ⟨(33/26 : ℚ), (-300/13 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (300/13 : ℚ))] [(0, (64/13 : ℚ))]),
      ((171/2954 : ℚ), .overQ 3 [0, 0, 0, 1, 0, 3, 1] ⟨(33/26 : ℚ), (-300/13 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (300/13 : ℚ))] [(0, (64/13 : ℚ))]),
      ((45/844 : ℚ), .overQ 3 [0, 0, 0, 1, 1, 2, 0] ⟨(11/520 : ℚ), (-5/13 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (5/13 : ℚ))] [(0, (268/13 : ℚ))]),
      ((1/4 : ℚ), .overQ 3 [1, 1, 0, 0, 0, 0, 0] ⟨(11/520 : ℚ), (-5/13 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (5/13 : ℚ))] [(0, (60/13 : ℚ))])] }
theorem a59rsw1_024_ok : a59rsw1_024.ok = true := by decide +kernel

def a59rsw1_all : List WCert := [a59rsw1_000, a59rsw1_001, a59rsw1_002, a59rsw1_003, a59rsw1_004, a59rsw1_005, a59rsw1_006, a59rsw1_007, a59rsw1_008, a59rsw1_009, a59rsw1_010, a59rsw1_011, a59rsw1_012, a59rsw1_013, a59rsw1_014, a59rsw1_015, a59rsw1_016, a59rsw1_017, a59rsw1_018, a59rsw1_019, a59rsw1_020, a59rsw1_021, a59rsw1_022, a59rsw1_023, a59rsw1_024]
theorem a59rsw1_all_ok : ∀ c ∈ a59rsw1_all, c.ok = true := by
  intro c hc
  simp only [a59rsw1_all, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a59rsw1_000_ok
  · exact a59rsw1_001_ok
  · exact a59rsw1_002_ok
  · exact a59rsw1_003_ok
  · exact a59rsw1_004_ok
  · exact a59rsw1_005_ok
  · exact a59rsw1_006_ok
  · exact a59rsw1_007_ok
  · exact a59rsw1_008_ok
  · exact a59rsw1_009_ok
  · exact a59rsw1_010_ok
  · exact a59rsw1_011_ok
  · exact a59rsw1_012_ok
  · exact a59rsw1_013_ok
  · exact a59rsw1_014_ok
  · exact a59rsw1_015_ok
  · exact a59rsw1_016_ok
  · exact a59rsw1_017_ok
  · exact a59rsw1_018_ok
  · exact a59rsw1_019_ok
  · exact a59rsw1_020_ok
  · exact a59rsw1_021_ok
  · exact a59rsw1_022_ok
  · exact a59rsw1_023_ok
  · exact a59rsw1_024_ok

end Leanify.ScalarR4.Data
end

section
-- from `Leanify.ScalarR4.Data.A59RSW2`
set_option maxRecDepth 100000
set_option linter.style.longLine false

namespace Leanify.ScalarR4.Data
open Leanify.ScalarR4

/-- `reduction_small/51_51_n7_m7.json` -/
def a59rsw2_000 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1120 : ℚ), ahi := (11/200 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 7, m := 7, guard := 0, bound := (649/3376 : ℚ),
    rows := [
      ((235/1477 : ℚ), .incl 1),
      ((1021/2954 : ℚ), .incl 3),
      ((1 : ℚ), .incl 4),
      ((1 : ℚ), .incl 5),
      ((1 : ℚ), .incl 6),
      ((277/2954 : ℚ), .overQ 0 [0, 0, 0, 0, 2, 0, 2] ⟨(11/520 : ℚ), (-5/13 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (5/13 : ℚ))] [(0, (268/13 : ℚ))]),
      ((2677/2954 : ℚ), .overQ 0 [0, 1, 0, 1, 0, 0, 0] ⟨(11/520 : ℚ), (-5/13 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (5/13 : ℚ))] [(0, (60/13 : ℚ))]),
      ((20/211 : ℚ), .overQ 1 [0, 0, 0, 0, 0, 4, 1] ⟨(33/26 : ℚ), (-300/13 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (300/13 : ℚ))] [(0, (64/13 : ℚ))]),
      ((137/1477 : ℚ), .overQ 1 [0, 0, 0, 1, 0, 0, 4] ⟨(11/520 : ℚ), (-5/13 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (5/13 : ℚ))] [(0, (372/13 : ℚ))]),
      ((965/1477 : ℚ), .overQ 1 [0, 0, 1, 0, 1, 1, 0] ⟨(11/520 : ℚ), (-5/13 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (5/13 : ℚ))] [(0, (164/13 : ℚ))]),
      ((512/1477 : ℚ), .overQ 2 [0, 0, 1, 1, 0, 1, 0] ⟨(11/520 : ℚ), (-5/13 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (5/13 : ℚ))] [(0, (164/13 : ℚ))]),
      ((965/1477 : ℚ), .overQ 2 [1, 0, 0, 0, 1, 0, 1] ⟨(11/520 : ℚ), (-5/13 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (5/13 : ℚ))] [(0, (164/13 : ℚ))]),
      ((81/1477 : ℚ), .overQ 3 [0, 0, 0, 0, 0, 5, 0] ⟨(11/520 : ℚ), (-5/13 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (5/13 : ℚ))] [(0, (372/13 : ℚ))]),
      ((747/2954 : ℚ), .overQ 3 [0, 1, 0, 0, 2, 0, 0] ⟨(11/520 : ℚ), (-5/13 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (5/13 : ℚ))] [(0, (164/13 : ℚ))]),
      ((512/1477 : ℚ), .overQ 3 [1, 0, 0, 0, 0, 1, 2] ⟨(11/520 : ℚ), (-5/13 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (5/13 : ℚ))] [(0, (268/13 : ℚ))])] }
theorem a59rsw2_000_ok : a59rsw2_000.ok = true := by decide +kernel

/-- `reduction_small/52_52_n7_m2.json` -/
def a59rsw2_001 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1120 : ℚ), ahi := (59/980 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 7, m := 2, guard := 0, bound := (76/465 : ℚ),
    rows := [
      ((1942/5487 : ℚ), .plast),
      ((1565/16461 : ℚ), .P [0, 1, 0, 0, 0, 2, 0] [(0, (12 : ℚ)), (3, (1 : ℚ))]),
      ((10201/16461 : ℚ), .P [1, 0, 0, 1, 0, 0, 0] [(0, (4 : ℚ)), (3, (1 : ℚ))]),
      ((2753/16461 : ℚ), .overQ 0 [0, 0, 0, 0, 0, 2, 3] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (1704/59 : ℚ))]),
      ((132/1829 : ℚ), .overQ 0 [0, 0, 2, 0, 0, 0, 0] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (288/59 : ℚ))]),
      ((6260/16461 : ℚ), .overQ 0 [0, 1, 0, 1, 0, 0, 0] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (288/59 : ℚ))]),
      ((6260/16461 : ℚ), .overQ 0 [1, 0, 0, 0, 1, 0, 0] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (288/59 : ℚ))]),
      ((7825/16461 : ℚ), .overQ 1 [0, 0, 1, 0, 1, 1, 0] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (760/59 : ℚ))]),
      ((264/1829 : ℚ), .overQ 1 [0, 1, 0, 0, 1, 0, 1] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (760/59 : ℚ))]),
      ((6260/16461 : ℚ), .overQ 1 [0, 1, 1, 0, 0, 0, 0] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (288/59 : ℚ))])] }
theorem a59rsw2_001_ok : a59rsw2_001.ok = true := by decide +kernel

/-- `reduction_small/53_53_n7_m3.json` -/
def a59rsw2_002 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1120 : ℚ), ahi := (59/980 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 7, m := 3, guard := 0, bound := (319/1890 : ℚ),
    rows := [
      ((313/1593 : ℚ), .incl 2),
      ((584/1593 : ℚ), .plast),
      ((1009/4779 : ℚ), .overQ 0 [0, 0, 0, 0, 0, 2, 3] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (1704/59 : ℚ))]),
      ((2803/14337 : ℚ), .overQ 0 [0, 0, 2, 0, 0, 0, 0] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (288/59 : ℚ))]),
      ((2789/14337 : ℚ), .overQ 0 [0, 1, 0, 1, 0, 0, 0] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (288/59 : ℚ))]),
      ((1906/4779 : ℚ), .overQ 0 [1, 0, 0, 0, 1, 0, 0] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (288/59 : ℚ))]),
      ((2761/14337 : ℚ), .overQ 1 [0, 0, 0, 0, 1, 3, 0] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (1232/59 : ℚ))]),
      ((11548/14337 : ℚ), .overQ 1 [0, 1, 1, 0, 0, 0, 0] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (288/59 : ℚ))]),
      ((28/14337 : ℚ), .overQ 1 [1, 0, 0, 1, 0, 0, 0] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (288/59 : ℚ))]),
      ((2929/14337 : ℚ), .Q 2 [0, 0, 0, 1, 2, 0, 0] [(0, (14 : ℚ))]),
      ((8591/14337 : ℚ), .Q 2 [1, 0, 0, 1, 0, 0, 0] [(0, (6 : ℚ))])] }
theorem a59rsw2_002_ok : a59rsw2_002.ok = true := by decide +kernel

/-- `reduction_small/54_54_n7_m4.json` -/
def a59rsw2_003 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1120 : ℚ), ahi := (59/980 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 7, m := 4, guard := 0, bound := (857/4725 : ℚ),
    rows := [
      ((7864/7965 : ℚ), .incl 3),
      ((3023/7965 : ℚ), .plast),
      ((101/2655 : ℚ), .overQ 0 [0, 0, 0, 2, 0, 0, 1] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (760/59 : ℚ))]),
      ((2554/2655 : ℚ), .overQ 0 [1, 0, 0, 0, 1, 0, 0] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (288/59 : ℚ))]),
      ((1277/2655 : ℚ), .overQ 1 [0, 0, 0, 2, 0, 1, 0] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (760/59 : ℚ))]),
      ((101/2655 : ℚ), .overQ 1 [0, 0, 1, 0, 1, 1, 0] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (760/59 : ℚ))]),
      ((1277/2655 : ℚ), .overQ 1 [0, 1, 1, 0, 0, 0, 0] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (288/59 : ℚ))]),
      ((196/885 : ℚ), .overQ 2 [0, 0, 0, 2, 0, 0, 2] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (1232/59 : ℚ))]),
      ((1277/2655 : ℚ), .overQ 2 [0, 0, 1, 1, 0, 1, 0] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (760/59 : ℚ))]),
      ((689/2655 : ℚ), .overQ 2 [0, 2, 0, 0, 0, 0, 0] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (288/59 : ℚ))]),
      ((101/2655 : ℚ), .overQ 2 [1, 0, 0, 0, 0, 0, 3] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (1232/59 : ℚ))]),
      ((101/7965 : ℚ), .Q 3 [0, 0, 0, 2, 0, 0, 2] [(0, (22 : ℚ))])] }
theorem a59rsw2_003_ok : a59rsw2_003.ok = true := by decide +kernel

/-- `reduction_small/55_55_n7_m5.json` -/
def a59rsw2_004 : WCert :=
  { d := (59/140 : ℚ), alo := (59/1120 : ℚ), ahi := (59/980 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 7, m := 5, guard := 0, bound := (45253/234192 : ℚ),
    rows := [
      ((3907/16728 : ℚ), .incl 0),
      ((3105/5576 : ℚ), .incl 3),
      ((1 : ℚ), .incl 4),
      ((845/2091 : ℚ), .plast),
      ((1753/8364 : ℚ), .overQ 0 [0, 0, 0, 0, 3, 0, 0] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (760/59 : ℚ))]),
      ((3105/5576 : ℚ), .overQ 0 [0, 1, 0, 1, 0, 0, 0] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (288/59 : ℚ))]),
      ((1753/16728 : ℚ), .overQ 1 [0, 0, 0, 0, 1, 3, 0] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (1232/59 : ℚ))]),
      ((14975/16728 : ℚ), .overQ 1 [1, 0, 0, 1, 0, 0, 0] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (288/59 : ℚ))]),
      ((1753/16728 : ℚ), .overQ 2 [0, 0, 0, 1, 0, 3, 0] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (1232/59 : ℚ))]),
      ((3105/5576 : ℚ), .overQ 2 [0, 0, 1, 0, 2, 0, 0] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (760/59 : ℚ))]),
      ((1035/5576 : ℚ), .overQ 2 [1, 0, 0, 0, 0, 2, 0] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (760/59 : ℚ))]),
      ((2555/16728 : ℚ), .overQ 2 [1, 0, 0, 0, 1, 0, 1] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (760/59 : ℚ))]),
      ((2471/5576 : ℚ), .overQ 3 [0, 1, 1, 0, 0, 0, 1] ⟨(1/140 : ℚ), (-7/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (7/59 : ℚ))] [(0, (760/59 : ℚ))])] }
theorem a59rsw2_004_ok : a59rsw2_004.ok = true := by decide +kernel

/-- `reduction_small/56_56_n7_m7.json` -/
def a59rsw2_005 : WCert :=
  { d := (59/140 : ℚ), alo := (11/200 : ℚ), ahi := (23/400 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 7, m := 7, guard := 0, bound := (23989/122100 : ℚ),
    rows := [
      ((653/1221 : ℚ), .incl 0),
      ((59/1221 : ℚ), .incl 3),
      ((1 : ℚ), .incl 4),
      ((1 : ℚ), .incl 5),
      ((1 : ℚ), .incl 6),
      ((568/1221 : ℚ), .Q 0 [0, 0, 2, 0, 0, 0, 0] [(0, (5 : ℚ))]),
      ((1 : ℚ), .Q 1 [1, 0, 0, 1, 0, 0, 0] [(0, (5 : ℚ))]),
      ((350/1221 : ℚ), .Q 2 [0, 2, 0, 0, 0, 0, 0] [(0, (5 : ℚ))]),
      ((51/407 : ℚ), .overQ 2 [0, 0, 0, 0, 0, 2, 5] ⟨(207/1400 : ℚ), (-18/7 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (18/7 : ℚ))] [(0, (283/7 : ℚ))]),
      ((718/1221 : ℚ), .overQ 2 [0, 0, 0, 0, 3, 1, 0] ⟨(23/140 : ℚ), (-20/7 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (20/7 : ℚ))] [(0, (120/7 : ℚ))]),
      ((521/1221 : ℚ), .Q 3 [1, 1, 0, 0, 0, 0, 0] [(0, (5 : ℚ))]),
      ((365/1221 : ℚ), .overQ 3 [0, 0, 0, 0, 0, 3, 4] ⟨(207/1400 : ℚ), (-18/7 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (18/7 : ℚ))] [(0, (283/7 : ℚ))]),
      ((59/1221 : ℚ), .overQ 3 [0, 0, 0, 1, 2, 1, 0] ⟨(23/140 : ℚ), (-20/7 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (20/7 : ℚ))] [(0, (120/7 : ℚ))]),
      ((85/1221 : ℚ), .overQ 3 [0, 0, 1, 0, 2, 0, 1] ⟨(23/140 : ℚ), (-20/7 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (20/7 : ℚ))] [(0, (120/7 : ℚ))]),
      ((4/37 : ℚ), .overQ 3 [1, 0, 0, 0, 0, 2, 1] ⟨(23/140 : ℚ), (-20/7 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (20/7 : ℚ))] [(0, (120/7 : ℚ))])] }
theorem a59rsw2_005_ok : a59rsw2_005.ok = true := by decide +kernel

/-- `reduction_small/57_57_n7_m6.json` -/
def a59rsw2_006 : WCert :=
  { d := (59/140 : ℚ), alo := (11/200 : ℚ), ahi := (59/980 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 7, m := 6, guard := 0, bound := (115581/580244 : ℚ),
    rows := [
      ((4247/41446 : ℚ), .incl 1),
      ((17218/20723 : ℚ), .incl 2),
      ((31417/41446 : ℚ), .incl 4),
      ((1 : ℚ), .incl 5),
      ((11359/41446 : ℚ), .plast),
      ((456/1219 : ℚ), .Q 0 [0, 0, 2, 0, 0, 0, 0] [(0, (5 : ℚ))]),
      ((763/1219 : ℚ), .Q 0 [1, 0, 0, 0, 1, 0, 0] [(0, (5 : ℚ))]),
      ((37199/41446 : ℚ), .Q 1 [0, 1, 1, 0, 0, 0, 0] [(0, (5 : ℚ))]),
      ((3505/20723 : ℚ), .Q 2 [1, 0, 1, 0, 0, 0, 0] [(0, (5 : ℚ))]),
      ((4247/20723 : ℚ), .Q 3 [1, 1, 0, 0, 0, 0, 0] [(0, (5 : ℚ))]),
      ((11564/20723 : ℚ), .overQ 3 [0, 0, 0, 1, 2, 1, 0] ⟨(59/714 : ℚ), (-70/51 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (70/51 : ℚ))] [(0, (950/51 : ℚ))]),
      ((9159/41446 : ℚ), .overQ 3 [0, 0, 0, 2, 0, 2, 0] ⟨(59/714 : ℚ), (-70/51 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (70/51 : ℚ))] [(0, (950/51 : ℚ))]),
      ((665/41446 : ℚ), .overQ 3 [0, 0, 1, 0, 1, 2, 0] ⟨(59/714 : ℚ), (-70/51 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (70/51 : ℚ))] [(0, (950/51 : ℚ))]),
      ((10029/41446 : ℚ), .overQ 4 [0, 0, 0, 0, 0, 4, 3] ⟨(177/2380 : ℚ), (-21/17 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (21/17 : ℚ))] [(0, (710/17 : ℚ))])] }
theorem a59rsw2_006_ok : a59rsw2_006.ok = true := by decide +kernel

/-- `reduction_small/58_58_n7_m7.json` -/
def a59rsw2_007 : WCert :=
  { d := (59/140 : ℚ), alo := (23/400 : ℚ), ahi := (59/980 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 7, m := 7, guard := 0, bound := (767/3890 : ℚ),
    rows := [
      ((265/389 : ℚ), .incl 2),
      ((344/389 : ℚ), .incl 3),
      ((62/389 : ℚ), .incl 4),
      ((1 : ℚ), .incl 5),
      ((1 : ℚ), .incl 6),
      ((182/389 : ℚ), .plast),
      ((34/389 : ℚ), .Q 0 [0, 0, 0, 1, 2, 0, 0] [(0, (12 : ℚ))]),
      ((327/389 : ℚ), .Q 0 [0, 0, 1, 1, 0, 0, 1] [(0, (12 : ℚ))]),
      ((28/389 : ℚ), .Q 0 [1, 0, 0, 0, 0, 1, 1] [(0, (12 : ℚ))]),
      ((28/389 : ℚ), .Q 1 [0, 0, 0, 0, 2, 0, 4] [(0, (34 : ℚ))]),
      ((361/389 : ℚ), .Q 1 [1, 0, 0, 0, 0, 2, 0] [(0, (12 : ℚ))]),
      ((124/389 : ℚ), .Q 2 [0, 0, 0, 3, 0, 0, 0] [(0, (12 : ℚ))]),
      ((28/389 : ℚ), .Q 3 [0, 1, 0, 0, 0, 1, 4] [(0, (34 : ℚ))]),
      ((17/389 : ℚ), .Q 3 [0, 2, 0, 0, 0, 0, 1] [(0, (12 : ℚ))]),
      ((327/389 : ℚ), .Q 4 [0, 1, 1, 0, 1, 0, 0] [(0, (12 : ℚ))])] }
theorem a59rsw2_007_ok : a59rsw2_007.ok = true := by decide +kernel

/-- `reduction_small/59_59_n6_m5.json` -/
def a59rsw2_008 : WCert :=
  { d := (59/140 : ℚ), alo := (59/980 : ℚ), ahi := (1/16 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 6, m := 5, guard := 0, bound := (23/121 : ℚ),
    rows := [
      ((1 : ℚ), .incl 3),
      ((116/121 : ℚ), .incl 4),
      ((1 : ℚ), .Q 0 [1, 0, 0, 0, 1, 0] [(0, (5 : ℚ))]),
      ((38/121 : ℚ), .Q 1 [0, 0, 0, 0, 3, 1] [(0, (19 : ℚ))]),
      ((78/121 : ℚ), .Q 1 [0, 0, 1, 1, 0, 1] [(0, (12 : ℚ))]),
      ((5/121 : ℚ), .Q 1 [0, 1, 1, 0, 0, 0] [(0, (5 : ℚ))]),
      ((27/121 : ℚ), .Q 2 [0, 0, 0, 3, 0, 0] [(0, (12 : ℚ))]),
      ((58/121 : ℚ), .Q 2 [0, 2, 0, 0, 0, 0] [(0, (5 : ℚ))]),
      ((36/121 : ℚ), .overQ 2 [0, 0, 1, 2, 0, 0] ⟨(23/36 : ℚ), (-92/9 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (92/9 : ℚ))] [(0, (7/9 : ℚ))]),
      ((3/121 : ℚ), .Q 4 [0, 0, 0, 3, 0, 1] [(0, (19 : ℚ))]),
      ((2/121 : ℚ), .Q 4 [0, 0, 1, 1, 1, 1] [(0, (19 : ℚ))])] }
theorem a59rsw2_008_ok : a59rsw2_008.ok = true := by decide +kernel

/-- `reduction_small/60_60_n6_m6.json` -/
def a59rsw2_009 : WCert :=
  { d := (59/140 : ℚ), alo := (59/980 : ℚ), ahi := (1/16 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 6, m := 6, guard := 0, bound := (621/3146 : ℚ),
    rows := [
      ((662/1573 : ℚ), .incl 0),
      ((662/1573 : ℚ), .incl 3),
      ((1 : ℚ), .incl 4),
      ((1 : ℚ), .incl 5),
      ((911/1573 : ℚ), .Q 0 [0, 0, 1, 0, 1, 1] [(0, (12 : ℚ))]),
      ((1 : ℚ), .Q 1 [1, 0, 0, 1, 0, 0] [(0, (5 : ℚ))]),
      ((167/3146 : ℚ), .Q 2 [0, 0, 0, 0, 4, 0] [(0, (19 : ℚ))]),
      ((331/1573 : ℚ), .Q 2 [0, 0, 2, 0, 0, 1] [(0, (12 : ℚ))]),
      ((1497/3146 : ℚ), .Q 2 [0, 2, 0, 0, 0, 0] [(0, (5 : ℚ))]),
      ((410/1573 : ℚ), .overQ 2 [1, 0, 0, 1, 0, 1] ⟨(23/36 : ℚ), (-92/9 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (92/9 : ℚ))] [(0, (7/9 : ℚ))]),
      ((53/143 : ℚ), .Q 3 [0, 0, 0, 0, 3, 2] [(0, (26 : ℚ))]),
      ((252/1573 : ℚ), .Q 3 [1, 0, 0, 1, 0, 1] [(0, (12 : ℚ))]),
      ((76/1573 : ℚ), .overQ 3 [0, 1, 0, 0, 2, 1] ⟨(23/36 : ℚ), (-92/9 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (92/9 : ℚ))] [(0, (70/9 : ℚ))])] }
theorem a59rsw2_009_ok : a59rsw2_009.ok = true := by decide +kernel

/-- `reduction_small/61_61_n6_m2.json` -/
def a59rsw2_010 : WCert :=
  { d := (59/140 : ℚ), alo := (59/980 : ℚ), ahi := (59/840 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 6, m := 2, guard := 0, bound := (4071/24010 : ℚ),
    rows := [
      ((107/1029 : ℚ), .P [0, 0, 2, 0, 0, 1] [(0, (10 : ℚ)), (3, (1 : ℚ))]),
      ((319/1029 : ℚ), .P [0, 1, 0, 0, 2, 0] [(0, (10 : ℚ)), (3, (1 : ℚ))]),
      ((391/2058 : ℚ), .Q 0 [0, 0, 0, 1, 2, 0] [(0, (12 : ℚ))]),
      ((247/1029 : ℚ), .overQ 0 [0, 1, 1, 0, 0, 0] ⟨(23/140 : ℚ), (-138/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (138/59 : ℚ))] [(0, (98/59 : ℚ))]),
      ((391/686 : ℚ), .overQ 0 [1, 0, 0, 1, 0, 0] ⟨(23/140 : ℚ), (-138/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (138/59 : ℚ))] [(0, (98/59 : ℚ))]),
      ((463/1029 : ℚ), .Q 1 [0, 1, 1, 0, 0, 0] [(0, (5 : ℚ))]),
      ((225/686 : ℚ), .Q 1 [1, 0, 0, 0, 0, 2] [(0, (12 : ℚ))]),
      ((247/2058 : ℚ), .overQ 1 [0, 0, 0, 2, 0, 2] ⟨(23/140 : ℚ), (-138/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (138/59 : ℚ))] [(0, (924/59 : ℚ))]),
      ((5/49 : ℚ), .overQ 1 [1, 0, 1, 0, 0, 0] ⟨(23/140 : ℚ), (-138/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (138/59 : ℚ))] [(0, (98/59 : ℚ))])] }
theorem a59rsw2_010_ok : a59rsw2_010.ok = true := by decide +kernel

/-- `reduction_small/62_62_n6_m3.json` -/
def a59rsw2_011 : WCert :=
  { d := (59/140 : ℚ), alo := (59/980 : ℚ), ahi := (59/840 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 6, m := 3, guard := 0, bound := (12213/67340 : ℚ),
    rows := [
      ((201/481 : ℚ), .incl 2),
      ((36/481 : ℚ), .Q 0 [0, 0, 2, 0, 0, 0] [(0, (5 : ℚ))]),
      ((237/962 : ℚ), .Q 0 [0, 1, 0, 0, 0, 2] [(0, (12 : ℚ))]),
      ((36/481 : ℚ), .Q 0 [0, 1, 0, 1, 0, 0] [(0, (5 : ℚ))]),
      ((581/962 : ℚ), .overQ 0 [1, 0, 0, 1, 0, 0] ⟨(23/140 : ℚ), (-138/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (138/59 : ℚ))] [(0, (98/59 : ℚ))]),
      ((86/481 : ℚ), .Q 1 [0, 1, 1, 0, 0, 0] [(0, (5 : ℚ))]),
      ((309/962 : ℚ), .Q 1 [1, 0, 0, 1, 0, 0] [(0, (5 : ℚ))]),
      ((1/2 : ℚ), .overQ 1 [0, 1, 0, 0, 2, 0] ⟨(23/140 : ℚ), (-138/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (138/59 : ℚ))] [(0, (511/59 : ℚ))]),
      ((244/481 : ℚ), .Q 2 [0, 0, 2, 0, 0, 1] [(0, (12 : ℚ))]),
      ((36/481 : ℚ), .Q 2 [1, 0, 1, 0, 0, 0] [(0, (5 : ℚ))])] }
theorem a59rsw2_011_ok : a59rsw2_011.ok = true := by decide +kernel

/-- `reduction_small/63_63_n6_m4.json` -/
def a59rsw2_012 : WCert :=
  { d := (59/140 : ℚ), alo := (59/980 : ℚ), ahi := (59/840 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 6, m := 4, guard := 0, bound := (9499/48100 : ℚ),
    rows := [
      ((7223/19240 : ℚ), .incl 0),
      ((453/740 : ℚ), .incl 1),
      ((3863/19240 : ℚ), .incl 2),
      ((12017/19240 : ℚ), .overQ 0 [1, 0, 0, 1, 0, 0] ⟨(23/140 : ℚ), (-138/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (138/59 : ℚ))] [(0, (98/59 : ℚ))]),
      ((121/1480 : ℚ), .Q 1 [0, 0, 0, 0, 1, 4] [(0, (26 : ℚ))]),
      ((453/1480 : ℚ), .overQ 1 [0, 2, 0, 0, 0, 0] ⟨(23/140 : ℚ), (-138/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (138/59 : ℚ))] [(0, (98/59 : ℚ))]),
      ((2031/3848 : ℚ), .Q 2 [0, 0, 2, 0, 0, 1] [(0, (12 : ℚ))]),
      ((2611/9620 : ℚ), .overQ 2 [1, 0, 0, 0, 2, 0] ⟨(23/140 : ℚ), (-138/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (138/59 : ℚ))] [(0, (511/59 : ℚ))]),
      ((7223/19240 : ℚ), .Q 3 [0, 1, 0, 1, 1, 0] [(0, (12 : ℚ))]),
      ((2793/19240 : ℚ), .Q 3 [0, 1, 1, 0, 0, 1] [(0, (12 : ℚ))]),
      ((1153/2405 : ℚ), .Q 3 [1, 1, 0, 0, 0, 0] [(0, (5 : ℚ))])] }
theorem a59rsw2_012_ok : a59rsw2_012.ok = true := by decide +kernel

/-- `reduction_small/64_64_n6_m5.json` -/
def a59rsw2_013 : WCert :=
  { d := (59/140 : ℚ), alo := (1/16 : ℚ), ahi := (13/200 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 6, m := 5, guard := 0, bound := (599/3150 : ℚ),
    rows := [
      ((1/9 : ℚ), .incl 0),
      ((1 : ℚ), .incl 3),
      ((1 : ℚ), .incl 4),
      ((2/3 : ℚ), .dom 1),
      ((5/9 : ℚ), .Q 0 [0, 0, 0, 2, 1, 0] [(0, (11 : ℚ))]),
      ((1/9 : ℚ), .Q 0 [0, 0, 1, 0, 2, 0] [(0, (11 : ℚ))]),
      ((2/9 : ℚ), .overQ 0 [0, 1, 1, 0, 0, 0] ⟨(37/140 : ℚ), (-4 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (4 : ℚ))] []),
      ((2/9 : ℚ), .Q 1 [0, 1, 0, 0, 2, 0] [(0, (11 : ℚ))]),
      ((7/9 : ℚ), .Q 1 [1, 0, 0, 0, 1, 1] [(0, (11 : ℚ))]),
      ((4/9 : ℚ), .Q 2 [0, 0, 1, 2, 0, 0] [(0, (11 : ℚ))]),
      ((2/9 : ℚ), .Q 2 [0, 1, 1, 0, 0, 1] [(0, (11 : ℚ))]),
      ((1/3 : ℚ), .overQ 2 [1, 1, 0, 0, 0, 0] ⟨(37/140 : ℚ), (-4 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (4 : ℚ))] [])] }
theorem a59rsw2_013_ok : a59rsw2_013.ok = true := by decide +kernel

/-- `reduction_small/65_65_n6_m6.json` -/
def a59rsw2_014 : WCert :=
  { d := (59/140 : ℚ), alo := (1/16 : ℚ), ahi := (13/200 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 6, m := 6, guard := 0, bound := (39/200 : ℚ),
    rows := [
      ((1 : ℚ), .incl 3),
      ((1 : ℚ), .incl 4),
      ((1 : ℚ), .incl 5),
      ((3 : ℚ), .dom 1),
      ((1 : ℚ), .Q 0 [1, 0, 0, 0, 0, 2] [(0, (11 : ℚ))]),
      ((1 : ℚ), .Q 1 [0, 1, 0, 0, 2, 0] [(0, (11 : ℚ))]),
      ((1 : ℚ), .Q 2 [0, 0, 1, 2, 0, 0] [(0, (11 : ℚ))])] }
theorem a59rsw2_014_ok : a59rsw2_014.ok = true := by decide +kernel

/-- `reduction_small/66_66_n6_m6.json` -/
def a59rsw2_015 : WCert :=
  { d := (59/140 : ℚ), alo := (13/200 : ℚ), ahi := (1/15 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 6, m := 6, guard := 0, bound := (414/2105 : ℚ),
    rows := [
      ((1031/1263 : ℚ), .incl 1),
      ((401/1263 : ℚ), .incl 2),
      ((1157/1263 : ℚ), .incl 3),
      ((1 : ℚ), .incl 4),
      ((341/1263 : ℚ), .Q 0 [0, 1, 0, 0, 1, 1] [(0, (11 : ℚ))]),
      ((272/1263 : ℚ), .overQ 0 [0, 1, 0, 0, 0, 3] ⟨(3/35 : ℚ), (-9/7 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (9/7 : ℚ))] [(0, (110/7 : ℚ))]),
      ((650/1263 : ℚ), .overQ 0 [0, 1, 1, 0, 0, 0] ⟨(6/35 : ℚ), (-18/7 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (18/7 : ℚ))] [(0, (10/7 : ℚ))]),
      ((232/1263 : ℚ), .overQ 1 [0, 2, 0, 0, 0, 0] ⟨(6/35 : ℚ), (-18/7 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (18/7 : ℚ))] [(0, (10/7 : ℚ))]),
      ((862/1263 : ℚ), .overQ 2 [0, 0, 0, 2, 2, 0] ⟨(3/35 : ℚ), (-9/7 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (9/7 : ℚ))] [(0, (110/7 : ℚ))]),
      ((106/1263 : ℚ), .Q 3 [1, 0, 1, 0, 0, 1] [(0, (11 : ℚ))]),
      ((106/1263 : ℚ), .Q 5 [0, 1, 2, 0, 0, 0] [(0, (11 : ℚ))]),
      ((232/421 : ℚ), .Q 5 [1, 0, 1, 1, 0, 0] [(0, (11 : ℚ))]),
      ((461/1263 : ℚ), .Q 5 [1, 1, 0, 0, 1, 0] [(0, (11 : ℚ))])] }
theorem a59rsw2_015_ok : a59rsw2_015.ok = true := by decide +kernel

/-- `reduction_small/67_67_n6_m5.json` -/
def a59rsw2_016 : WCert :=
  { d := (59/140 : ℚ), alo := (13/200 : ℚ), ahi := (59/840 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 6, m := 5, guard := 0, bound := (41123/208880 : ℚ),
    rows := [
      ((452/1119 : ℚ), .incl 0),
      ((1 : ℚ), .incl 1),
      ((1775/2238 : ℚ), .incl 4),
      ((125/746 : ℚ), .plast),
      ((667/1119 : ℚ), .overQ 0 [0, 1, 1, 0, 0, 0] ⟨(177/3080 : ℚ), (-9/11 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (9/11 : ℚ))] [(0, (35/11 : ℚ))]),
      ((1 : ℚ), .overQ 2 [1, 1, 0, 0, 0, 0] ⟨(177/3080 : ℚ), (-9/11 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (9/11 : ℚ))] [(0, (35/11 : ℚ))]),
      ((1/3 : ℚ), .overQ 3 [0, 0, 0, 3, 1, 0] ⟨(177/6160 : ℚ), (-9/22 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (9/22 : ℚ))] [(0, (365/22 : ℚ))]),
      ((68/1119 : ℚ), .overQ 3 [0, 0, 2, 0, 1, 1] ⟨(177/6160 : ℚ), (-9/22 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (9/22 : ℚ))] [(0, (365/22 : ℚ))]),
      ((136/1119 : ℚ), .overQ 3 [0, 1, 0, 0, 3, 0] ⟨(177/6160 : ℚ), (-9/22 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (9/22 : ℚ))] [(0, (365/22 : ℚ))]),
      ((316/1119 : ℚ), .overQ 3 [0, 1, 1, 0, 0, 2] ⟨(177/6160 : ℚ), (-9/22 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (9/22 : ℚ))] [(0, (365/22 : ℚ))]),
      ((226/1119 : ℚ), .overQ 3 [2, 0, 0, 0, 0, 0] ⟨(177/3080 : ℚ), (-9/11 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (9/11 : ℚ))] [(0, (35/11 : ℚ))]),
      ((463/2238 : ℚ), .Q 4 [0, 0, 0, 0, 5, 1] [(0, (30 : ℚ))])] }
theorem a59rsw2_016_ok : a59rsw2_016.ok = true := by decide +kernel

/-- `reduction_small/68_68_n6_m6.json` -/
def a59rsw2_017 : WCert :=
  { d := (59/140 : ℚ), alo := (1/15 : ℚ), ahi := (59/840 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 6, m := 6, guard := 0, bound := (4071/20440 : ℚ),
    rows := [
      ((121/146 : ℚ), .incl 0),
      ((49/146 : ℚ), .incl 2),
      ((1 : ℚ), .incl 3),
      ((1 : ℚ), .incl 5),
      ((69/146 : ℚ), .plast),
      ((25/146 : ℚ), .Q 0 [1, 0, 0, 1, 0, 0] [(0, (4 : ℚ))]),
      ((1 : ℚ), .Q 1 [1, 0, 1, 0, 0, 0] [(0, (4 : ℚ))]),
      ((1/146 : ℚ), .Q 2 [0, 1, 0, 0, 1, 3] [(0, (23 : ℚ))]),
      ((48/73 : ℚ), .Q 2 [1, 1, 0, 0, 0, 0] [(0, (4 : ℚ))]),
      ((1/2 : ℚ), .Q 4 [0, 0, 0, 3, 1, 1] [(0, (23 : ℚ))]),
      ((12/73 : ℚ), .Q 4 [0, 0, 1, 1, 2, 1] [(0, (23 : ℚ))]),
      ((12/73 : ℚ), .Q 4 [0, 1, 0, 1, 1, 2] [(0, (23 : ℚ))]),
      ((25/146 : ℚ), .Q 4 [0, 1, 1, 0, 0, 3] [(0, (23 : ℚ))])] }
theorem a59rsw2_017_ok : a59rsw2_017.ok = true := by decide +kernel

/-- `reduction_small/69_69_n5_m4.json` -/
def a59rsw2_018 : WCert :=
  { d := (59/140 : ℚ), alo := (59/840 : ℚ), ahi := (3/40 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 5, m := 4, guard := 0, bound := (513/2716 : ℚ),
    rows := [
      ((1 : ℚ), .incl 0),
      ((327/679 : ℚ), .incl 2),
      ((1/2 : ℚ), .Q 1 [0, 0, 2, 0, 1] [(0, (10 : ℚ))]),
      ((1/2 : ℚ), .Q 1 [0, 2, 0, 0, 0] [(0, (4 : ℚ))]),
      ((275/1358 : ℚ), .Q 2 [0, 0, 0, 3, 1] [(0, (16 : ℚ))]),
      ((125/1358 : ℚ), .Q 2 [0, 0, 2, 1, 0] [(0, (10 : ℚ))]),
      ((51/679 : ℚ), .overQ 2 [0, 0, 0, 4, 0] ⟨(27/32 : ℚ), (-45/4 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (45/4 : ℚ))] [(0, (15/4 : ℚ))]),
      ((101/679 : ℚ), .overQ 2 [0, 0, 2, 0, 2] ⟨(27/32 : ℚ), (-45/4 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (45/4 : ℚ))] [(0, (15/4 : ℚ))]),
      ((1 : ℚ), .Q 3 [2, 0, 0, 0, 0] [(0, (4 : ℚ))])] }
theorem a59rsw2_018_ok : a59rsw2_018.ok = true := by decide +kernel

/-- `reduction_small/70_70_n5_m5.json` -/
def a59rsw2_019 : WCert :=
  { d := (59/140 : ℚ), alo := (59/840 : ℚ), ahi := (3/40 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 5, m := 5, guard := 0, bound := (135/679 : ℚ),
    rows := [
      ((1243/1358 : ℚ), .incl 0),
      ((1/2 : ℚ), .incl 3),
      ((634/679 : ℚ), .incl 4),
      ((115/1358 : ℚ), .Q 0 [0, 1, 1, 0, 0] [(0, (4 : ℚ))]),
      ((205/1358 : ℚ), .Q 1 [0, 1, 0, 1, 1] [(0, (10 : ℚ))]),
      ((1153/1358 : ℚ), .Q 1 [1, 0, 1, 0, 0] [(0, (4 : ℚ))]),
      ((807/1358 : ℚ), .Q 2 [0, 1, 0, 0, 3] [(0, (16 : ℚ))]),
      ((33/194 : ℚ), .Q 2 [0, 1, 0, 2, 0] [(0, (10 : ℚ))]),
      ((160/679 : ℚ), .overQ 2 [0, 0, 0, 4, 0] ⟨(27/32 : ℚ), (-45/4 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (45/4 : ℚ))] [(0, (15/4 : ℚ))]),
      ((1/2 : ℚ), .Q 3 [2, 0, 0, 0, 0] [(0, (4 : ℚ))]),
      ((45/679 : ℚ), .Q 4 [1, 0, 1, 1, 0] [(0, (10 : ℚ))])] }
theorem a59rsw2_019_ok : a59rsw2_019.ok = true := by decide +kernel

/-- `reduction_small/71_71_n5_m2.json` -/
def a59rsw2_020 : WCert :=
  { d := (59/140 : ℚ), alo := (59/840 : ℚ), ahi := (2/25 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 5, m := 2, guard := 0, bound := (378/2291 : ℚ),
    rows := [
      ((143/2291 : ℚ), .P [0, 0, 0, 2, 2] [(0, (15 : ℚ)), (3, (1 : ℚ))]),
      ((283/6873 : ℚ), .Q 0 [0, 0, 0, 1, 3] [(0, (16 : ℚ))]),
      ((1/3 : ℚ), .Q 0 [0, 1, 1, 0, 0] [(0, (4 : ℚ))]),
      ((572/2291 : ℚ), .Q 0 [1, 0, 0, 1, 0] [(0, (4 : ℚ))]),
      ((861/2291 : ℚ), .overQ 0 [1, 0, 0, 0, 2] ⟨(18/41 : ℚ), (-225/41 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (225/41 : ℚ))] [(0, (144/41 : ℚ))]),
      ((2008/6873 : ℚ), .Q 1 [0, 0, 1, 2, 0] [(0, (10 : ℚ))]),
      ((1/3 : ℚ), .Q 1 [0, 2, 0, 0, 0] [(0, (4 : ℚ))]),
      ((858/2291 : ℚ), .Q 1 [1, 0, 1, 0, 0] [(0, (4 : ℚ))])] }
theorem a59rsw2_020_ok : a59rsw2_020.ok = true := by decide +kernel

/-- `reduction_small/72_72_n5_m3.json` -/
def a59rsw2_021 : WCert :=
  { d := (59/140 : ℚ), alo := (59/840 : ℚ), ahi := (2/25 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 5, m := 3, guard := 0, bound := (45/244 : ℚ),
    rows := [
      ((37/1464 : ℚ), .incl 1),
      ((245/366 : ℚ), .incl 2),
      ((123/244 : ℚ), .Q 0 [0, 1, 1, 0, 0] [(0, (4 : ℚ))]),
      ((121/244 : ℚ), .Q 0 [1, 0, 0, 1, 0] [(0, (4 : ℚ))]),
      ((37/732 : ℚ), .Q 1 [0, 2, 0, 0, 0] [(0, (4 : ℚ))]),
      ((123/244 : ℚ), .Q 1 [1, 0, 1, 0, 0] [(0, (4 : ℚ))]),
      ((1/3 : ℚ), .overQ 1 [0, 1, 0, 0, 3] ⟨(18/41 : ℚ), (-225/41 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (225/41 : ℚ))] [(0, (390/41 : ℚ))]),
      ((127/1464 : ℚ), .overQ 1 [0, 1, 0, 2, 0] ⟨(18/41 : ℚ), (-225/41 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (225/41 : ℚ))] [(0, (144/41 : ℚ))]),
      ((121/366 : ℚ), .Q 2 [0, 0, 2, 1, 0] [(0, (10 : ℚ))])] }
theorem a59rsw2_021_ok : a59rsw2_021.ok = true := by decide +kernel

/-- `reduction_small/73_73_n5_m5.json` -/
def a59rsw2_022 : WCert :=
  { d := (59/140 : ℚ), alo := (3/40 : ℚ), ahi := (31/400 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 5, m := 5, guard := 0, bound := (651/3268 : ℚ),
    rows := [
      ((1 : ℚ), .incl 0),
      ((1/3 : ℚ), .incl 1),
      ((236/2451 : ℚ), .incl 2),
      ((1 : ℚ), .incl 4),
      ((2/3 : ℚ), .Q 1 [0, 2, 0, 0, 0] [(0, (4 : ℚ))]),
      ((1153/4902 : ℚ), .Q 2 [0, 0, 0, 4, 0] [(0, (15 : ℚ))]),
      ((337/4902 : ℚ), .Q 2 [0, 0, 2, 0, 2] [(0, (15 : ℚ))]),
      ((490/817 : ℚ), .overQ 2 [1, 0, 1, 0, 1] ⟨(93/280 : ℚ), (-30/7 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (30/7 : ℚ))] [(0, (33/7 : ℚ))]),
      ((590/2451 : ℚ), .Q 3 [0, 0, 1, 0, 5] [(0, (26 : ℚ))]),
      ((145/2451 : ℚ), .Q 3 [0, 0, 2, 1, 1] [(0, (15 : ℚ))]),
      ((572/817 : ℚ), .Q 3 [2, 0, 0, 0, 0] [(0, (4 : ℚ))])] }
theorem a59rsw2_022_ok : a59rsw2_022.ok = true := by decide +kernel

/-- `reduction_small/74_74_n5_m4.json` -/
def a59rsw2_023 : WCert :=
  { d := (59/140 : ℚ), alo := (3/40 : ℚ), ahi := (2/25 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 5, m := 4, guard := 0, bound := (201/1030 : ℚ),
    rows := [
      ((231/412 : ℚ), .incl 2),
      ((1 : ℚ), .incl 3),
      ((28/103 : ℚ), .Q 0 [0, 0, 0, 2, 2] [(0, (15 : ℚ))]),
      ((53/206 : ℚ), .Q 0 [0, 1, 1, 0, 0] [(0, (4 : ℚ))]),
      ((25/103 : ℚ), .Q 0 [1, 0, 0, 1, 0] [(0, (4 : ℚ))]),
      ((47/206 : ℚ), .overQ 0 [1, 0, 0, 0, 2] ⟨(6/35 : ℚ), (-15/7 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (15/7 : ℚ))] [(0, (48/7 : ℚ))]),
      ((37/412 : ℚ), .Q 1 [1, 0, 1, 0, 0] [(0, (4 : ℚ))]),
      ((125/206 : ℚ), .overQ 1 [0, 0, 2, 1, 0] ⟨(6/35 : ℚ), (-15/7 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (15/7 : ℚ))] [(0, (48/7 : ℚ))]),
      ((125/412 : ℚ), .overQ 1 [0, 1, 0, 2, 0] ⟨(6/35 : ℚ), (-15/7 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (15/7 : ℚ))] [(0, (48/7 : ℚ))]),
      ((181/412 : ℚ), .Q 2 [1, 1, 0, 0, 0] [(0, (4 : ℚ))])] }
theorem a59rsw2_023_ok : a59rsw2_023.ok = true := by decide +kernel

/-- `reduction_small/75_75_n5_m5.json` -/
def a59rsw2_024 : WCert :=
  { d := (59/140 : ℚ), alo := (31/400 : ℚ), ahi := (2/25 : ℚ), tlo := (33/1000 : ℚ), thi := (1/3 : ℚ), n := 5, m := 5, guard := 0, bound := (1/5 : ℚ),
    rows := [
      ((1/2 : ℚ), .incl 0),
      ((1 : ℚ), .incl 3),
      ((1 : ℚ), .incl 4),
      ((35/124 : ℚ), .Q 0 [0, 0, 2, 0, 1] [(0, (9 : ℚ))]),
      ((27/124 : ℚ), .Q 0 [1, 0, 0, 0, 2] [(0, (9 : ℚ))]),
      ((27/62 : ℚ), .Q 1 [0, 1, 1, 0, 1] [(0, (9 : ℚ))]),
      ((35/124 : ℚ), .Q 1 [0, 2, 0, 0, 0] [(0, (4 : ℚ))]),
      ((35/124 : ℚ), .overQ 1 [1, 0, 0, 0, 3] ⟨(124/175 : ℚ), (-62/7 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (62/7 : ℚ))] [(0, (36/7 : ℚ))]),
      ((1 : ℚ), .Q 2 [1, 0, 0, 2, 0] [(0, (9 : ℚ))])] }
theorem a59rsw2_024_ok : a59rsw2_024.ok = true := by decide +kernel

def a59rsw2_all : List WCert := [a59rsw2_000, a59rsw2_001, a59rsw2_002, a59rsw2_003, a59rsw2_004, a59rsw2_005, a59rsw2_006, a59rsw2_007, a59rsw2_008, a59rsw2_009, a59rsw2_010, a59rsw2_011, a59rsw2_012, a59rsw2_013, a59rsw2_014, a59rsw2_015, a59rsw2_016, a59rsw2_017, a59rsw2_018, a59rsw2_019, a59rsw2_020, a59rsw2_021, a59rsw2_022, a59rsw2_023, a59rsw2_024]
theorem a59rsw2_all_ok : ∀ c ∈ a59rsw2_all, c.ok = true := by
  intro c hc
  simp only [a59rsw2_all, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a59rsw2_000_ok
  · exact a59rsw2_001_ok
  · exact a59rsw2_002_ok
  · exact a59rsw2_003_ok
  · exact a59rsw2_004_ok
  · exact a59rsw2_005_ok
  · exact a59rsw2_006_ok
  · exact a59rsw2_007_ok
  · exact a59rsw2_008_ok
  · exact a59rsw2_009_ok
  · exact a59rsw2_010_ok
  · exact a59rsw2_011_ok
  · exact a59rsw2_012_ok
  · exact a59rsw2_013_ok
  · exact a59rsw2_014_ok
  · exact a59rsw2_015_ok
  · exact a59rsw2_016_ok
  · exact a59rsw2_017_ok
  · exact a59rsw2_018_ok
  · exact a59rsw2_019_ok
  · exact a59rsw2_020_ok
  · exact a59rsw2_021_ok
  · exact a59rsw2_022_ok
  · exact a59rsw2_023_ok
  · exact a59rsw2_024_ok

end Leanify.ScalarR4.Data
end

section
-- from `Leanify.ScalarR4.Data.A59RSCover`
set_option maxRecDepth 100000
set_option linter.style.longLine false

namespace Leanify.ScalarR4.Data
open Leanify.ScalarR4

def a59rs_words : List WCert := a59rsw0_all ++ a59rsw1_all ++ a59rsw2_all
theorem a59rs_words_ok : ∀ c ∈ a59rs_words, c.ok = true := (all_ok_append (all_ok_append a59rsw0_all_ok a59rsw1_all_ok) a59rsw2_all_ok)
theorem a59rs_words_db : certsDB (59/140 : ℚ) (1/5 : ℚ) a59rs_words = true := by decide +kernel
def a59rs_t0 : List PCert := ([] : List PCert)
theorem a59rs_t0_ok : ∀ c ∈ a59rs_t0, c.ok = true := (fun _ h => by simp [a59rs_t0] at h)
theorem a59rs_t0_db : a59rs_t0.all (tcertDB (59/140 : ℚ) (1/5 : ℚ) false) = true := by decide +kernel
def a59rs_t1 : List PCert := ([] : List PCert)
theorem a59rs_t1_ok : ∀ c ∈ a59rs_t1, c.ok = true := (fun _ h => by simp [a59rs_t1] at h)
theorem a59rs_t1_db : a59rs_t1.all (tcertDB (59/140 : ℚ) (1/5 : ℚ) true) = true := by decide +kernel
def a59rs_ext : List (List Aff) := []
def a59rs_region : List Aff := [⟨(-33/1000 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(2/25 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(-33/1000 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(61/200 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (-1 : ℚ), (1 : ℚ), (0 : ℚ)⟩]
/-- mixed cover: {'leaves': 75, 'splits': 74} -/
def a59rs_cover : CTree :=
 (.split ⟨(-59/1120 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/980 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/840 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (4 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (3 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-2 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 61 [[(4, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ)), (3, (3 : ℚ))], [(0, (1 : ℚ)), (4, (2 : ℚ))], [(1, (1 : ℚ)), (3, (4 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 60 [[(4, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (3, (2 : ℚ))], [(9, (1 : ℚ))], [(0, (1 : ℚ)), (3, (3 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ)), (9, (1 : ℚ))]]))
 (.leaf 62 [[(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ)), (2, (4 : ℚ))], [(0, (1 : ℚ)), (3, (3 : ℚ))], [(1, (1 : ℚ)), (2, (5 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.split ⟨(-13/200 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (5 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 66 [[(1, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (3, (5 : ℚ))], [(1, (4 : ℚ)), (2, (1 : ℚ))], [(10, (1 : ℚ))], [(1, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))]])
 (.split ⟨(-1/15 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 67 [[(0, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (11, (1 : ℚ))], [(0, (5 : ℚ)), (1, (1 : ℚ))], [(11, (1 : ℚ))], [(0, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (7 : ℚ)), (11, (1 : ℚ))], [(1, (1 : ℚ))]])
 (.leaf 65 [[(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ)), (11, (1 : ℚ))], [(1, (1 : ℚ)), (2, (5 : ℚ))], [(11, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (7 : ℚ)), (11, (1 : ℚ))], [(1, (1 : ℚ))]])))
 (.split ⟨(-1/16 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (5 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 63 [[(1, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (2, (5 : ℚ))], [(1, (4 : ℚ)), (3, (1 : ℚ))], [(0, (1 : ℚ)), (2, (6 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ))]])
 (.leaf 64 [[(1, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ)), (11, (1 : ℚ))], [(0, (1 : ℚ)), (1, (5 : ℚ))], [(11, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (7 : ℚ)), (11, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.split ⟨(-59/140 : ℚ), (5 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 58 [[(5, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ)), (1, (5 : ℚ))], [(3, (1 : ℚ)), (5, (4 : ℚ))], [(0, (1 : ℚ)), (1, (6 : ℚ))], [(5, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ))]])
 (.leaf 59 [[(5, (1 : ℚ))], [(1, (1 : ℚ))], [(5, (1 : ℚ)), (11, (1 : ℚ))], [(0, (1 : ℚ)), (5, (5 : ℚ))], [(11, (1 : ℚ))], [(5, (1 : ℚ))], [(1, (1 : ℚ))], [(5, (7 : ℚ)), (11, (1 : ℚ))], [(0, (1 : ℚ))]])))))
 (.split ⟨(-3/40 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (3 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-2 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 71 [[(2, (1 : ℚ))], [(7, (1 : ℚ))], [(1, (1 : ℚ)), (7, (3 : ℚ))], [(0, (1 : ℚ)), (2, (2 : ℚ))], [(1, (1 : ℚ)), (7, (4 : ℚ))], [(2, (1 : ℚ))], [(7, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 70 [[(2, (1 : ℚ))], [(7, (1 : ℚ))], [(0, (1 : ℚ)), (7, (2 : ℚ))], [(9, (1 : ℚ))], [(0, (1 : ℚ)), (7, (3 : ℚ))], [(2, (1 : ℚ))], [(7, (1 : ℚ))], [(0, (1 : ℚ))], [(7, (1 : ℚ)), (9, (1 : ℚ))]]))
 (.split ⟨(-59/140 : ℚ), (4 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 73 [[(2, (1 : ℚ))], [(7, (1 : ℚ))], [(0, (1 : ℚ)), (7, (4 : ℚ))], [(1, (1 : ℚ)), (2, (3 : ℚ))], [(0, (1 : ℚ)), (7, (5 : ℚ))], [(2, (1 : ℚ))], [(7, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))]])
 (.split ⟨(31/400 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 72 [[(3, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ)), (11, (1 : ℚ))], [(1, (1 : ℚ)), (3, (4 : ℚ))], [(11, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (6 : ℚ)), (11, (1 : ℚ))], [(1, (1 : ℚ))]])
 (.leaf 74 [[(0, (1 : ℚ))], [(8, (1 : ℚ))], [(0, (1 : ℚ)), (11, (1 : ℚ))], [(0, (4 : ℚ)), (1, (1 : ℚ))], [(11, (1 : ℚ))], [(0, (1 : ℚ))], [(8, (1 : ℚ))], [(0, (6 : ℚ)), (11, (1 : ℚ))], [(1, (1 : ℚ))]]))))
 (.split ⟨(-59/140 : ℚ), (4 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (3 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-2 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 71 [[(4, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ)), (3, (3 : ℚ))], [(0, (1 : ℚ)), (4, (2 : ℚ))], [(1, (1 : ℚ)), (3, (4 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 70 [[(4, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (3, (2 : ℚ))], [(10, (1 : ℚ))], [(0, (1 : ℚ)), (3, (3 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ)), (10, (1 : ℚ))]]))
 (.leaf 68 [[(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ)), (2, (4 : ℚ))], [(0, (1 : ℚ)), (3, (3 : ℚ))], [(1, (1 : ℚ)), (2, (5 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.leaf 69 [[(2, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ)), (9, (1 : ℚ))], [(0, (1 : ℚ)), (2, (4 : ℚ))], [(9, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (6 : ℚ)), (9, (1 : ℚ))], [(0, (1 : ℚ))]]))))
 (.split ⟨(-59/140 : ℚ), (5 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (4 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-3 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 53 [[(4, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ)), (3, (4 : ℚ))], [(0, (1 : ℚ)), (4, (3 : ℚ))], [(1, (1 : ℚ)), (3, (5 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.split ⟨(59/140 : ℚ), (-2 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 52 [[(5, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ)), (4, (3 : ℚ))], [(9, (1 : ℚ))], [(1, (1 : ℚ)), (4, (4 : ℚ))], [(5, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 51 [[(0, (1/2 : ℚ)), (9, (1/2 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (4, (2 : ℚ))], [(9, (1 : ℚ))], [(0, (1 : ℚ)), (4, (3 : ℚ))], [(0, (1/2 : ℚ)), (9, (1/2 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ))], [(4, (1 : ℚ)), (9, (1 : ℚ))]])))
 (.leaf 54 [[(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ)), (2, (5 : ℚ))], [(0, (1 : ℚ)), (3, (4 : ℚ))], [(1, (1 : ℚ)), (2, (6 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.split ⟨(-11/200 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (6 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 56 [[(1, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (3, (6 : ℚ))], [(1, (5 : ℚ)), (2, (1 : ℚ))], [(9, (1 : ℚ))], [(1, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))]])
 (.split ⟨(23/400 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 55 [[(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ)), (10, (1 : ℚ))], [(1, (1 : ℚ)), (2, (6 : ℚ))], [(10, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (8 : ℚ)), (10, (1 : ℚ))], [(1, (1 : ℚ))]])
 (.leaf 57 [[(0, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (10, (1 : ℚ))], [(0, (6 : ℚ)), (1, (1 : ℚ))], [(10, (1 : ℚ))], [(0, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (8 : ℚ)), (10, (1 : ℚ))], [(1, (1 : ℚ))]])))
 (.split ⟨(-59/140 : ℚ), (6 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 49 [[(4, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ)), (1, (6 : ℚ))], [(2, (1 : ℚ)), (4, (5 : ℚ))], [(0, (1 : ℚ)), (1, (7 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))]])
 (.leaf 50 [[(4, (1 : ℚ))], [(1, (1 : ℚ))], [(4, (1 : ℚ)), (9, (1 : ℚ))], [(0, (1 : ℚ)), (4, (6 : ℚ))], [(9, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ))], [(4, (8 : ℚ)), (9, (1 : ℚ))], [(0, (1 : ℚ))]])))))
 (.split ⟨(-59/1400 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/1260 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (5 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (4 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-3 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 44 [[(3, (1 : ℚ))], [(5, (1 : ℚ))], [(1, (1 : ℚ)), (5, (4 : ℚ))], [(0, (1 : ℚ)), (3, (3 : ℚ))], [(1, (1 : ℚ)), (5, (5 : ℚ))], [(3, (1 : ℚ))], [(5, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 43 [[(3, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ)), (5, (3 : ℚ))], [(9, (1 : ℚ))], [(0, (1 : ℚ)), (5, (4 : ℚ))], [(3, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ))], [(5, (2 : ℚ)), (9, (1 : ℚ))]]))
 (.leaf 45 [[(2, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ)), (4, (5 : ℚ))], [(0, (1 : ℚ)), (2, (4 : ℚ))], [(1, (1 : ℚ)), (4, (6 : ℚ))], [(2, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.split ⟨(1/20 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (7 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-6 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 40 [[(4, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ)), (2, (7 : ℚ))], [(0, (1 : ℚ)), (4, (6 : ℚ))], [(1, (1 : ℚ)), (2, (8 : ℚ))], [(4, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 46 [[(4, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (2, (6 : ℚ))], [(3, (1 : ℚ)), (4, (5 : ℚ))], [(0, (1 : ℚ)), (2, (7 : ℚ))], [(4, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ))]]))
 (.leaf 41 [[(3, (1 : ℚ))], [(1, (1 : ℚ))], [(3, (1 : ℚ)), (10, (1 : ℚ))], [(0, (1 : ℚ)), (3, (7 : ℚ))], [(10, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ))], [(3, (9 : ℚ)), (10, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.split ⟨(-59/140 : ℚ), (7 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (6 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 46 [[(2, (1 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ)), (6, (6 : ℚ))], [(2, (5 : ℚ)), (3, (1 : ℚ))], [(0, (1 : ℚ)), (6, (7 : ℚ))], [(2, (1 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ))]])
 (.leaf 47 [[(2, (1 : ℚ))], [(6, (1 : ℚ))], [(1, (1 : ℚ)), (6, (7 : ℚ))], [(0, (1 : ℚ)), (2, (6 : ℚ))], [(11, (1 : ℚ))], [(2, (1 : ℚ))], [(6, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.leaf 48 [[(1, (1 : ℚ))], [(5, (1 : ℚ))], [(1, (1 : ℚ)), (10, (1 : ℚ))], [(0, (1 : ℚ)), (1, (7 : ℚ))], [(10, (1 : ℚ))], [(1, (1 : ℚ))], [(5, (1 : ℚ))], [(1, (9 : ℚ)), (10, (1 : ℚ))], [(0, (1 : ℚ))]]))))
 (.split ⟨(-59/140 : ℚ), (6 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (5 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (4 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-3 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 33 [[(5, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ)), (4, (4 : ℚ))], [(0, (1 : ℚ)), (5, (3 : ℚ))], [(1, (1 : ℚ)), (4, (5 : ℚ))], [(5, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 32 [[(5, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (4, (3 : ℚ))], [(10, (1 : ℚ))], [(0, (1 : ℚ)), (4, (4 : ℚ))], [(5, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ))], [(4, (2 : ℚ)), (10, (1 : ℚ))]]))
 (.leaf 34 [[(4, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ)), (3, (5 : ℚ))], [(0, (1 : ℚ)), (4, (4 : ℚ))], [(1, (1 : ℚ)), (3, (6 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.leaf 35 [[(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ)), (2, (6 : ℚ))], [(0, (1 : ℚ)), (3, (5 : ℚ))], [(1, (1 : ℚ)), (2, (7 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.split ⟨(9/200 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (8 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-7 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 30 [[(5, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ)), (2, (8 : ℚ))], [(0, (1 : ℚ)), (5, (7 : ℚ))], [(1, (1 : ℚ)), (2, (9 : ℚ))], [(5, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 36 [[(5, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (2, (7 : ℚ))], [(3, (1 : ℚ)), (5, (6 : ℚ))], [(0, (1 : ℚ)), (2, (8 : ℚ))], [(5, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ))]]))
 (.split ⟨(61/1400 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 29 [[(5, (1 : ℚ))], [(0, (1 : ℚ))], [(5, (1 : ℚ)), (11, (1 : ℚ))], [(1, (1 : ℚ)), (5, (8 : ℚ))], [(11, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ))], [(5, (10 : ℚ)), (11, (1 : ℚ))], [(1, (1 : ℚ))]])
 (.leaf 37 [[(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (11, (1 : ℚ))], [(0, (8 : ℚ)), (1, (1 : ℚ))], [(11, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (10 : ℚ)), (11, (1 : ℚ))], [(1, (1 : ℚ))]])))
 (.split ⟨(-59/140 : ℚ), (8 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (7 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 36 [[(2, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (4, (7 : ℚ))], [(2, (6 : ℚ)), (3, (1 : ℚ))], [(0, (1 : ℚ)), (4, (8 : ℚ))], [(2, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ))]])
 (.leaf 38 [[(2, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ)), (4, (8 : ℚ))], [(0, (1 : ℚ)), (2, (7 : ℚ))], [(11, (1 : ℚ))], [(2, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.leaf 39 [[(1, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ)), (10, (1 : ℚ))], [(0, (1 : ℚ)), (1, (8 : ℚ))], [(10, (1 : ℚ))], [(1, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (10 : ℚ)), (10, (1 : ℚ))], [(0, (1 : ℚ))]])))))
 (.split ⟨(-59/1680 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/1540 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (7 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (5 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (4 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-3 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 22 [[(4, (1 : ℚ))], [(6, (1 : ℚ))], [(1, (1 : ℚ)), (6, (4 : ℚ))], [(11, (1 : ℚ))], [(1, (1 : ℚ)), (6, (5 : ℚ))], [(4, (1 : ℚ))], [(6, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 21 [[(0, (1/3 : ℚ)), (11, (1/3 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ)), (6, (3 : ℚ))], [(11, (1 : ℚ))], [(0, (1 : ℚ)), (6, (4 : ℚ))], [(0, (1/3 : ℚ)), (11, (1/3 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ))], [(6, (2 : ℚ)), (11, (1 : ℚ))]]))
 (.leaf 23 [[(3, (1 : ℚ))], [(5, (1 : ℚ))], [(1, (1 : ℚ)), (5, (5 : ℚ))], [(0, (1 : ℚ)), (3, (4 : ℚ))], [(1, (1 : ℚ)), (5, (6 : ℚ))], [(3, (1 : ℚ))], [(5, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.split ⟨(-59/140 : ℚ), (6 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 24 [[(3, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ)), (5, (6 : ℚ))], [(1, (1 : ℚ)), (3, (5 : ℚ))], [(0, (1 : ℚ)), (5, (7 : ℚ))], [(3, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))]])
 (.leaf 25 [[(3, (1 : ℚ))], [(5, (1 : ℚ))], [(2, (1 : ℚ)), (5, (7 : ℚ))], [(0, (1 : ℚ)), (3, (6 : ℚ))], [(2, (1 : ℚ)), (5, (8 : ℚ))], [(3, (1 : ℚ))], [(5, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))]])))
 (.split ⟨(-59/140 : ℚ), (9 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (8 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 26 [[(3, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ)), (5, (8 : ℚ))], [(2, (1 : ℚ)), (3, (7 : ℚ))], [(0, (1 : ℚ)), (5, (9 : ℚ))], [(3, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))]])
 (.leaf 27 [[(3, (1 : ℚ))], [(5, (1 : ℚ))], [(1, (1 : ℚ)), (5, (9 : ℚ))], [(0, (1 : ℚ)), (3, (8 : ℚ))], [(11, (1 : ℚ))], [(3, (1 : ℚ))], [(5, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.split ⟨(1/25 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 20 [[(3, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ)), (11, (1 : ℚ))], [(1, (1 : ℚ)), (3, (9 : ℚ))], [(11, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (11 : ℚ)), (11, (1 : ℚ))], [(1, (1 : ℚ))]])
 (.leaf 28 [[(0, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ)), (11, (1 : ℚ))], [(0, (9 : ℚ)), (1, (1 : ℚ))], [(11, (1 : ℚ))], [(0, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (11 : ℚ)), (11, (1 : ℚ))], [(1, (1 : ℚ))]]))))
 (.split ⟨(-59/140 : ℚ), (7 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (6 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (5 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-4 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 13 [[(5, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ)), (4, (5 : ℚ))], [(0, (1 : ℚ)), (5, (4 : ℚ))], [(1, (1 : ℚ)), (4, (6 : ℚ))], [(5, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 12 [[(5, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (4, (4 : ℚ))], [(11, (1 : ℚ))], [(0, (1 : ℚ)), (4, (5 : ℚ))], [(5, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ))], [(4, (3 : ℚ)), (11, (1 : ℚ))]]))
 (.leaf 14 [[(4, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ)), (3, (6 : ℚ))], [(0, (1 : ℚ)), (4, (5 : ℚ))], [(1, (1 : ℚ)), (3, (7 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.leaf 15 [[(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ)), (2, (7 : ℚ))], [(0, (1 : ℚ)), (3, (6 : ℚ))], [(1, (1 : ℚ)), (2, (8 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.split ⟨(-59/140 : ℚ), (9 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (8 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 16 [[(4, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (3, (8 : ℚ))], [(2, (1 : ℚ)), (4, (7 : ℚ))], [(0, (1 : ℚ)), (3, (9 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))]])
 (.leaf 17 [[(4, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ)), (3, (9 : ℚ))], [(0, (1 : ℚ)), (4, (8 : ℚ))], [(1, (1 : ℚ)), (3, (10 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.split ⟨(-59/140 : ℚ), (10 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 18 [[(4, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (3, (10 : ℚ))], [(1, (1 : ℚ)), (4, (9 : ℚ))], [(11, (1 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))]])
 (.split ⟨(1357/36960 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 10 [[(5, (1 : ℚ))], [(0, (1 : ℚ))], [(5, (1 : ℚ)), (12, (1 : ℚ))], [(1, (1 : ℚ)), (5, (10 : ℚ))], [(12, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ))], [(5, (12 : ℚ)), (12, (1 : ℚ))], [(1, (1 : ℚ))]])
 (.leaf 19 [[(0, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (12, (1 : ℚ))], [(0, (10 : ℚ)), (1, (1 : ℚ))], [(12, (1 : ℚ))], [(0, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (12 : ℚ)), (12, (1 : ℚ))], [(1, (1 : ℚ))]]))))))
 (.split ⟨(-59/140 : ℚ), (8 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (6 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (5 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-4 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 2 [[(7, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ)), (4, (5 : ℚ))], [(0, (1 : ℚ)), (7, (4 : ℚ))], [(1, (1 : ℚ)), (4, (6 : ℚ))], [(7, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 1 [[(7, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (4, (4 : ℚ))], [(10, (1 : ℚ))], [(0, (1 : ℚ)), (4, (5 : ℚ))], [(7, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ))], [(4, (3 : ℚ)), (10, (1 : ℚ))]]))
 (.leaf 3 [[(6, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ)), (3, (6 : ℚ))], [(0, (1 : ℚ)), (6, (5 : ℚ))], [(1, (1 : ℚ)), (3, (7 : ℚ))], [(6, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.split ⟨(-59/140 : ℚ), (7 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 4 [[(6, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (3, (7 : ℚ))], [(1, (1 : ℚ)), (6, (6 : ℚ))], [(0, (1 : ℚ)), (3, (8 : ℚ))], [(6, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))]])
 (.leaf 5 [[(6, (1 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ)), (3, (8 : ℚ))], [(0, (1 : ℚ)), (6, (7 : ℚ))], [(2, (1 : ℚ)), (3, (9 : ℚ))], [(6, (1 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))]])))
 (.split ⟨(-59/140 : ℚ), (10 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (9 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 6 [[(6, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (3, (9 : ℚ))], [(2, (1 : ℚ)), (6, (8 : ℚ))], [(0, (1 : ℚ)), (3, (10 : ℚ))], [(6, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))]])
 (.leaf 7 [[(6, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ)), (3, (10 : ℚ))], [(0, (1 : ℚ)), (6, (9 : ℚ))], [(1, (1 : ℚ)), (3, (11 : ℚ))], [(6, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]]))
 (.split ⟨(-59/140 : ℚ), (11 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 8 [[(6, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (3, (11 : ℚ))], [(1, (1 : ℚ)), (6, (10 : ℚ))], [(10, (1 : ℚ))], [(6, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))]])
 (.leaf 9 [[(6, (1 : ℚ))], [(3, (1 : ℚ))], [(8, (1 : ℚ))], [(0, (1 : ℚ)), (6, (11 : ℚ))], [(10, (1 : ℚ))], [(6, (1 : ℚ))], [(3, (1 : ℚ))], [(6, (12 : ℚ)), (8, (1 : ℚ))], [(0, (1 : ℚ))]])))))))
theorem a59rs_cover_ok : a59rs_cover.ok (mixDoms a59rs_words a59rs_t0 a59rs_t1 a59rs_ext) a59rs_region = true := by decide +kernel

end Leanify.ScalarR4.Data
end

section
-- from `Leanify.ScalarR4.Data.A59REW0`
set_option maxRecDepth 100000
set_option linter.style.longLine false

namespace Leanify.ScalarR4.Data
open Leanify.ScalarR4

/-- `reduction_early/01_01_n2_m1.json` -/
def a59rew0_000 : WCert :=
  { d := (59/140 : ℚ), alo := (2/25 : ℚ), ahi := (61/400 : ℚ), tlo := (2/25 : ℚ), thi := (61/200 : ℚ), n := 2, m := 1, guard := 1, bound := (61/400 : ℚ),
    rows := [
      ((1 : ℚ), .dom 1),
      ((1 : ℚ), .Q 0 [1, 1] [(5, (2 : ℚ))])] }
theorem a59rew0_000_ok : a59rew0_000.ok = true := by decide +kernel

/-- `reduction_early/02_02_n3_m1.json` -/
def a59rew0_001 : WCert :=
  { d := (59/140 : ℚ), alo := (2/25 : ℚ), ahi := (61/400 : ℚ), tlo := (2/25 : ℚ), thi := (61/200 : ℚ), n := 3, m := 1, guard := 1, bound := (34987/202300 : ℚ),
    rows := [
      ((109/1445 : ℚ), .plast),
      ((334/1445 : ℚ), .P [1, 0, 2] [(3, (6 : ℚ)), (7, (5 : ℚ))]),
      ((334/1445 : ℚ), .Q 0 [0, 1, 2] [(3, (6 : ℚ)), (7, (6 : ℚ))]),
      ((1111/1445 : ℚ), .overQ 0 [1, 1, 0] ⟨(649/3535 : ℚ), (-132/101 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(6, (132/101 : ℚ))] [(3, (70/101 : ℚ)), (7, (70/101 : ℚ))])] }
theorem a59rew0_001_ok : a59rew0_001.ok = true := by decide +kernel

/-- `reduction_early/03_03_n4_m2.json` -/
def a59rew0_002 : WCert :=
  { d := (59/140 : ℚ), alo := (2/25 : ℚ), ahi := (61/400 : ℚ), tlo := (2/25 : ℚ), thi := (61/200 : ℚ), n := 4, m := 2, guard := 1, bound := (80063/437080 : ℚ),
    rows := [
      ((408/1561 : ℚ), .incl 0),
      ((621/3122 : ℚ), .plast),
      ((2501/12488 : ℚ), .overQ 0 [0, 0, 0, 4] ⟨(2/35 : ℚ), (-32/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(6, (32/59 : ℚ))] [(5, (735/59 : ℚ))]),
      ((1153/12488 : ℚ), .overQ 0 [0, 2, 0, 0] ⟨(2/35 : ℚ), (-32/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(6, (32/59 : ℚ))] [(5, (145/59 : ℚ))]),
      ((2785/6244 : ℚ), .overQ 0 [1, 0, 1, 0] ⟨(2/35 : ℚ), (-32/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(6, (32/59 : ℚ))] [(5, (145/59 : ℚ))]),
      ((1153/6244 : ℚ), .overQ 1 [0, 0, 3, 0] ⟨(2/35 : ℚ), (-32/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(6, (32/59 : ℚ))] [(5, (440/59 : ℚ))]),
      ((5091/6244 : ℚ), .overQ 1 [1, 1, 0, 0] ⟨(2/35 : ℚ), (-32/59 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(6, (32/59 : ℚ))] [(5, (145/59 : ℚ))])] }
theorem a59rew0_002_ok : a59rew0_002.ok = true := by decide +kernel

/-- `reduction_early/04_04_n5_m2.json` -/
def a59rew0_003 : WCert :=
  { d := (59/140 : ℚ), alo := (2/25 : ℚ), ahi := (61/400 : ℚ), tlo := (2/25 : ℚ), thi := (61/200 : ℚ), n := 5, m := 2, guard := 1, bound := (354/2135 : ℚ),
    rows := [
      ((2/61 : ℚ), .incl 1),
      ((24/61 : ℚ), .plast),
      ((73/244 : ℚ), .Q 0 [0, 0, 2, 0, 1] [(0, (9 : ℚ))]),
      ((25/244 : ℚ), .Q 0 [0, 1, 0, 0, 3] [(0, (14 : ℚ))]),
      ((73/122 : ℚ), .Q 0 [1, 0, 0, 1, 0] [(0, (4 : ℚ))]),
      ((49/488 : ℚ), .Q 1 [0, 0, 0, 4, 0] [(0, (14 : ℚ))]),
      ((227/488 : ℚ), .Q 1 [0, 2, 0, 0, 0] [(0, (4 : ℚ))]),
      ((49/122 : ℚ), .Q 1 [1, 0, 1, 0, 0] [(0, (4 : ℚ))])] }
theorem a59rew0_003_ok : a59rew0_003.ok = true := by decide +kernel

/-- `reduction_early/05_05_n5_m3.json` -/
def a59rew0_004 : WCert :=
  { d := (59/140 : ℚ), alo := (2/25 : ℚ), ahi := (61/400 : ℚ), tlo := (2/25 : ℚ), thi := (61/200 : ℚ), n := 5, m := 3, guard := 1, bound := (1593/8540 : ℚ),
    rows := [
      ((48/61 : ℚ), .incl 1),
      ((27/61 : ℚ), .plast),
      ((22/61 : ℚ), .Q 0 [0, 1, 1, 0, 0] [(0, (4 : ℚ))]),
      ((39/61 : ℚ), .Q 0 [1, 0, 0, 1, 0] [(0, (4 : ℚ))]),
      ((13/61 : ℚ), .Q 1 [0, 2, 0, 0, 0] [(0, (4 : ℚ))]),
      ((17/61 : ℚ), .Q 2 [0, 1, 1, 0, 2] [(0, (14 : ℚ))]),
      ((22/61 : ℚ), .Q 2 [0, 1, 1, 1, 0] [(0, (9 : ℚ))]),
      ((22/61 : ℚ), .Q 2 [1, 1, 0, 0, 0] [(0, (4 : ℚ))])] }
theorem a59rew0_004_ok : a59rew0_004.ok = true := by decide +kernel

/-- `reduction_early/06_06_n5_m4.json` -/
def a59rew0_005 : WCert :=
  { d := (59/140 : ℚ), alo := (2/25 : ℚ), ahi := (61/400 : ℚ), tlo := (2/25 : ℚ), thi := (61/200 : ℚ), n := 5, m := 4, guard := 1, bound := (1711/8680 : ℚ),
    rows := [
      ((1 : ℚ), .incl 2),
      ((6/31 : ℚ), .incl 3),
      ((29/62 : ℚ), .qlast),
      ((29/62 : ℚ), .dom 9),
      ((85/372 : ℚ), .Q 0 [0, 0, 0, 3, 1] [(0, (14 : ℚ))]),
      ((67/93 : ℚ), .Q 0 [0, 1, 1, 0, 0] [(0, (4 : ℚ))]),
      ((19/372 : ℚ), .Q 0 [1, 0, 0, 0, 2] [(0, (9 : ℚ))]),
      ((26/93 : ℚ), .Q 1 [0, 1, 0, 1, 2] [(0, (14 : ℚ))]),
      ((67/93 : ℚ), .Q 1 [1, 0, 1, 0, 0] [(0, (4 : ℚ))]),
      ((41/372 : ℚ), .Q 3 [0, 0, 3, 0, 1] [(0, (14 : ℚ))]),
      ((85/372 : ℚ), .Q 3 [1, 0, 1, 1, 0] [(0, (9 : ℚ))])] }
theorem a59rew0_005_ok : a59rew0_005.ok = true := by decide +kernel

/-- `reduction_early/07_07_n3_m2.json` -/
def a59rew0_006 : WCert :=
  { d := (59/140 : ℚ), alo := (3/25 : ℚ), ahi := (59/420 : ℚ), tlo := (2/25 : ℚ), thi := (61/200 : ℚ), n := 3, m := 2, guard := 1, bound := (2773/13972 : ℚ),
    rows := [
      ((650/1497 : ℚ), .incl 1),
      ((229/1497 : ℚ), .qlast),
      ((229/1497 : ℚ), .dom 9),
      ((586/1497 : ℚ), .Q 0 [0, 1, 2] [(0, (6 : ℚ))]),
      ((911/1497 : ℚ), .overQ 0 [1, 1, 0] ⟨(1003/6020 : ℚ), (-51/43 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (51/43 : ℚ))] [(0, (35/43 : ℚ))]),
      ((325/1497 : ℚ), .Q 1 [0, 2, 1] [(0, (6 : ℚ))]),
      ((293/1497 : ℚ), .overQ 1 [2, 0, 0] ⟨(1003/6020 : ℚ), (-51/43 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (51/43 : ℚ))] [(0, (35/43 : ℚ))])] }
theorem a59rew0_006_ok : a59rew0_006.ok = true := by decide +kernel

/-- `reduction_early/08_08_n3_m2.json` -/
def a59rew0_007 : WCert :=
  { d := (59/140 : ℚ), alo := (59/560 : ℚ), ahi := (3/25 : ℚ), tlo := (2/25 : ℚ), thi := (61/200 : ℚ), n := 3, m := 2, guard := 1, bound := (33/175 : ℚ),
    rows := [
      ((3/7 : ℚ), .incl 0),
      ((151/287 : ℚ), .dom 1),
      ((1/7 : ℚ), .Q 0 [0, 2, 0] [(0, (3 : ℚ))]),
      ((3/7 : ℚ), .Q 0 [1, 0, 1] [(0, (3 : ℚ))]),
      ((2/7 : ℚ), .overQ 1 [1, 0, 2] ⟨(18/41 : ℚ), (-150/41 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (150/41 : ℚ))] [(0, (96/41 : ℚ))]),
      ((5/7 : ℚ), .Q 1 [1, 1, 0] [(0, (3 : ℚ))])] }
theorem a59rew0_007_ok : a59rew0_007.ok = true := by decide +kernel

/-- `reduction_early/09_09_n4_m3.json` -/
def a59rew0_008 : WCert :=
  { d := (59/140 : ℚ), alo := (59/700 : ℚ), ahi := (9/100 : ℚ), tlo := (2/25 : ℚ), thi := (61/200 : ℚ), n := 4, m := 3, guard := 1, bound := (117/625 : ℚ),
    rows := [
      ((23/25 : ℚ), .incl 2),
      ((29/100 : ℚ), .Q 0 [0, 0, 1, 2] [(0, (9 : ℚ))]),
      ((23/50 : ℚ), .overQ 0 [0, 2, 0, 0] ⟨(9/50 : ℚ), (-2 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (2 : ℚ))] [(0, (1 : ℚ))]),
      ((1/4 : ℚ), .overQ 0 [1, 0, 1, 0] ⟨(9/50 : ℚ), (-2 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (2 : ℚ))] [(0, (1 : ℚ))]),
      ((7/50 : ℚ), .overQ 1 [0, 0, 1, 3] ⟨(9/50 : ℚ), (-2 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (2 : ℚ))] [(0, (11 : ℚ))]),
      ((19/100 : ℚ), .overQ 1 [0, 0, 3, 0] ⟨(9/50 : ℚ), (-2 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (2 : ℚ))] [(0, (6 : ℚ))]),
      ((67/100 : ℚ), .Q 1 [1, 0, 1, 0] [(0, (4 : ℚ))]),
      ((2/25 : ℚ), .Q 2 [1, 1, 0, 0] [(0, (4 : ℚ))])] }
theorem a59rew0_008_ok : a59rew0_008.ok = true := by decide +kernel

/-- `reduction_early/10_10_n4_m3.json` -/
def a59rew0_009 : WCert :=
  { d := (59/140 : ℚ), alo := (9/100 : ℚ), ahi := (59/560 : ℚ), tlo := (2/25 : ℚ), thi := (61/200 : ℚ), n := 4, m := 3, guard := 1, bound := (6077/30800 : ℚ),
    rows := [
      ((101/220 : ℚ), .incl 0),
      ((1/5 : ℚ), .incl 2),
      ((103/220 : ℚ), .qlast),
      ((103/220 : ℚ), .dom 9),
      ((119/220 : ℚ), .Q 0 [1, 0, 1, 0] [(0, (3 : ℚ))]),
      ((9/110 : ℚ), .Q 1 [0, 0, 3, 0] [(0, (8 : ℚ))]),
      ((101/110 : ℚ), .Q 1 [1, 1, 0, 0] [(0, (3 : ℚ))]),
      ((1/4 : ℚ), .Q 2 [0, 0, 1, 4] [(0, (17 : ℚ))]),
      ((9/110 : ℚ), .Q 2 [0, 1, 2, 0] [(0, (8 : ℚ))])] }
theorem a59rew0_009_ok : a59rew0_009.ok = true := by decide +kernel

def a59rew0_all : List WCert := [a59rew0_000, a59rew0_001, a59rew0_002, a59rew0_003, a59rew0_004, a59rew0_005, a59rew0_006, a59rew0_007, a59rew0_008, a59rew0_009]
theorem a59rew0_all_ok : ∀ c ∈ a59rew0_all, c.ok = true := by
  intro c hc
  simp only [a59rew0_all, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a59rew0_000_ok
  · exact a59rew0_001_ok
  · exact a59rew0_002_ok
  · exact a59rew0_003_ok
  · exact a59rew0_004_ok
  · exact a59rew0_005_ok
  · exact a59rew0_006_ok
  · exact a59rew0_007_ok
  · exact a59rew0_008_ok
  · exact a59rew0_009_ok

end Leanify.ScalarR4.Data
end

section
-- from `Leanify.ScalarR4.Data.A59RECover`
set_option maxRecDepth 100000
set_option linter.style.longLine false

namespace Leanify.ScalarR4.Data
open Leanify.ScalarR4

def a59re_words : List WCert := a59rew0_all
theorem a59re_words_ok : ∀ c ∈ a59re_words, c.ok = true := a59rew0_all_ok
theorem a59re_words_db : certsDB (59/140 : ℚ) (1/5 : ℚ) a59re_words = true := by decide +kernel
def a59re_t0 : List PCert := ([] : List PCert)
theorem a59re_t0_ok : ∀ c ∈ a59re_t0, c.ok = true := (fun _ h => by simp [a59re_t0] at h)
theorem a59re_t0_db : a59re_t0.all (tcertDB (59/140 : ℚ) (1/5 : ℚ) false) = true := by decide +kernel
def a59re_t1 : List PCert := ([] : List PCert)
theorem a59re_t1_ok : ∀ c ∈ a59re_t1, c.ok = true := (fun _ h => by simp [a59re_t1] at h)
theorem a59re_t1_db : a59re_t1.all (tcertDB (59/140 : ℚ) (1/5 : ℚ) true) = true := by decide +kernel
def a59re_ext : List (List Aff) := []
def a59re_region : List Aff := [⟨(-2/25 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(61/400 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(-2/25 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(61/200 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (-1 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (-2 : ℚ), (1 : ℚ), (0 : ℚ)⟩]
/-- mixed cover: {'leaves': 11, 'splits': 10} -/
def a59re_cover : CTree :=
 (.split ⟨(-59/700 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/560 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-3/25 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/420 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-1 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 6 [[(2, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (2 : ℚ)), (10, (1 : ℚ))], [(0, (1 : ℚ)), (2, (1 : ℚ))], [(2, (1 : ℚ)), (10, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (4 : ℚ)), (10, (1 : ℚ))], [(0, (1 : ℚ))], [(10, (1 : ℚ))]])
 (.leaf 1 [[(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ)), (1, (1 : ℚ))], [(8, (1 : ℚ))], [(0, (1 : ℚ)), (1, (2 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(8, (1 : ℚ))], [(10, (1 : ℚ))]]))
 (.leaf 0 [[(0, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (2 : ℚ)), (9, (1 : ℚ))], [(7, (1 : ℚ))], [(0, (1 : ℚ)), (9, (1 : ℚ))], [(0, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (3 : ℚ)), (9, (1 : ℚ))], [(7, (1 : ℚ))], [(9, (1 : ℚ))]]))
 (.split ⟨(59/140 : ℚ), (-1 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 7 [[(2, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (2 : ℚ)), (9, (1 : ℚ))], [(7, (1 : ℚ))], [(2, (1 : ℚ)), (9, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (4 : ℚ)), (9, (1 : ℚ))], [(0, (1 : ℚ))], [(9, (1 : ℚ))]])
 (.leaf 1 [[(0, (1 : ℚ)), (7, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ)), (1, (1 : ℚ))], [(7, (1 : ℚ))], [(0, (1 : ℚ)), (1, (2 : ℚ))], [(0, (1 : ℚ)), (7, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(7, (1 : ℚ))], [(0, (1 : ℚ)), (1, (3 : ℚ))]])))
 (.split ⟨(-59/140 : ℚ), (2 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 2 [[(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ)), (1, (2 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ)), (1, (3 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ)), (6, (1 : ℚ))], [(8, (1 : ℚ))]])
 (.split ⟨(-9/100 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 9 [[(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (2 : ℚ)), (9, (1 : ℚ))], [(0, (2 : ℚ)), (1, (1 : ℚ))], [(0, (1 : ℚ)), (9, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (5 : ℚ)), (9, (1 : ℚ))], [(1, (1 : ℚ))], [(9, (1 : ℚ))]])
 (.leaf 8 [[(3, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (2 : ℚ)), (9, (1 : ℚ))], [(1, (1 : ℚ)), (3, (2 : ℚ))], [(3, (1 : ℚ)), (9, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (5 : ℚ)), (9, (1 : ℚ))], [(1, (1 : ℚ))], [(9, (1 : ℚ))]]))))
 (.split ⟨(-59/140 : ℚ), (3 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-2 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 4 [[(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ)), (2, (3 : ℚ))], [(0, (1 : ℚ)), (3, (2 : ℚ))], [(1, (1 : ℚ)), (2, (4 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(8, (1 : ℚ))]])
 (.leaf 3 [[(3, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (2, (2 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ)), (2, (3 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ)), (6, (1 : ℚ))], [(0, (1 : ℚ)), (2, (4 : ℚ))]]))
 (.leaf 5 [[(2, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (2 : ℚ)), (7, (1 : ℚ))], [(0, (1 : ℚ)), (2, (3 : ℚ))], [(2, (1 : ℚ)), (7, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (6 : ℚ)), (7, (1 : ℚ))], [(0, (1 : ℚ))], [(7, (1 : ℚ))]])))
theorem a59re_cover_ok : a59re_cover.ok (mixDoms a59re_words a59re_t0 a59re_t1 a59re_ext) a59re_region = true := by decide +kernel

end Leanify.ScalarR4.Data
end

section
-- from `Leanify.ScalarR4.Data.A59MIW0`
set_option maxRecDepth 100000
set_option linter.style.longLine false

namespace Leanify.ScalarR4.Data
open Leanify.ScalarR4

/-- `middle_core_words/01_01_n3_m2_2_25_7_40.json` -/
def a59miw0_000 : WCert :=
  { d := (59/140 : ℚ), alo := (2/25 : ℚ), ahi := (7/40 : ℚ), tlo := (1/6 : ℚ), thi := (7/40 : ℚ), n := 3, m := 2, guard := 2, bound := (885/4466 : ℚ),
    rows := [
      ((188/319 : ℚ), .incl 0),
      ((40/319 : ℚ), .plast),
      ((131/319 : ℚ), .overQ 0 [1, 1, 0] ⟨(59/406 : ℚ), (-30/29 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(6, (30/29 : ℚ))] [(3, (14/29 : ℚ)), (7, (14/29 : ℚ))]),
      ((74/319 : ℚ), .Q 1 [0, 1, 3] [(3, (9/2 : ℚ)), (7, (9/2 : ℚ))]),
      ((57/319 : ℚ), .Q 1 [0, 2, 1] [(3, (3 : ℚ)), (7, (3 : ℚ))]),
      ((188/319 : ℚ), .overQ 1 [2, 0, 0] ⟨(59/406 : ℚ), (-30/29 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(6, (30/29 : ℚ))] [(3, (14/29 : ℚ)), (7, (14/29 : ℚ))])] }
theorem a59miw0_000_ok : a59miw0_000.ok = true := by decide +kernel

/-- `middle_core_words/02_02_n3_m3_83_800_351_3200.json` -/
def a59miw0_001 : WCert :=
  { d := (59/140 : ℚ), alo := (83/800 : ℚ), ahi := (351/3200 : ℚ), tlo := (1/6 : ℚ), thi := (7/40 : ℚ), n := 3, m := 3, guard := 2, bound := (279/1414 : ℚ),
    rows := [
      ((31/101 : ℚ), .incl 0),
      ((92/101 : ℚ), .incl 2),
      ((70/101 : ℚ), .Q 0 [1, 0, 1] [(5, (3 : ℚ))]),
      ((9/101 : ℚ), .overQ 1 [0, 0, 4] ⟨(31/28 : ℚ), (-10 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (10 : ℚ))] []),
      ((30/101 : ℚ), .Q 1 [0, 1, 2] [(5, (7 : ℚ))]),
      ((62/101 : ℚ), .Q 1 [1, 1, 0] [(5, (3 : ℚ))]),
      ((9/101 : ℚ), .overQ 2 [0, 1, 3] ⟨(31/28 : ℚ), (-10 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (10 : ℚ))] [])] }
theorem a59miw0_001_ok : a59miw0_001.ok = true := by decide +kernel

/-- `middle_core_words/03_03_n3_m3_351_3200_721_6400.json` -/
def a59miw0_002 : WCert :=
  { d := (59/140 : ℚ), alo := (351/3200 : ℚ), ahi := (721/6400 : ℚ), tlo := (1/6 : ℚ), thi := (7/40 : ℚ), n := 3, m := 3, guard := 2, bound := (2163/10880 : ℚ),
    rows := [
      ((14/17 : ℚ), .incl 0),
      ((7/17 : ℚ), .incl 2),
      ((1230/2261 : ℚ), .dom 1),
      ((3/17 : ℚ), .Q 0 [0, 2, 0] [(0, (3 : ℚ))]),
      ((6/17 : ℚ), .overQ 1 [0, 0, 4] ⟨(2369/6080 : ℚ), (-460/133 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (460/133 : ℚ))] [(0, (870/133 : ℚ))]),
      ((11/17 : ℚ), .Q 1 [1, 1, 0] [(0, (3 : ℚ))]),
      ((10/17 : ℚ), .Q 2 [2, 0, 0] [(0, (3 : ℚ))])] }
theorem a59miw0_002_ok : a59miw0_002.ok = true := by decide +kernel

/-- `middle_core_words/04_04_n4_m3_2_25_147_1600.json` -/
def a59miw0_003 : WCert :=
  { d := (59/140 : ℚ), alo := (2/25 : ℚ), ahi := (147/1600 : ℚ), tlo := (1/6 : ℚ), thi := (7/40 : ℚ), n := 4, m := 3, guard := 2, bound := (7644/40525 : ℚ),
    rows := [
      ((1939/16210 : ℚ), .incl 0),
      ((13411/16210 : ℚ), .incl 1),
      ((5452/8105 : ℚ), .overQ 0 [0, 2, 0, 0] ⟨(294/2125 : ℚ), (-128/85 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (128/85 : ℚ))] [(5, (127/85 : ℚ))]),
      ((3367/16210 : ℚ), .Q 0 [1, 0, 0, 1] [(5, (4 : ℚ))]),
      ((2799/16210 : ℚ), .overQ 1 [0, 0, 3, 0] ⟨(294/2125 : ℚ), (-128/85 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (128/85 : ℚ))] [(5, (552/85 : ℚ))]),
      ((503/8105 : ℚ), .overQ 2 [0, 0, 0, 5] ⟨(294/2125 : ℚ), (-128/85 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (128/85 : ℚ))] [(5, (1402/85 : ℚ))]),
      ((7813/16210 : ℚ), .Q 2 [0, 1, 1, 1] [(5, (9 : ℚ))]),
      ((7391/16210 : ℚ), .overQ 2 [2, 0, 0, 0] ⟨(294/2125 : ℚ), (-128/85 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (128/85 : ℚ))] [(5, (127/85 : ℚ))])] }
theorem a59miw0_003_ok : a59miw0_003.ok = true := by decide +kernel

/-- `middle_core_words/05_05_n4_m3_147_1600_83_800.json` -/
def a59miw0_004 : WCert :=
  { d := (59/140 : ℚ), alo := (147/1600 : ℚ), ahi := (83/800 : ℚ), tlo := (1/6 : ℚ), thi := (7/40 : ℚ), n := 4, m := 3, guard := 2, bound := (343443/1717940 : ℚ),
    rows := [
      ((1 : ℚ), .incl 0),
      ((821/12271 : ℚ), .incl 1),
      ((405/12271 : ℚ), .incl 2),
      ((5309/12271 : ℚ), .plast),
      ((11450/12271 : ℚ), .Q 1 [1, 1, 0, 0] [(0, (3 : ℚ))]),
      ((3678/12271 : ℚ), .overQ 2 [0, 0, 3, 1] ⟨(1079/26600 : ℚ), (-52/133 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (52/133 : ℚ))] [(0, (1544/133 : ℚ))]),
      ((1642/12271 : ℚ), .overQ 2 [0, 1, 1, 2] ⟨(1079/26600 : ℚ), (-52/133 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (52/133 : ℚ))] [(0, (1544/133 : ℚ))]),
      ((6546/12271 : ℚ), .Q 2 [2, 0, 0, 0] [(0, (3 : ℚ))])] }
theorem a59miw0_004_ok : a59miw0_004.ok = true := by decide +kernel

/-- `middle_core_words/06_06_n4_m3_83_800_51_400.json` -/
def a59miw0_005 : WCert :=
  { d := (59/140 : ℚ), alo := (83/800 : ℚ), ahi := (51/400 : ℚ), tlo := (1/6 : ℚ), thi := (7/40 : ℚ), n := 4, m := 3, guard := 2, bound := (5409/28000 : ℚ),
    rows := [
      ((7/10 : ℚ), .incl 1),
      ((1/2 : ℚ), .incl 2),
      ((1 : ℚ), .plast),
      ((11/5 : ℚ), .dom 0),
      ((3/10 : ℚ), .Q 0 [0, 0, 3, 0] [(0, (7 : ℚ))]),
      ((7/10 : ℚ), .Q 0 [0, 2, 0, 0] [(0, (3 : ℚ))]),
      ((3/10 : ℚ), .Q 1 [0, 1, 2, 0] [(0, (7 : ℚ))]),
      ((1/2 : ℚ), .Q 2 [2, 0, 0, 0] [(0, (3 : ℚ))])] }
theorem a59miw0_005_ok : a59miw0_005.ok = true := by decide +kernel

/-- `middle_core_words/07_07_n4_m4_2_25_7_40.json` -/
def a59miw0_006 : WCert :=
  { d := (59/140 : ℚ), alo := (2/25 : ℚ), ahi := (7/40 : ℚ), tlo := (1/6 : ℚ), thi := (7/40 : ℚ), n := 4, m := 4, guard := 2, bound := (31/168 : ℚ),
    rows := [
      ((2/9 : ℚ), .incl 0),
      ((11/18 : ℚ), .incl 2),
      ((1 : ℚ), .qlast),
      ((1 : ℚ), .dom 2),
      ((5/6 : ℚ), .dom 5),
      ((7/9 : ℚ), .Q 0 [1, 0, 0, 1] [(5, (4 : ℚ))]),
      ((1/18 : ℚ), .Q 1 [0, 0, 0, 4] [(5, (14 : ℚ))]),
      ((1/2 : ℚ), .Q 1 [0, 2, 0, 0] [(5, (4 : ℚ))]),
      ((4/9 : ℚ), .Q 1 [1, 0, 1, 0] [(5, (4 : ℚ))]),
      ((7/18 : ℚ), .Q 2 [0, 0, 3, 0] [(5, (9 : ℚ))])] }
theorem a59miw0_006_ok : a59miw0_006.ok = true := by decide +kernel

/-- `middle_core_words/08_08_n5_m4_2_25_7_40.json` -/
def a59miw0_007 : WCert :=
  { d := (59/140 : ℚ), alo := (2/25 : ℚ), ahi := (7/40 : ℚ), tlo := (1/6 : ℚ), thi := (7/40 : ℚ), n := 5, m := 4, guard := 2, bound := (479/2520 : ℚ),
    rows := [
      ((5/6 : ℚ), .incl 2),
      ((1 : ℚ), .plast),
      ((1 : ℚ), .qlast),
      ((47/12 : ℚ), .dom 2),
      ((35/12 : ℚ), .dom 9),
      ((1 : ℚ), .Q 0 [0, 1, 1, 0, 0] [(2, (2 : ℚ)), (9, (2 : ℚ))]),
      ((1/6 : ℚ), .Q 1 [0, 0, 0, 4, 0] [(2, (7 : ℚ)), (9, (7 : ℚ))]),
      ((5/6 : ℚ), .Q 1 [1, 0, 1, 0, 0] [(2, (2 : ℚ)), (9, (2 : ℚ))]),
      ((1/6 : ℚ), .Q 2 [1, 0, 0, 2, 0] [(2, (9/2 : ℚ)), (9, (9/2 : ℚ))])] }
theorem a59miw0_007_ok : a59miw0_007.ok = true := by decide +kernel

def a59miw0_all : List WCert := [a59miw0_000, a59miw0_001, a59miw0_002, a59miw0_003, a59miw0_004, a59miw0_005, a59miw0_006, a59miw0_007]
theorem a59miw0_all_ok : ∀ c ∈ a59miw0_all, c.ok = true := by
  intro c hc
  simp only [a59miw0_all, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a59miw0_000_ok
  · exact a59miw0_001_ok
  · exact a59miw0_002_ok
  · exact a59miw0_003_ok
  · exact a59miw0_004_ok
  · exact a59miw0_005_ok
  · exact a59miw0_006_ok
  · exact a59miw0_007_ok

end Leanify.ScalarR4.Data
end

section
-- from `Leanify.ScalarR4.Data.A59MICover`
set_option maxRecDepth 100000
set_option linter.style.longLine false

namespace Leanify.ScalarR4.Data
open Leanify.ScalarR4

def a59mi_words : List WCert := a59miw0_all
theorem a59mi_words_ok : ∀ c ∈ a59mi_words, c.ok = true := a59miw0_all_ok
theorem a59mi_words_db : certsDB (59/140 : ℚ) (1/5 : ℚ) a59mi_words = true := by decide +kernel
def a59mi_t0 : List PCert := ([] : List PCert)
theorem a59mi_t0_ok : ∀ c ∈ a59mi_t0, c.ok = true := (fun _ h => by simp [a59mi_t0] at h)
theorem a59mi_t0_db : a59mi_t0.all (tcertDB (59/140 : ℚ) (1/5 : ℚ) false) = true := by decide +kernel
def a59mi_t1 : List PCert := ([] : List PCert)
theorem a59mi_t1_ok : ∀ c ∈ a59mi_t1, c.ok = true := (fun _ h => by simp [a59mi_t1] at h)
theorem a59mi_t1_db : a59mi_t1.all (tcertDB (59/140 : ℚ) (1/5 : ℚ) true) = true := by decide +kernel
def a59mi_ext : List (List Aff) := []
def a59mi_region : List Aff := [⟨(-2/25 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(9/80 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(-1/6 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(7/40 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (-1 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (2 : ℚ), (-1 : ℚ), (0 : ℚ)⟩]
/-- mixed cover: {'leaves': 7, 'splits': 6} -/
def a59mi_cover : CTree :=
 (.split ⟨(-147/1600 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(83/800 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 4 [[(1, (1 : ℚ))], [(0, (1 : ℚ))], [(4, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ)), (4, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (3 : ℚ)), (4, (1 : ℚ))], [(0, (2 : ℚ)), (5, (1 : ℚ))], [(1, (2 : ℚ)), (5, (1 : ℚ))]])
 (.split ⟨(351/3200 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/560 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 1 [[(0, (1 : ℚ))], [(1, (1 : ℚ))], [(6, (1 : ℚ))], [(7, (1 : ℚ))], [(1, (1 : ℚ)), (6, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (3 : ℚ)), (6, (1 : ℚ))], [(1, (2 : ℚ)), (7, (1 : ℚ))], [(0, (2 : ℚ)), (7, (1 : ℚ))]])
 (.leaf 5 [[(2, (1 : ℚ))], [(0, (1 : ℚ))], [(6, (1 : ℚ))], [(7, (1 : ℚ))], [(0, (1 : ℚ)), (6, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (3 : ℚ)), (6, (1 : ℚ))], [(0, (2 : ℚ)), (7, (1 : ℚ))], [(2, (2 : ℚ)), (7, (1 : ℚ))]]))
 (.leaf 2 [[(0, (1 : ℚ))], [(4, (1 : ℚ))], [(5, (1 : ℚ))], [(6, (1 : ℚ))], [(4, (1 : ℚ)), (5, (1 : ℚ))], [(0, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (3 : ℚ)), (5, (1 : ℚ))], [(4, (2 : ℚ)), (6, (1 : ℚ))], [(0, (2 : ℚ)), (6, (1 : ℚ))]])))
 (.split ⟨(-59/700 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (3 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 3 [[(1, (1 : ℚ))], [(2, (1 : ℚ))], [(5, (1 : ℚ))], [(6, (1 : ℚ))], [(2, (1 : ℚ)), (5, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (2 : ℚ)), (6, (1 : ℚ))], [(8, (1 : ℚ))]])
 (.leaf 6 [[(1, (1 : ℚ))], [(0, (1/3 : ℚ)), (5, (1/3 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ)), (1, (3 : ℚ))], [(0, (1/3 : ℚ)), (5, (4/3 : ℚ))], [(1, (1 : ℚ))], [(0, (1/3 : ℚ)), (5, (1/3 : ℚ))], [(1, (4 : ℚ)), (5, (1 : ℚ))], [(0, (1 : ℚ))], [(8, (1 : ℚ))]]))
 (.leaf 7 [[(4, (1/2 : ℚ)), (7, (1/2 : ℚ))], [(0, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (2 : ℚ)), (7, (1 : ℚ))], [(0, (1 : ℚ)), (4, (1 : ℚ))], [(4, (1/2 : ℚ)), (7, (1/2 : ℚ))], [(0, (1 : ℚ))], [(4, (3 : ℚ)), (7, (2 : ℚ))], [(0, (5 : ℚ)), (7, (1 : ℚ))], [(7, (1 : ℚ))]])))
theorem a59mi_cover_ok : a59mi_cover.ok (mixDoms a59mi_words a59mi_t0 a59mi_t1 a59mi_ext) a59mi_region = true := by decide +kernel

end Leanify.ScalarR4.Data
end

section
-- from `Leanify.ScalarR4.Data.A59UPW0`
set_option maxRecDepth 100000
set_option linter.style.longLine false

namespace Leanify.ScalarR4.Data
open Leanify.ScalarR4

/-- `upper_words/01_01_1_5_61_200_1_10_59_560_n4_m3.json` -/
def a59upw0_000 : WCert :=
  { d := (59/140 : ℚ), alo := (1/10 : ℚ), ahi := (59/560 : ℚ), tlo := (1/5 : ℚ), thi := (61/200 : ℚ), n := 4, m := 3, guard := 2, bound := (589/3080 : ℚ),
    rows := [
      ((3/11 : ℚ), .incl 1),
      ((3/22 : ℚ), .incl 2),
      ((19/22 : ℚ), .qlast),
      ((19/22 : ℚ), .dom 2),
      ((8/11 : ℚ), .Q 0 [0, 1, 1, 1] [(0, (7 : ℚ))]),
      ((1/22 : ℚ), .Q 0 [1, 0, 0, 2] [(0, (7 : ℚ))]),
      ((5/22 : ℚ), .Q 0 [1, 0, 1, 0] [(0, (3 : ℚ))]),
      ((2/11 : ℚ), .Q 1 [1, 0, 1, 1] [(0, (7 : ℚ))]),
      ((6/11 : ℚ), .Q 1 [1, 1, 0, 0] [(0, (3 : ℚ))])] }
theorem a59upw0_000_ok : a59upw0_000.ok = true := by decide +kernel

/-- `upper_words/02_02_1_5_61_200_2_15_59_420_n3_m2.json` -/
def a59upw0_001 : WCert :=
  { d := (59/140 : ℚ), alo := (2/15 : ℚ), ahi := (59/420 : ℚ), tlo := (1/5 : ℚ), thi := (61/200 : ℚ), n := 3, m := 2, guard := 2, bound := (3953/20685 : ℚ),
    rows := [
      ((126/197 : ℚ), .incl 0),
      ((52/197 : ℚ), .plast),
      ((71/197 : ℚ), .Q 0 [1, 1, 0] [(0, (2 : ℚ))]),
      ((29/197 : ℚ), .Q 1 [0, 0, 5] [(0, (12 : ℚ))]),
      ((42/197 : ℚ), .overQ 1 [0, 3, 0] ⟨(118/315 : ℚ), (-8/3 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (8/3 : ℚ))] [(0, (7/3 : ℚ))]),
      ((126/197 : ℚ), .Q 1 [2, 0, 0] [(0, (2 : ℚ))])] }
theorem a59upw0_001_ok : a59upw0_001.ok = true := by decide +kernel

/-- `upper_words/03_03_1_5_61_200_3_25_2_15_n3_m2.json` -/
def a59upw0_002 : WCert :=
  { d := (59/140 : ℚ), alo := (3/25 : ℚ), ahi := (2/15 : ℚ), tlo := (1/5 : ℚ), thi := (61/200 : ℚ), n := 3, m := 2, guard := 2, bound := (34/175 : ℚ),
    rows := [
      ((19/35 : ℚ), .incl 1),
      ((6/35 : ℚ), .Q 0 [0, 1, 2] [(0, (6 : ℚ))]),
      ((1/35 : ℚ), .Q 0 [1, 0, 1] [(0, (3 : ℚ))]),
      ((4/5 : ℚ), .overQ 0 [1, 1, 0] ⟨(17/70 : ℚ), (-51/28 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (51/28 : ℚ))] [(0, (5/28 : ℚ))]),
      ((2/7 : ℚ), .Q 1 [0, 2, 1] [(0, (6 : ℚ))]),
      ((6/35 : ℚ), .Q 1 [1, 0, 2] [(0, (6 : ℚ))])] }
theorem a59upw0_002_ok : a59upw0_002.ok = true := by decide +kernel

/-- `upper_words/04_04_1_5_61_200_59_560_3_25_n3_m2.json` -/
def a59upw0_003 : WCert :=
  { d := (59/140 : ℚ), alo := (59/560 : ℚ), ahi := (3/25 : ℚ), tlo := (1/5 : ℚ), thi := (61/200 : ℚ), n := 3, m := 2, guard := 2, bound := (33/175 : ℚ),
    rows := [
      ((3/7 : ℚ), .incl 1),
      ((151/287 : ℚ), .dom 1),
      ((2/7 : ℚ), .Q 0 [0, 2, 0] [(0, (3 : ℚ))]),
      ((5/7 : ℚ), .Q 0 [1, 0, 1] [(0, (3 : ℚ))]),
      ((2/7 : ℚ), .overQ 1 [0, 2, 1] ⟨(18/41 : ℚ), (-150/41 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (150/41 : ℚ))] [(0, (96/41 : ℚ))]),
      ((2/7 : ℚ), .Q 1 [1, 1, 0] [(0, (3 : ℚ))])] }
theorem a59upw0_003_ok : a59upw0_003.ok = true := by decide +kernel

/-- `upper_words/05_05_1_5_61_200_59_560_3_25_n3_m3.json` -/
def a59upw0_004 : WCert :=
  { d := (59/140 : ℚ), alo := (59/560 : ℚ), ahi := (3/25 : ℚ), tlo := (1/5 : ℚ), thi := (61/200 : ℚ), n := 3, m := 3, guard := 2, bound := (251/1400 : ℚ),
    rows := [
      ((2/5 : ℚ), .incl 1),
      ((1 : ℚ), .qlast),
      ((2/5 : ℚ), .dom 0),
      ((1 : ℚ), .dom 2),
      ((2/5 : ℚ), .Q 0 [0, 2, 0] [(0, (3 : ℚ))]),
      ((3/5 : ℚ), .Q 0 [1, 0, 1] [(0, (3 : ℚ))]),
      ((1/5 : ℚ), .Q 1 [0, 1, 2] [(0, (7 : ℚ))]),
      ((2/5 : ℚ), .Q 1 [1, 1, 0] [(0, (3 : ℚ))])] }
theorem a59upw0_004_ok : a59upw0_004.ok = true := by decide +kernel

/-- `upper_words/06_06_7_40_1_5_1_10_59_560_n4_m3.json` -/
def a59upw0_005 : WCert :=
  { d := (59/140 : ℚ), alo := (1/10 : ℚ), ahi := (59/560 : ℚ), tlo := (7/40 : ℚ), thi := (1/5 : ℚ), n := 4, m := 3, guard := 2, bound := (1121/5740 : ℚ),
    rows := [
      ((24/41 : ℚ), .incl 0),
      ((23/41 : ℚ), .incl 2),
      ((19/41 : ℚ), .plast),
      ((17/41 : ℚ), .Q 0 [1, 0, 1, 0] [(0, (3 : ℚ))]),
      ((22/41 : ℚ), .Q 1 [1, 0, 1, 1] [(0, (7 : ℚ))]),
      ((19/41 : ℚ), .Q 1 [1, 1, 0, 0] [(0, (3 : ℚ))]),
      ((11/41 : ℚ), .Q 2 [0, 2, 1, 0] [(0, (7 : ℚ))]),
      ((7/41 : ℚ), .Q 2 [1, 0, 2, 0] [(0, (7 : ℚ))])] }
theorem a59upw0_005_ok : a59upw0_005.ok = true := by decide +kernel

/-- `upper_words/07_07_7_40_1_5_2_15_59_420_n3_m2.json` -/
def a59upw0_006 : WCert :=
  { d := (59/140 : ℚ), alo := (2/15 : ℚ), ahi := (59/420 : ℚ), tlo := (7/40 : ℚ), thi := (1/5 : ℚ), n := 3, m := 2, guard := 2, bound := (3953/20685 : ℚ),
    rows := [
      ((126/197 : ℚ), .incl 0),
      ((52/197 : ℚ), .plast),
      ((71/197 : ℚ), .Q 0 [1, 1, 0] [(0, (2 : ℚ))]),
      ((29/197 : ℚ), .Q 1 [0, 0, 5] [(0, (12 : ℚ))]),
      ((42/197 : ℚ), .overQ 1 [0, 3, 0] ⟨(118/315 : ℚ), (-8/3 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (8/3 : ℚ))] [(0, (7/3 : ℚ))]),
      ((126/197 : ℚ), .Q 1 [2, 0, 0] [(0, (2 : ℚ))])] }
theorem a59upw0_006_ok : a59upw0_006.ok = true := by decide +kernel

/-- `upper_words/08_08_7_40_1_5_3_25_2_15_n3_m2.json` -/
def a59upw0_007 : WCert :=
  { d := (59/140 : ℚ), alo := (3/25 : ℚ), ahi := (2/15 : ℚ), tlo := (7/40 : ℚ), thi := (1/5 : ℚ), n := 3, m := 2, guard := 2, bound := (34/175 : ℚ),
    rows := [
      ((19/35 : ℚ), .incl 1),
      ((6/35 : ℚ), .Q 0 [0, 1, 2] [(0, (6 : ℚ))]),
      ((1/35 : ℚ), .Q 0 [0, 2, 0] [(0, (3 : ℚ))]),
      ((4/5 : ℚ), .overQ 0 [1, 1, 0] ⟨(17/70 : ℚ), (-51/28 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (51/28 : ℚ))] [(0, (5/28 : ℚ))]),
      ((9/35 : ℚ), .Q 1 [0, 2, 1] [(0, (6 : ℚ))]),
      ((1/5 : ℚ), .Q 1 [1, 0, 2] [(0, (6 : ℚ))])] }
theorem a59upw0_007_ok : a59upw0_007.ok = true := by decide +kernel

/-- `upper_words/09_09_7_40_1_5_3_25_2_15_n3_m3.json` -/
def a59upw0_008 : WCert :=
  { d := (59/140 : ℚ), alo := (3/25 : ℚ), ahi := (2/15 : ℚ), tlo := (7/40 : ℚ), thi := (1/5 : ℚ), n := 3, m := 3, guard := 2, bound := (39/200 : ℚ),
    rows := [
      ((3/7 : ℚ), .incl 1),
      ((1 : ℚ), .qlast),
      ((3/7 : ℚ), .dom 0),
      ((1 : ℚ), .dom 2),
      ((4/7 : ℚ), .Q 0 [0, 2, 0] [(0, (3 : ℚ))]),
      ((3/7 : ℚ), .Q 0 [1, 0, 1] [(0, (3 : ℚ))]),
      ((2/7 : ℚ), .Q 1 [1, 0, 2] [(0, (6 : ℚ))]),
      ((2/7 : ℚ), .Q 1 [1, 1, 0] [(0, (3 : ℚ))])] }
theorem a59upw0_008_ok : a59upw0_008.ok = true := by decide +kernel

/-- `upper_words/10_10_7_40_1_5_59_560_3_25_n3_m2.json` -/
def a59upw0_009 : WCert :=
  { d := (59/140 : ℚ), alo := (59/560 : ℚ), ahi := (3/25 : ℚ), tlo := (7/40 : ℚ), thi := (1/5 : ℚ), n := 3, m := 2, guard := 2, bound := (33/175 : ℚ),
    rows := [
      ((3/7 : ℚ), .incl 0),
      ((83/91 : ℚ), .dom 1),
      ((1/7 : ℚ), .Q 0 [0, 2, 0] [(3, (3/2 : ℚ)), (7, (3/2 : ℚ))]),
      ((3/7 : ℚ), .Q 0 [1, 0, 1] [(3, (3/2 : ℚ)), (7, (3/2 : ℚ))]),
      ((2/7 : ℚ), .overQ 1 [1, 0, 2] ⟨(18/65 : ℚ), (-30/13 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (30/13 : ℚ))] [(3, (24/13 : ℚ)), (7, (24/13 : ℚ))]),
      ((5/7 : ℚ), .Q 1 [1, 1, 0] [(3, (3/2 : ℚ)), (7, (3/2 : ℚ))])] }
theorem a59upw0_009_ok : a59upw0_009.ok = true := by decide +kernel

/-- `upper_words/11_11_7_40_1_5_59_700_9_100_n4_m3.json` -/
def a59upw0_010 : WCert :=
  { d := (59/140 : ℚ), alo := (59/700 : ℚ), ahi := (9/100 : ℚ), tlo := (7/40 : ℚ), thi := (1/5 : ℚ), n := 4, m := 3, guard := 2, bound := (5787/32240 : ℚ),
    rows := [
      ((1 : ℚ), .incl 0),
      ((9/1612 : ℚ), .incl 2),
      ((18/403 : ℚ), .Q 1 [0, 0, 3, 0] [(2, (4 : ℚ)), (9, (4 : ℚ))]),
      ((11/31 : ℚ), .Q 1 [1, 0, 0, 2] [(2, (4 : ℚ)), (9, (4 : ℚ))]),
      ((242/403 : ℚ), .overQ 1 [1, 1, 0, 0] ⟨(9/140 : ℚ), (-5/7 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (5/7 : ℚ))] [(2, (8/7 : ℚ)), (9, (8/7 : ℚ))]),
      ((9/124 : ℚ), .overQ 2 [0, 0, 1, 4] ⟨(207/140 : ℚ), (-115/7 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (115/7 : ℚ))] [(2, (2/7 : ℚ)), (9, (2/7 : ℚ))]),
      ((161/403 : ℚ), .Q 2 [0, 1, 2, 0] [(2, (4 : ℚ)), (9, (4 : ℚ))]),
      ((421/806 : ℚ), .overQ 2 [2, 0, 0, 0] ⟨(9/140 : ℚ), (-5/7 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (5/7 : ℚ))] [(2, (8/7 : ℚ)), (9, (8/7 : ℚ))])] }
theorem a59upw0_010_ok : a59upw0_010.ok = true := by decide +kernel

/-- `upper_words/12_12_7_40_1_5_9_100_1_10_n4_m3.json` -/
def a59upw0_011 : WCert :=
  { d := (59/140 : ℚ), alo := (9/100 : ℚ), ahi := (1/10 : ℚ), tlo := (7/40 : ℚ), thi := (1/5 : ℚ), n := 4, m := 3, guard := 2, bound := (41/210 : ℚ),
    rows := [
      ((37/42 : ℚ), .incl 1),
      ((1/6 : ℚ), .incl 2),
      ((1/14 : ℚ), .overQ 0 [0, 0, 1, 3] ⟨(19/70 : ℚ), (-19/7 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (19/7 : ℚ))] [(0, (65/7 : ℚ))]),
      ((2/21 : ℚ), .overQ 0 [0, 1, 1, 1] ⟨(39/70 : ℚ), (-39/7 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (39/7 : ℚ))] [(0, (10/7 : ℚ))]),
      ((5/6 : ℚ), .Q 0 [0, 2, 0, 0] [(0, (3 : ℚ))]),
      ((5/42 : ℚ), .overQ 1 [0, 1, 0, 3] ⟨(19/70 : ℚ), (-19/7 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (19/7 : ℚ))] [(0, (65/7 : ℚ))]),
      ((1/3 : ℚ), .overQ 2 [0, 0, 3, 1] ⟨(19/70 : ℚ), (-19/7 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (19/7 : ℚ))] [(0, (65/7 : ℚ))]),
      ((1/2 : ℚ), .Q 2 [2, 0, 0, 0] [(0, (3 : ℚ))])] }
theorem a59upw0_011_ok : a59upw0_011.ok = true := by decide +kernel

/-- `upper_words/13_13_59_560_1221_11200.json` -/
def a59upw0_012 : WCert :=
  { d := (59/140 : ℚ), alo := (59/560 : ℚ), ahi := (1221/11200 : ℚ), tlo := (7/40 : ℚ), thi := (1/5 : ℚ), n := 3, m := 3, guard := 2, bound := (10989/56000 : ℚ),
    rows := [
      ((1 : ℚ), .incl 0),
      ((1/5 : ℚ), .incl 2),
      ((9/5 : ℚ), .dom 1),
      ((3/5 : ℚ), .Q 1 [0, 1, 2] [(0, (7 : ℚ))]),
      ((2/5 : ℚ), .Q 1 [1, 1, 0] [(0, (3 : ℚ))]),
      ((4/5 : ℚ), .Q 2 [2, 0, 0] [(0, (3 : ℚ))])] }
theorem a59upw0_012_ok : a59upw0_012.ok = true := by decide +kernel

/-- `upper_words/14_14_1221_11200_631_5600.json` -/
def a59upw0_013 : WCert :=
  { d := (59/140 : ℚ), alo := (1221/11200 : ℚ), ahi := (631/5600 : ℚ), tlo := (7/40 : ℚ), thi := (1/5 : ℚ), n := 3, m := 3, guard := 2, bound := (1893/9520 : ℚ),
    rows := [
      ((4/17 : ℚ), .incl 1),
      ((1 : ℚ), .incl 2),
      ((90/697 : ℚ), .dom 1),
      ((7/17 : ℚ), .Q 0 [0, 2, 0] [(0, (3 : ℚ))]),
      ((10/17 : ℚ), .Q 0 [1, 0, 1] [(0, (3 : ℚ))]),
      ((6/17 : ℚ), .overQ 1 [0, 0, 4] ⟨(11989/22960 : ℚ), (-190/41 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (190/41 : ℚ))] [(0, (220/41 : ℚ))]),
      ((7/17 : ℚ), .Q 1 [1, 1, 0] [(0, (3 : ℚ))])] }
theorem a59upw0_013_ok : a59upw0_013.ok = true := by decide +kernel

/-- `upper_words/15_15_631_5600_3_25.json` -/
def a59upw0_014 : WCert :=
  { d := (59/140 : ℚ), alo := (631/5600 : ℚ), ahi := (3/25 : ℚ), tlo := (7/40 : ℚ), thi := (1/5 : ℚ), n := 3, m := 3, guard := 2, bound := (207/1036 : ℚ),
    rows := [
      ((21/37 : ℚ), .incl 1),
      ((30/37 : ℚ), .qlast),
      ((30/37 : ℚ), .dom 2),
      ((24/37 : ℚ), .Q 0 [0, 2, 0] [(0, (3 : ℚ))]),
      ((13/37 : ℚ), .Q 0 [1, 0, 1] [(0, (3 : ℚ))]),
      ((6/37 : ℚ), .Q 1 [0, 0, 4] [(0, (10 : ℚ))]),
      ((10/37 : ℚ), .Q 1 [1, 1, 0] [(0, (3 : ℚ))]),
      ((7/37 : ℚ), .Q 2 [2, 0, 0] [(0, (3 : ℚ))])] }
theorem a59upw0_014_ok : a59upw0_014.ok = true := by decide +kernel

/-- `upper_words/16_16_1_5_59_280.json` -/
def a59upw0_015 : WCert :=
  { d := (59/140 : ℚ), alo := (1/5 : ℚ), ahi := (59/280 : ℚ), tlo := (7/40 : ℚ), thi := (61/200 : ℚ), n := 2, m := 1, guard := 2, bound := (83/420 : ℚ),
    rows := [
      ((1/3 : ℚ), .incl 0),
      ((1 : ℚ), .plast),
      ((2 : ℚ), .dom 0),
      ((2/3 : ℚ), .overQ 0 [2, 0] ⟨(37/140 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (1 : ℚ))] [])] }
theorem a59upw0_015_ok : a59upw0_015.ok = true := by decide +kernel

/-- `upper_words/17_17_59_420_1_5.json` -/
def a59upw0_016 : WCert :=
  { d := (59/140 : ℚ), alo := (59/420 : ℚ), ahi := (1/5 : ℚ), tlo := (7/40 : ℚ), thi := (61/200 : ℚ), n := 2, m := 1, guard := 2, bound := (251/1260 : ℚ),
    rows := [
      ((1/9 : ℚ), .incl 0),
      ((1/3 : ℚ), .plast),
      ((2/3 : ℚ), .Q 0 [1, 1] [(0, (2 : ℚ))]),
      ((2/9 : ℚ), .overQ 0 [2, 0] ⟨(37/140 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩ [(1, (1 : ℚ))] [])] }
theorem a59upw0_016_ok : a59upw0_016.ok = true := by decide +kernel

def a59upw0_all : List WCert := [a59upw0_000, a59upw0_001, a59upw0_002, a59upw0_003, a59upw0_004, a59upw0_005, a59upw0_006, a59upw0_007, a59upw0_008, a59upw0_009, a59upw0_010, a59upw0_011, a59upw0_012, a59upw0_013, a59upw0_014, a59upw0_015, a59upw0_016]
theorem a59upw0_all_ok : ∀ c ∈ a59upw0_all, c.ok = true := by
  intro c hc
  simp only [a59upw0_all, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a59upw0_000_ok
  · exact a59upw0_001_ok
  · exact a59upw0_002_ok
  · exact a59upw0_003_ok
  · exact a59upw0_004_ok
  · exact a59upw0_005_ok
  · exact a59upw0_006_ok
  · exact a59upw0_007_ok
  · exact a59upw0_008_ok
  · exact a59upw0_009_ok
  · exact a59upw0_010_ok
  · exact a59upw0_011_ok
  · exact a59upw0_012_ok
  · exact a59upw0_013_ok
  · exact a59upw0_014_ok
  · exact a59upw0_015_ok
  · exact a59upw0_016_ok

end Leanify.ScalarR4.Data
end

section
-- from `Leanify.ScalarR4.Data.A59UPT0`
set_option maxRecDepth 100000
set_option linter.style.longLine false

namespace Leanify.ScalarR4.Data
open Leanify.ScalarR4

/-- `upper_physical/01_01_n3_7_40_19_100.json` -/
def a59upt0_000 : PCert :=
  { d := (59/140 : ℚ),
    dom := [⟨(-7/40 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(19/100 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩],
    pts := [⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (-3/2 : ℚ), (0 : ℚ)⟩, ⟨(81/140 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (-5/2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(199/280 : ℚ), (0 : ℚ), (-7/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-5 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(59/420 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(33/140 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(11/70 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(11/140 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(199/280 : ℚ), (0 : ℚ), (-5/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-4 : ℚ), (0 : ℚ)⟩, ⟨(129/140 : ℚ), (0 : ℚ), (-7/2 : ℚ), (0 : ℚ)⟩, ⟨(59/70 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ)⟩, ⟨(33/140 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(11/70 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(11/140 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(81/140 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(199/280 : ℚ), (0 : ℚ), (-3/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ)⟩, ⟨(129/140 : ℚ), (0 : ℚ), (-5/2 : ℚ), (0 : ℚ)⟩, ⟨(59/70 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(33/140 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(11/70 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(11/140 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(81/140 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(199/280 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(129/140 : ℚ), (0 : ℚ), (-3/2 : ℚ), (0 : ℚ)⟩, ⟨(59/70 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(33/140 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(11/70 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(11/140 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(81/140 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(199/280 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(129/140 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(59/70 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(33/140 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(11/70 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(11/140 : ℚ), (0 : ℚ), (9/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (5 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(81/140 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(199/280 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(129/140 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(59/70 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(33/140 : ℚ), (0 : ℚ), (9/2 : ℚ), (0 : ℚ)⟩, ⟨(11/70 : ℚ), (0 : ℚ), (5 : ℚ), (0 : ℚ)⟩, ⟨(11/140 : ℚ), (0 : ℚ), (11/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (6 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (9/2 : ℚ), (0 : ℚ)⟩, ⟨(81/140 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(199/280 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩],
    ord := [[(1, (3/2 : ℚ))], [(1, (3/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(1, (3/2 : ℚ))], [(0, (5 : ℚ))], [], [(1, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(1, (3/2 : ℚ))], [(1, (3/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (7/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(1, (3/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(1, (3/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (7/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(1, (3/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(1, (3/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (7/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(1, (3/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(1, (3/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (7/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(1, (3/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(1, (3/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (7/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(1, (3/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(1, (3/2 : ℚ))]],
    iA := 0, iT := 12, iD := 29, last := false, n := 0, iY := 0, iSL := 0, density := 0, bound := (2797/14000 : ℚ), zp := some ⟨(59/420 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩,
    rows := [
      ((8/25 : ℚ), .nonneg false 0),
      ((1 : ℚ), .incl 0),
      ((8/25 : ℚ), .nonneg false 1),
      ((1 : ℚ), .incl 1),
      ((6/5 : ℚ), .incl 2),
      ((6/5 : ℚ), .incl 3),
      ((3/5 : ℚ), .nonneg false 4),
      ((31/25 : ℚ), .incl 4),
      ((3/5 : ℚ), .nonneg false 5),
      ((31/25 : ℚ), .incl 5),
      ((3/5 : ℚ), .nonneg false 6),
      ((1 : ℚ), .incl 6),
      ((3/5 : ℚ), .nonneg false 7),
      ((1 : ℚ), .incl 7),
      ((47/150 : ℚ), .nonneg false 10),
      ((29/150 : ℚ), .nonneg false 11),
      ((23/75 : ℚ), .incl 12),
      ((23/50 : ℚ), .incl 13),
      ((23/50 : ℚ), .incl 14),
      ((23/50 : ℚ), .incl 15),
      ((23/50 : ℚ), .incl 16),
      ((3/10 : ℚ), .nonneg false 17),
      ((7/150 : ℚ), .nonneg true 17),
      ((3/10 : ℚ), .nonneg false 18),
      ((3/50 : ℚ), .nonneg true 18),
      ((1/10 : ℚ), .incl 28),
      ((1/75 : ℚ), .nonneg true 29),
      ((1/75 : ℚ), .nonneg false 30),
      ((13/75 : ℚ), .incl 33),
      ((16/75 : ℚ), .incl 34),
      ((13/75 : ℚ), .incl 35),
      ((13/75 : ℚ), .incl 36),
      ((1/10 : ℚ), .incl 39),
      ((1/5 : ℚ), .incl 53),
      ((53/150 : ℚ), .incl 54),
      ((6/25 : ℚ), .box true 60),
      ((1/25 : ℚ), .shift 1 false true 9 10 22 23),
      ((1/25 : ℚ), .shift 1 true true 22 23 34 35),
      ((1/10 : ℚ), .shift 1 true true 27 28 39 40),
      ((1/10 : ℚ), .shift 1 false false 28 29 40 41),
      ((1/75 : ℚ), .shift 1 false false 37 38 49 50),
      ((7/30 : ℚ), .dil 2 false 15 17 29 33),
      ((7/50 : ℚ), .dil 2 true 15 17 29 33),
      ((1/25 : ℚ), .dil 3 false 8 11 29 34),
      ((1/75 : ℚ), .orefl 0 3 false true false true 8 9 38 39 [] []),
      ((6/25 : ℚ), .orefl 0 1 false true false true 8 19 49 60 [] [(0, (9/2 : ℚ))]),
      ((31/75 : ℚ), .orefl 0 1 false true true false 9 13 54 59 [] [(0, (7/2 : ℚ))]),
      ((53/150 : ℚ), .orefl 0 1 false true false true 10 12 55 57 [] []),
      ((7/30 : ℚ), .orefl 0 2 false true false true 12 15 39 43 [] []),
      ((7/50 : ℚ), .orefl 0 2 false true true false 12 15 39 43 [] []),
      ((16/75 : ℚ), .orefl 0 1 false true false true 13 25 43 54 [] []),
      ((4/25 : ℚ), .orefl 0 1 false true true false 13 25 43 54 [] []),
      ((1/25 : ℚ), .orefl 0 1 false true false true 13 29 39 54 [] []),
      ((2/15 : ℚ), .orefl 0 1 false true false true 17 19 49 51 [] []),
      ((7/150 : ℚ), .orefl 0 1 false true true false 17 20 48 51 [] []),
      ((1/10 : ℚ), .orefl 0 1 false true true false 17 27 41 51 [] []),
      ((1/75 : ℚ), .orefl 0 1 false true true false 18 20 48 50 [] []),
      ((3/50 : ℚ), .orefl 0 1 false true false true 20 23 45 48 [] []),
      ((1/50 : ℚ), .orefl 0 1 false true false true 23 26 42 45 [] []),
      ((1/50 : ℚ), .orefl 0 1 false true true false 26 29 39 42 [] []),
      ((7/150 : ℚ), .circle ⟨1, false, 2, 0, some (false, [(0, (4 : ℚ))])⟩ ⟨1, false, 49, 37, none⟩ ⟨1, false, 51, 39, none⟩ [] [(1, (1 : ℚ))] []),
      ((3/50 : ℚ), .circle ⟨1, false, 17, 4, none⟩ ⟨1, false, 29, 17, none⟩ ⟨1, false, 45, 33, none⟩ [] [(0, (1 : ℚ))] []),
      ((1/5 : ℚ), .circle ⟨1, false, 17, 4, none⟩ ⟨1, false, 37, 25, none⟩ ⟨1, false, 53, 41, none⟩ [] [(1, (2 : ℚ))] []),
      ((3/50 : ℚ), .circle ⟨1, false, 29, 17, none⟩ ⟨1, false, 29, 17, none⟩ ⟨1, false, 57, 45, none⟩ [] [] []),
      ((47/150 : ℚ), .circle ⟨1, true, 29, 17, none⟩ ⟨1, false, 17, 4, none⟩ ⟨1, true, 45, 33, none⟩ [] [(0, (2 : ℚ))] [(1, (1 : ℚ))]),
      ((53/150 : ℚ), .circle ⟨1, true, 29, 17, none⟩ ⟨1, false, 29, 17, none⟩ ⟨1, true, 57, 45, none⟩ [] [(0, (1 : ℚ))] [(1, (1 : ℚ))]),
      ((1/25 : ℚ), .circle ⟨1, true, 29, 17, none⟩ ⟨1, false, 35, 23, none⟩ ⟨1, true, 63, 51, none⟩ [] [(1, (1 : ℚ))] [(1, (1 : ℚ))]),
      ((1/30 : ℚ), .circle ⟨1, true, 29, 17, none⟩ ⟨1, false, 37, 25, none⟩ ⟨1, true, 65, 53, none⟩ [] [(1, (2 : ℚ))] [(1, (1 : ℚ))]),
      ((7/50 : ℚ), .circle ⟨1, true, 37, 25, none⟩ ⟨1, false, 29, 17, none⟩ ⟨1, true, 65, 53, none⟩ [] [(1, (2 : ℚ))] [(0, (2 : ℚ))]),
      ((41/150 : ℚ), .circle ⟨1, true, 49, 37, none⟩ ⟨1, false, 2, 0, some (false, [(0, (4 : ℚ))])⟩ ⟨1, true, 51, 39, none⟩ [] [] [(0, (3 : ℚ))]),
      ((2/75 : ℚ), .circle ⟨1, true, 49, 37, none⟩ ⟨1, false, 17, 4, none⟩ ⟨1, true, 65, 53, none⟩ [] [(1, (2 : ℚ))] [(0, (3 : ℚ))]),
      ((1/75 : ℚ), .circle ⟨1, true, 49, 37, none⟩ ⟨1, false, 31, 19, none⟩ ⟨1, true, 79, 67, none⟩ [] [] [(0, (3 : ℚ))]),
      ((17/30 : ℚ), .dom 0),
      ((2 : ℚ), .zpre 8 []),
      ((1 : ℚ), .birth 8 [(0, (3/2 : ℚ))]),
      ((44/75 : ℚ), .birth 9 [(0, (1 : ℚ))]),
      ((44/75 : ℚ), .birth 10 [(0, (1/2 : ℚ))]),
      ((44/75 : ℚ), .birth 11 []),
      ((-53/150 : ℚ), .cond 55 []),
      ((-53/150 : ℚ), .cond 56 [(0, (1/2 : ℚ))]),
      ((-31/75 : ℚ), .cond 57 [(0, (1 : ℚ))]),
      ((-31/75 : ℚ), .cond 58 [(0, (9/2 : ℚ))]),
      ((6/25 : ℚ), .cond 61 [(0, (6 : ℚ))]),
      ((6/25 : ℚ), .cond 62 [(0, (9/2 : ℚ))]),
      ((1/5 : ℚ), .cond 63 [(0, (3 : ℚ))]),
      ((1/5 : ℚ), .cond 64 [(0, (7/2 : ℚ))]),
      ((1/75 : ℚ), .stail 67 []),
      ((1/75 : ℚ), .stail 68 [(0, (1/2 : ℚ))]),
      ((1/75 : ℚ), .stail 69 [(0, (1 : ℚ))]),
      ((1/75 : ℚ), .stail 70 [(0, (9/2 : ℚ))]),
      ((1/75 : ℚ), .stail 71 [(0, (5 : ℚ))]),
      ((1/75 : ℚ), .stail 72 [(0, (11/2 : ℚ))]),
      ((1/75 : ℚ), .stail 73 [(0, (6 : ℚ))]),
      ((1/75 : ℚ), .stail 74 [(0, (9/2 : ℚ))]),
      ((1/75 : ℚ), .stail 75 [(0, (3 : ℚ))]),
      ((1/75 : ℚ), .stail 76 [(0, (7/2 : ℚ))]),
      ((1/75 : ℚ), .stail 77 [(0, (4 : ℚ))]),
      ((1/75 : ℚ), .stail 78 [(0, (5/2 : ℚ))]),
      ((1/5 : ℚ), .sym 2 3 64 65 [(0, (5/2 : ℚ))]),
      ((1/5 : ℚ), .sym 3 4 63 64 [(0, (2 : ℚ))]),
      ((6/25 : ℚ), .sym 4 5 62 63 [(0, (7/2 : ℚ))]),
      ((6/25 : ℚ), .sym 5 6 61 62 [(0, (5 : ℚ))]),
      ((-1/10 : ℚ), .sym 13 17 51 54 [(0, (1 : ℚ))]),
      ((3/50 : ℚ), .sym 19 20 48 49 [(0, (7/2 : ℚ))]),
      ((-1/50 : ℚ), .sym 25 26 42 43 [(1, (1/2 : ℚ))]),
      ((-1/75 : ℚ), .sym 29 30 38 39 [(0, (3/2 : ℚ))])] }
theorem a59upt0_000_ok : a59upt0_000.ok = true :=
  CJfamg.ScalarFast.ok_of _ (by decide +kernel)

/-- `upper_physical/02_02_n3_19_100_1_5.json` -/
def a59upt0_001 : PCert :=
  { d := (59/140 : ℚ),
    dom := [⟨(-19/100 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(1/5 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩],
    pts := [⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(33/140 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(59/70 : ℚ), (0 : ℚ), (-4 : ℚ), (0 : ℚ)⟩, ⟨(103/280 : ℚ), (0 : ℚ), (-3/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(-37/140 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(59/420 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(11/70 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(33/140 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(59/70 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ)⟩, ⟨(103/280 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(-37/140 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(33/140 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(11/70 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (9/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(33/140 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(59/70 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(103/280 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(-37/140 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(33/140 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(11/70 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (11/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(33/140 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(59/70 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(103/280 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(-37/140 : ℚ), (0 : ℚ), (5 : ℚ), (0 : ℚ)⟩, ⟨(33/140 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(11/70 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (13/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(177/280 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(59/70 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(103/280 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (9/2 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(-37/140 : ℚ), (0 : ℚ), (6 : ℚ), (0 : ℚ)⟩, ⟨(33/140 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(11/70 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (15/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (5 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(177/280 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(59/70 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(103/280 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (11/2 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (9/2 : ℚ), (0 : ℚ)⟩, ⟨(-37/140 : ℚ), (0 : ℚ), (7 : ℚ), (0 : ℚ)⟩, ⟨(33/140 : ℚ), (0 : ℚ), (9/2 : ℚ), (0 : ℚ)⟩, ⟨(11/70 : ℚ), (0 : ℚ), (5 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (17/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (6 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩],
    ord := [[(1, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (3 : ℚ))], [(0, (5/2 : ℚ))], [(0, (2 : ℚ))], [(1, (1 : ℚ))], [(0, (5/2 : ℚ))], [(1, (2 : ℚ))], [], [(0, (7/2 : ℚ))], [(1, (5/2 : ℚ))], [(1, (5/4 : ℚ))], [(0, (1/4 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (3 : ℚ))], [(0, (5/2 : ℚ))], [(0, (2 : ℚ))], [(1, (1 : ℚ))], [(0, (5/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (7/2 : ℚ))], [(1, (5/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1 : ℚ))], [(1, (3 : ℚ))], [(0, (5/2 : ℚ))], [(0, (2 : ℚ))], [(1, (1 : ℚ))], [(0, (5/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (7/2 : ℚ))], [(1, (5/2 : ℚ))], [(1, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (3 : ℚ))], [(0, (5/2 : ℚ))], [(0, (2 : ℚ))], [(1, (1 : ℚ))], [(0, (5/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (7/2 : ℚ))], [(1, (5/2 : ℚ))], [(1, (5/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (2 : ℚ))], [(1, (1 : ℚ))], [(0, (5/2 : ℚ))], [(0, (2 : ℚ))], [(1, (1 : ℚ))], [(0, (5/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (7/2 : ℚ))], [(1, (5/2 : ℚ))], [(1, (5/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (2 : ℚ))], [(1, (1 : ℚ))], [(0, (5/2 : ℚ))], [(0, (2 : ℚ))], [(1, (1 : ℚ))], [(0, (5/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (7/2 : ℚ))], [(1, (5/2 : ℚ))], [(1, (5/2 : ℚ))], [(1, (5/2 : ℚ))]],
    iA := 0, iT := 12, iD := 27, last := false, n := 0, iY := 0, iSL := 0, density := 0, bound := (10193/51800 : ℚ), zp := some ⟨(59/420 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩,
    rows := [
      ((1 : ℚ), .incl 0),
      ((1 : ℚ), .incl 1),
      ((17/37 : ℚ), .nonneg false 2),
      ((1 : ℚ), .incl 2),
      ((17/37 : ℚ), .nonneg false 3),
      ((1 : ℚ), .incl 3),
      ((17/37 : ℚ), .nonneg false 4),
      ((1 : ℚ), .incl 4),
      ((17/37 : ℚ), .nonneg false 5),
      ((1 : ℚ), .incl 5),
      ((17/37 : ℚ), .nonneg false 6),
      ((1 : ℚ), .incl 6),
      ((17/37 : ℚ), .nonneg false 7),
      ((1 : ℚ), .incl 7),
      ((19/37 : ℚ), .nonneg false 8),
      ((1 : ℚ), .incl 8),
      ((38/185 : ℚ), .nonneg false 11),
      ((38/185 : ℚ), .incl 12),
      ((18/185 : ℚ), .box true 13),
      ((21/37 : ℚ), .incl 14),
      ((15/74 : ℚ), .incl 15),
      ((15/74 : ℚ), .incl 16),
      ((2/37 : ℚ), .incl 17),
      ((2/37 : ℚ), .incl 18),
      ((2/37 : ℚ), .incl 19),
      ((2/37 : ℚ), .incl 20),
      ((2/37 : ℚ), .box true 26),
      ((2/37 : ℚ), .nonneg true 32),
      ((2/37 : ℚ), .box true 38),
      ((23/74 : ℚ), .box true 41),
      ((11/74 : ℚ), .nonneg false 41),
      ((11/74 : ℚ), .incl 42),
      ((11/74 : ℚ), .incl 43),
      ((11/74 : ℚ), .incl 44),
      ((11/74 : ℚ), .incl 45),
      ((11/74 : ℚ), .incl 46),
      ((38/185 : ℚ), .box true 49),
      ((23/370 : ℚ), .nonneg false 53),
      ((4/37 : ℚ), .refl true 35 41 23 29 [(0, (1 : ℚ))]),
      ((21/74 : ℚ), .dil 2 false 14 15 27 29),
      ((13/74 : ℚ), .dil 2 true 14 15 27 29),
      ((1/37 : ℚ), .dil 2 true 25 26 49 51),
      ((33/185 : ℚ), .dil 4 true 12 13 49 51),
      ((6/37 : ℚ), .orefl 0 2 false true false true 9 10 42 47 [(1, (3/2 : ℚ))] [(0, (3 : ℚ))]),
      ((2/37 : ℚ), .orefl 0 3 false true false true 9 10 32 38 [(1, (3/2 : ℚ))] [(0, (2 : ℚ))]),
      ((13/74 : ℚ), .orefl 0 1 false true false true 10 17 47 53 [] []),
      ((39/370 : ℚ), .orefl 0 1 false true false true 10 23 41 53 [] []),
      ((38/185 : ℚ), .orefl 0 1 false true false true 11 13 50 53 [(1, (5/4 : ℚ))] [(0, (7/2 : ℚ))]),
      ((2/37 : ℚ), .orefl 0 1 false true false true 12 15 47 51 [(1, (2 : ℚ))] []),
      ((33/185 : ℚ), .orefl 0 1 false true false true 12 23 41 51 [] []),
      ((38/185 : ℚ), .orefl 0 4 false true true false 13 14 10 12 [] []),
      ((13/74 : ℚ), .circle ⟨1, false, 15, 2, none⟩ ⟨1, false, 27, 15, none⟩ ⟨1, false, 41, 29, none⟩ [] [(0, (1 : ℚ))] []),
      ((1/37 : ℚ), .circle ⟨1, false, 27, 15, none⟩ ⟨1, false, 27, 15, none⟩ ⟨1, false, 53, 41, none⟩ [] [] []),
      ((2/37 : ℚ), .circle ⟨1, true, 25, 12, none⟩ ⟨1, false, 15, 2, none⟩ ⟨1, true, 39, 27, none⟩ [] [] [(0, (1 : ℚ))]),
      ((13/74 : ℚ), .circle ⟨1, true, 27, 15, none⟩ ⟨1, false, 15, 2, none⟩ ⟨1, true, 41, 29, none⟩ [] [(0, (2 : ℚ))] [(1, (1 : ℚ))]),
      ((2/37 : ℚ), .circle ⟨1, true, 27, 15, none⟩ ⟨1, false, 21, 8, none⟩ ⟨1, true, 47, 35, none⟩ [] [(1, (2 : ℚ))] [(1, (1 : ℚ))]),
      ((18/37 : ℚ), .circle ⟨1, true, 27, 15, none⟩ ⟨1, false, 27, 15, none⟩ ⟨1, true, 53, 41, none⟩ [] [(0, (1 : ℚ))] [(1, (1 : ℚ))]),
      ((13/74 : ℚ), .circle ⟨1, true, 29, 17, none⟩ ⟨1, false, 47, 35, none⟩ ⟨1, true, 75, 63, none⟩ [] [] [(1, (3 : ℚ))]),
      ((2/37 : ℚ), .circle ⟨1, true, 33, 21, none⟩ ⟨1, false, 15, 2, none⟩ ⟨1, true, 47, 35, none⟩ [] [(1, (2 : ℚ))] [(0, (3 : ℚ))]),
      ((13/74 : ℚ), .circle ⟨1, true, 41, 29, none⟩ ⟨1, false, 35, 23, none⟩ ⟨1, true, 75, 63, none⟩ [] [] [(1, (2 : ℚ))]),
      ((2 : ℚ), .zpre 9 []),
      ((1 : ℚ), .birth 9 [(0, (1 : ℚ))]),
      ((1 : ℚ), .birth 10 [(1, (5/2 : ℚ))]),
      ((1 : ℚ), .birth 11 []),
      ((1/37 : ℚ), .cond 51 []),
      ((1/37 : ℚ), .cond 52 [(0, (2 : ℚ))]),
      ((23/370 : ℚ), .cond 53 [(0, (1 : ℚ))]),
      ((13/37 : ℚ), .stail 63 []),
      ((13/37 : ℚ), .stail 64 [(0, (2 : ℚ))]),
      ((13/37 : ℚ), .stail 65 [(0, (1 : ℚ))]),
      ((13/37 : ℚ), .stail 66 [(0, (7/2 : ℚ))]),
      ((13/37 : ℚ), .stail 67 [(0, (11/2 : ℚ))]),
      ((13/37 : ℚ), .stail 68 [(0, (9/2 : ℚ))]),
      ((13/37 : ℚ), .stail 69 [(0, (7 : ℚ))]),
      ((13/37 : ℚ), .stail 70 [(0, (9/2 : ℚ))]),
      ((13/37 : ℚ), .stail 71 [(0, (5 : ℚ))]),
      ((13/37 : ℚ), .stail 72 [(0, (17/2 : ℚ))]),
      ((13/37 : ℚ), .stail 73 [(0, (6 : ℚ))]),
      ((13/37 : ℚ), .stail 74 [(0, (7/2 : ℚ))]),
      ((-1/37 : ℚ), .sym 12 17 47 51 [(0, (3 : ℚ))])] }
theorem a59upt0_001_ok : a59upt0_001.ok = true :=
  CJfamg.ScalarFast.ok_of _ (by decide +kernel)

def a59upt0_all : List PCert := [a59upt0_000, a59upt0_001]
theorem a59upt0_all_ok : ∀ c ∈ a59upt0_all, c.ok = true := by
  intro c hc
  simp only [a59upt0_all, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact a59upt0_000_ok
  · exact a59upt0_001_ok

end Leanify.ScalarR4.Data
end

section
-- from `Leanify.ScalarR4.Data.A59UPT1`
set_option maxRecDepth 100000
set_option linter.style.longLine false

namespace Leanify.ScalarR4.Data
open Leanify.ScalarR4

/-- `upper_physical/03_03_n3_11_50_6_25.json` -/
def a59upt1_000 : PCert :=
  { d := (59/140 : ℚ),
    dom := [⟨(-11/50 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(6/25 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩],
    pts := [⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(177/280 : ℚ), (0 : ℚ), (-5/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-4 : ℚ), (0 : ℚ)⟩, ⟨(221/280 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ)⟩, ⟨(81/140 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(59/420 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(11/70 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(177/280 : ℚ), (0 : ℚ), (-3/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ)⟩, ⟨(221/280 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(81/140 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(103/280 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(177/280 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(221/280 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(81/140 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(199/280 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(59/70 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(177/280 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(177/280 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(221/280 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(81/140 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(199/280 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(59/70 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(177/280 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(177/280 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(221/280 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(81/140 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(199/280 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(59/70 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(177/280 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (5 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (9/2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(177/280 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩],
    ord := [[(1, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(1, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (2 : ℚ))], [], [(1, (1/2 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1 : ℚ))], [(1, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(1, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1/2 : ℚ))], [(0, (1 : ℚ))], [(1, (1/2 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(1, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1/2 : ℚ))], [(1, (1/2 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(1, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1/2 : ℚ))], [(1, (1/2 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(1, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1/2 : ℚ))], [(1, (1/2 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(1, (1/2 : ℚ))], [(1, (3/2 : ℚ))]],
    iA := 0, iT := 12, iD := 22, last := false, n := 0, iY := 0, iSL := 0, density := 0, bound := (1943/10360 : ℚ), zp := some ⟨(59/420 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩,
    rows := [
      ((1 : ℚ), .incl 0),
      ((1 : ℚ), .incl 1),
      ((1 : ℚ), .incl 2),
      ((1 : ℚ), .incl 3),
      ((1 : ℚ), .incl 4),
      ((1 : ℚ), .incl 5),
      ((6/37 : ℚ), .nonneg false 6),
      ((1 : ℚ), .incl 6),
      ((5/37 : ℚ), .nonneg false 11),
      ((11/37 : ℚ), .incl 12),
      ((9/37 : ℚ), .incl 13),
      ((11/37 : ℚ), .incl 16),
      ((11/37 : ℚ), .incl 17),
      ((5/37 : ℚ), .incl 18),
      ((5/37 : ℚ), .incl 19),
      ((5/37 : ℚ), .incl 20),
      ((2/37 : ℚ), .box false 21),
      ((5/37 : ℚ), .nonneg false 22),
      ((5/37 : ℚ), .nonneg true 22),
      ((1/37 : ℚ), .box true 24),
      ((5/37 : ℚ), .nonneg true 27),
      ((6/37 : ℚ), .incl 31),
      ((6/37 : ℚ), .incl 32),
      ((6/37 : ℚ), .incl 33),
      ((11/37 : ℚ), .incl 36),
      ((11/37 : ℚ), .incl 37),
      ((2/37 : ℚ), .box true 42),
      ((9/74 : ℚ), .shift 1 false true 18 22 30 34),
      ((6/37 : ℚ), .refl true 30 31 21 22 [(0, (1/2 : ℚ))]),
      ((1/37 : ℚ), .dil 2 true 12 14 24 28),
      ((15/37 : ℚ), .dil 2 true 21 22 42 44),
      ((5/37 : ℚ), .orefl 0 3 false true false true 7 8 27 30 [(0, (1/2 : ℚ))] []),
      ((3/37 : ℚ), .orefl 0 3 false true false true 7 9 25 30 [] []),
      ((2/37 : ℚ), .orefl 0 1 false true false true 7 13 38 46 [(1, (3/2 : ℚ))] [(0, (2 : ℚ))]),
      ((3/37 : ℚ), .orefl 0 1 false true false true 7 14 38 46 [] [(0, (2 : ℚ))]),
      ((6/37 : ℚ), .orefl 0 1 false true true false 7 21 31 46 [] [(0, (2 : ℚ))]),
      ((13/37 : ℚ), .orefl 0 1 false true false true 8 22 30 44 [] []),
      ((5/37 : ℚ), .orefl 0 1 false true true false 14 18 34 38 [] []),
      ((13/74 : ℚ), .orefl 0 1 false true false true 18 22 30 34 [] []),
      ((6/37 : ℚ), .circle ⟨1, true, 21, 9, none⟩ ⟨1, false, 18, 6, none⟩ ⟨1, true, 40, 28, none⟩ [(1, (1/2 : ℚ))] [(0, (2 : ℚ))] [(1, (1/2 : ℚ))]),
      ((13/37 : ℚ), .circle ⟨1, true, 21, 9, none⟩ ⟨1, false, 21, 9, none⟩ ⟨1, true, 42, 30, none⟩ [] [] [(1, (1/2 : ℚ))]),
      ((5/37 : ℚ), .circle ⟨1, true, 23, 11, none⟩ ⟨1, false, 23, 11, none⟩ ⟨1, true, 46, 34, none⟩ [] [(1, (1 : ℚ))] []),
      ((2/37 : ℚ), .circle ⟨1, true, 25, 13, none⟩ ⟨1, false, 9, 0, some (false, [(0, (3/2 : ℚ))])⟩ ⟨1, true, 34, 22, none⟩ [] [] [(0, (1/2 : ℚ))]),
      ((72/37 : ℚ), .zpre 7 []),
      ((31/37 : ℚ), .birth 7 [(0, (1 : ℚ))]),
      ((33/37 : ℚ), .birth 8 [(0, (3/2 : ℚ))]),
      ((12/37 : ℚ), .birth 9 [(0, (5/4 : ℚ))]),
      ((12/37 : ℚ), .birth 10 [(0, (1 : ℚ))]),
      ((7/37 : ℚ), .birth 11 []),
      ((-6/37 : ℚ), .cond 40 []),
      ((-6/37 : ℚ), .cond 41 [(0, (1 : ℚ))]),
      ((-6/37 : ℚ), .cond 42 [(0, (2 : ℚ))]),
      ((-4/37 : ℚ), .cond 43 [(0, (3/2 : ℚ))]),
      ((-6/37 : ℚ), .cond 44 [(0, (1 : ℚ))]),
      ((-6/37 : ℚ), .cond 45 [(0, (2 : ℚ))]),
      ((2/37 : ℚ), .sym 8 9 43 44 [(0, (1/2 : ℚ))]),
      ((6/37 : ℚ), .sym 12 14 38 40 [(0, (1 : ℚ))]),
      ((11/37 : ℚ), .sym 16 17 35 36 [(0, (2 : ℚ))]),
      ((11/37 : ℚ), .sym 17 18 34 35 [(0, (1 : ℚ))])] }
theorem a59upt1_000_ok : a59upt1_000.ok = true :=
  CJfamg.ScalarFast.ok_of _ (by decide +kernel)

/-- `upper_physical/04_04_n3_6_25_13_50.json` -/
def a59upt1_001 : PCert :=
  { d := (59/140 : ℚ),
    dom := [⟨(-6/25 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(13/50 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩],
    pts := [⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(221/280 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ)⟩, ⟨(129/140 : ℚ), (0 : ℚ), (-7/2 : ℚ), (0 : ℚ)⟩, ⟨(81/140 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(199/280 : ℚ), (0 : ℚ), (-5/2 : ℚ), (0 : ℚ)⟩, ⟨(59/70 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ)⟩, ⟨(103/280 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(59/420 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(11/70 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ)⟩, ⟨(11/140 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(-37/140 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(221/280 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(129/140 : ℚ), (0 : ℚ), (-5/2 : ℚ), (0 : ℚ)⟩, ⟨(81/140 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(199/280 : ℚ), (0 : ℚ), (-3/2 : ℚ), (0 : ℚ)⟩, ⟨(59/70 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(103/280 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(177/280 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(11/70 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(11/140 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(-37/140 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(221/280 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(129/140 : ℚ), (0 : ℚ), (-3/2 : ℚ), (0 : ℚ)⟩, ⟨(81/140 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(199/280 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(59/70 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(103/280 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(11/70 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(11/140 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(243/280 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(107/140 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(221/280 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(129/140 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(81/140 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(199/280 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(59/70 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(103/280 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(11/70 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(11/140 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(243/280 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(107/140 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(221/280 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(129/140 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(81/140 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(199/280 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(59/70 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(103/280 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(11/70 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(11/140 : ℚ), (0 : ℚ), (9/2 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(243/280 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩],
    ord := [[(1, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(1, (1/2 : ℚ))], [(0, (3/2 : ℚ))], [(1, (1/2 : ℚ))], [(1, (1/2 : ℚ))], [(0, (2 : ℚ))], [(0, (1 : ℚ))], [], [], [(1, (1/2 : ℚ))], [(1, (1/2 : ℚ))], [(0, (3/4 : ℚ))], [(0, (3/4 : ℚ))], [(1, (1/2 : ℚ))], [(0, (2 : ℚ))], [(1, (1 : ℚ))], [(1, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(1, (1/2 : ℚ))], [(0, (3/2 : ℚ))], [(1, (1/2 : ℚ))], [(1, (1/2 : ℚ))], [(0, (2 : ℚ))], [(1, (1/2 : ℚ))], [(1, (1/2 : ℚ))], [(0, (2 : ℚ))], [(1, (1/2 : ℚ))], [(1, (1/2 : ℚ))], [(0, (3/2 : ℚ))], [(1, (1/2 : ℚ))], [(0, (2 : ℚ))], [(1, (1 : ℚ))], [(1, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(1, (1/2 : ℚ))], [(0, (3/2 : ℚ))], [(1, (1/2 : ℚ))], [(1, (1/2 : ℚ))], [(0, (2 : ℚ))], [(0, (1 : ℚ))], [], [(1, (1/2 : ℚ))], [(1, (1/2 : ℚ))], [(0, (3/2 : ℚ))], [(1, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(1, (1/2 : ℚ))], [(0, (1 : ℚ))], [], [(1, (1/2 : ℚ))], [(0, (3/2 : ℚ))], [(1, (1/2 : ℚ))], [(1, (1/2 : ℚ))], [(0, (2 : ℚ))], [(0, (1 : ℚ))], [], [(1, (1/2 : ℚ))], [(1, (1/2 : ℚ))], [(0, (3/2 : ℚ))], [(1, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(1, (1/2 : ℚ))], [(0, (1 : ℚ))], [], [(1, (1/2 : ℚ))], [(0, (3/2 : ℚ))], [(1, (1/2 : ℚ))], [(1, (1/2 : ℚ))], [(0, (2 : ℚ))], [(0, (1 : ℚ))], [], [(1, (1/2 : ℚ))], [(1, (1/2 : ℚ))], [(0, (3/2 : ℚ))], [(1, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(1, (1/2 : ℚ))]],
    iA := 0, iT := 17, iD := 29, last := false, n := 0, iY := 0, iSL := 0, density := 0, bound := (751/3990 : ℚ), zp := some ⟨(59/420 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩,
    rows := [
      ((101/95 : ℚ), .incl 0),
      ((1 : ℚ), .incl 1),
      ((18/19 : ℚ), .incl 2),
      ((18/19 : ℚ), .incl 3),
      ((1 : ℚ), .incl 4),
      ((1 : ℚ), .incl 5),
      ((1 : ℚ), .incl 6),
      ((6/95 : ℚ), .nonneg false 7),
      ((1 : ℚ), .incl 7),
      ((6/95 : ℚ), .nonneg false 8),
      ((1 : ℚ), .incl 8),
      ((32/285 : ℚ), .nonneg false 12),
      ((32/285 : ℚ), .nonneg false 13),
      ((32/285 : ℚ), .nonneg false 14),
      ((10/57 : ℚ), .nonneg false 15),
      ((10/57 : ℚ), .nonneg false 16),
      ((32/285 : ℚ), .incl 17),
      ((13/57 : ℚ), .incl 18),
      ((13/57 : ℚ), .incl 19),
      ((13/57 : ℚ), .incl 20),
      ((4/855 : ℚ), .nonneg false 21),
      ((13/57 : ℚ), .incl 21),
      ((4/855 : ℚ), .nonneg false 22),
      ((13/57 : ℚ), .incl 22),
      ((16/57 : ℚ), .incl 23),
      ((62/285 : ℚ), .incl 24),
      ((62/285 : ℚ), .incl 25),
      ((62/285 : ℚ), .incl 26),
      ((199/855 : ℚ), .box true 27),
      ((17/45 : ℚ), .box false 28),
      ((6/95 : ℚ), .nonneg false 29),
      ((1/19 : ℚ), .box true 33),
      ((6/95 : ℚ), .box true 35),
      ((2/19 : ℚ), .nonneg false 47),
      ((11/95 : ℚ), .incl 47),
      ((33/95 : ℚ), .box true 64),
      ((33/95 : ℚ), .box true 71),
      ((6/95 : ℚ), .refl true 48 50 15 17 []),
      ((8/57 : ℚ), .dil 2 true 28 29 52 54),
      ((1/19 : ℚ), .orefl 0 3 false true false true 9 10 34 37 [(1, (3/2 : ℚ))] []),
      ((6/95 : ℚ), .orefl 0 4 false true false true 9 10 24 30 [] [(0, (3/2 : ℚ))]),
      ((2/19 : ℚ), .orefl 0 3 false true false true 9 11 34 37 [] []),
      ((29/285 : ℚ), .orefl 0 1 false true false true 10 19 46 54 [] []),
      ((41/855 : ℚ), .orefl 0 2 false true false true 11 12 42 44 [] []),
      ((92/285 : ℚ), .orefl 0 1 false true true false 14 18 47 51 [] []),
      ((62/285 : ℚ), .orefl 0 1 false true false true 18 27 39 47 [] []),
      ((29/285 : ℚ), .orefl 0 1 false true true false 19 21 44 46 [] []),
      ((4/855 : ℚ), .orefl 0 1 false true false true 21 29 37 44 [] []),
      ((29/285 : ℚ), .orefl 0 1 false true true false 21 29 37 44 [] []),
      ((41/855 : ℚ), .orefl 0 1 false true false true 23 28 38 42 [] []),
      ((47/285 : ℚ), .circle ⟨1, false, 28, 11, none⟩ ⟨1, false, 28, 11, none⟩ ⟨1, false, 52, 37, none⟩ [] [(1, (1 : ℚ))] []),
      ((13/855 : ℚ), .circle ⟨1, true, 27, 10, none⟩ ⟨1, false, 29, 12, none⟩ ⟨1, true, 52, 37, none⟩ [] [] []),
      ((41/855 : ℚ), .circle ⟨1, true, 28, 11, none⟩ ⟨1, false, 29, 12, none⟩ ⟨1, true, 53, 38, none⟩ [] [(0, (1/2 : ℚ))] [(1, (1/2 : ℚ))]),
      ((1/19 : ℚ), .circle ⟨1, true, 29, 12, none⟩ ⟨1, false, 12, 0, some (false, [(0, (2 : ℚ))])⟩ ⟨1, true, 39, 23, none⟩ [] [(0, (2 : ℚ))] [(1, (1 : ℚ))]),
      ((6/95 : ℚ), .circle ⟨1, true, 29, 12, none⟩ ⟨1, false, 24, 7, none⟩ ⟨1, true, 50, 35, none⟩ [] [(0, (1 : ℚ))] [(1, (1 : ℚ))]),
      ((77/285 : ℚ), .circle ⟨1, true, 29, 12, none⟩ ⟨1, false, 29, 12, none⟩ ⟨1, true, 54, 39, none⟩ [] [(0, (1 : ℚ))] [(1, (1 : ℚ))]),
      ((6/95 : ℚ), .circle ⟨1, true, 29, 12, none⟩ ⟨1, false, 51, 36, none⟩ ⟨1, true, 77, 62, none⟩ [(0, (2 : ℚ))] [(1, (1/2 : ℚ))] [(1, (1 : ℚ))]),
      ((1/19 : ℚ), .circle ⟨1, true, 33, 17, none⟩ ⟨1, false, 29, 12, none⟩ ⟨1, true, 59, 44, none⟩ [] [(1, (1 : ℚ))] [(0, (1 : ℚ))]),
      ((2/19 : ℚ), .circle ⟨1, true, 34, 18, none⟩ ⟨1, false, 11, 0, some (false, [(0, (3/2 : ℚ))])⟩ ⟨1, true, 44, 29, none⟩ [] [] [(0, (1/2 : ℚ))]),
      ((22/95 : ℚ), .circle ⟨1, true, 52, 37, none⟩ ⟨1, false, 29, 12, none⟩ ⟨1, true, 78, 63, none⟩ [] [] []),
      ((1/19 : ℚ), .circle ⟨1, true, 63, 48, none⟩ ⟨1, false, 11, 0, some (false, [(0, (3/2 : ℚ))])⟩ ⟨1, true, 76, 61, none⟩ [(0, (9/2 : ℚ))] [(1, (3 : ℚ))] [(1, (1 : ℚ))]),
      ((34/19 : ℚ), .zpre 9 []),
      ((1 : ℚ), .birth 9 [(0, (1 : ℚ))]),
      ((1106/855 : ℚ), .birth 10 [(0, (3/2 : ℚ))]),
      ((1106/855 : ℚ), .birth 11 [(0, (2 : ℚ))]),
      ((139/285 : ℚ), .birth 12 [(0, (5/4 : ℚ))]),
      ((139/285 : ℚ), .birth 13 [(0, (1/2 : ℚ))]),
      ((47/285 : ℚ), .birth 14 [(0, (1 : ℚ))]),
      ((47/285 : ℚ), .birth 15 [(1, (1 : ℚ))]),
      ((47/285 : ℚ), .birth 16 []),
      ((-21/95 : ℚ), .cond 48 []),
      ((-21/95 : ℚ), .cond 49 [(0, (1 : ℚ))]),
      ((-21/95 : ℚ), .cond 50 [(0, (1 : ℚ))]),
      ((47/285 : ℚ), .cond 51 [(0, (1/2 : ℚ))]),
      ((61/171 : ℚ), .cond 52 [(0, (2 : ℚ))]),
      ((88/285 : ℚ), .cond 53 [(0, (3/2 : ℚ))]),
      ((-1/19 : ℚ), .cond 59 [(0, (3 : ℚ))]),
      ((-1/19 : ℚ), .cond 60 [(0, (9/2 : ℚ))]),
      ((6/95 : ℚ), .cond 62 [(0, (3/2 : ℚ))]),
      ((33/95 : ℚ), .stail 63 []),
      ((33/95 : ℚ), .stail 65 [(0, (1 : ℚ))]),
      ((33/95 : ℚ), .stail 66 [(0, (1/2 : ℚ))]),
      ((33/95 : ℚ), .stail 67 [(0, (2 : ℚ))]),
      ((33/95 : ℚ), .stail 68 [(0, (3/2 : ℚ))]),
      ((33/95 : ℚ), .stail 69 [(0, (1 : ℚ))]),
      ((33/95 : ℚ), .stail 70 [(0, (3 : ℚ))]),
      ((33/95 : ℚ), .stail 72 [(0, (4 : ℚ))]),
      ((33/95 : ℚ), .stail 73 [(0, (7/2 : ℚ))]),
      ((33/95 : ℚ), .stail 74 [(0, (3 : ℚ))]),
      ((33/95 : ℚ), .stail 75 [(0, (9/2 : ℚ))]),
      ((28/95 : ℚ), .stail 76 [(0, (4 : ℚ))]),
      ((22/95 : ℚ), .stail 77 [(0, (3/2 : ℚ))]),
      ((6/95 : ℚ), .sym 0 1 62 63 [(0, (1/2 : ℚ))]),
      ((-1/19 : ℚ), .sym 2 3 60 61 [(0, (7/2 : ℚ))]),
      ((-1/19 : ℚ), .sym 3 4 59 60 [(0, (2 : ℚ))]),
      ((88/285 : ℚ), .sym 10 11 53 54 [(0, (1/2 : ℚ))]),
      ((61/171 : ℚ), .sym 11 12 52 53 [(0, (1 : ℚ))]),
      ((-29/285 : ℚ), .sym 18 19 46 47 [(0, (2 : ℚ))]),
      ((6/95 : ℚ), .sym 29 30 36 37 [(1, (3/2 : ℚ))])] }
theorem a59upt1_001_ok : a59upt1_001.ok = true :=
  CJfamg.ScalarFast.ok_of _ (by decide +kernel)

def a59upt1_all : List PCert := [a59upt1_000, a59upt1_001]
theorem a59upt1_all_ok : ∀ c ∈ a59upt1_all, c.ok = true := by
  intro c hc
  simp only [a59upt1_all, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact a59upt1_000_ok
  · exact a59upt1_001_ok

end Leanify.ScalarR4.Data
end

section
-- from `Leanify.ScalarR4.Data.A59UPT3`
set_option maxRecDepth 100000
set_option linter.style.longLine false

namespace Leanify.ScalarR4.Data
open Leanify.ScalarR4

/-- `upper_physical/07_07_n2_59_280_11_50.json` -/
def a59upt3_000 : PCert :=
  { d := (59/140 : ℚ),
    dom := [⟨(-59/280 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(11/50 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩],
    pts := [⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(33/140 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(-37/140 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(11/140 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(177/280 : ℚ), (0 : ℚ), (-5/2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (-3/2 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(33/140 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(59/420 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (2/3 : ℚ), (0 : ℚ)⟩, ⟨(103/280 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(11/70 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(-37/140 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(11/140 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(33/140 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(-37/140 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(11/140 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(177/280 : ℚ), (0 : ℚ), (-3/2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ)⟩, ⟨(221/280 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(81/140 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(103/280 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(11/70 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(199/280 : ℚ), (0 : ℚ), (-3/2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(59/70 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(177/280 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(33/140 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (9/2 : ℚ), (0 : ℚ)⟩, ⟨(-37/140 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(11/140 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(177/280 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(221/280 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(81/140 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(103/280 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(11/70 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(-37/140 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(59/70 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(177/280 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(33/140 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (11/2 : ℚ), (0 : ℚ)⟩, ⟨(-37/140 : ℚ), (0 : ℚ), (9/2 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(11/140 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(177/280 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(221/280 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(81/140 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(103/280 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(11/70 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(-37/140 : ℚ), (0 : ℚ), (5 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(59/70 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(177/280 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(33/140 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (13/2 : ℚ), (0 : ℚ)⟩, ⟨(-37/140 : ℚ), (0 : ℚ), (11/2 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(11/140 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(177/280 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (9/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(221/280 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(81/140 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(103/280 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(11/70 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(-37/140 : ℚ), (0 : ℚ), (6 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(59/70 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(177/280 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (5 : ℚ), (0 : ℚ)⟩, ⟨(33/140 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (9/2 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (15/2 : ℚ), (0 : ℚ)⟩, ⟨(-37/140 : ℚ), (0 : ℚ), (13/2 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(11/140 : ℚ), (0 : ℚ), (5 : ℚ), (0 : ℚ)⟩, ⟨(177/280 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (9/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (11/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩],
    ord := [[(1, (1 : ℚ))], [(0, (1/2 : ℚ))], [(0, (3 : ℚ))], [(1, (1 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1/2 : ℚ))], [], [(0, (2/3 : ℚ))], [(1, (5/3 : ℚ))], [(0, (1 : ℚ))], [(0, (2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1 : ℚ))], [(1, (3/4 : ℚ))], [(1, (3/4 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1/2 : ℚ))], [(0, (3 : ℚ))], [(1, (1 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (9/2 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1/2 : ℚ))], [(0, (3 : ℚ))], [(1, (1 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (9/2 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (2 : ℚ))], [(1, (5/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1/2 : ℚ))], [(0, (3 : ℚ))], [(1, (1 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (9/2 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (2 : ℚ))], [(1, (5/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1/2 : ℚ))], [(0, (3 : ℚ))], [(1, (1 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (9/2 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (2 : ℚ))], [(1, (5/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1/2 : ℚ))], [(0, (3 : ℚ))], [(1, (1 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (9/2 : ℚ))]],
    iA := 0, iT := 23, iD := 44, last := false, n := 0, iY := 0, iSL := 0, density := 0, bound := (471/2650 : ℚ), zp := some ⟨(59/420 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩,
    rows := [
      ((74/265 : ℚ), .nonneg false 0),
      ((1 : ℚ), .incl 0),
      ((11/530 : ℚ), .nonneg false 1),
      ((1 : ℚ), .incl 1),
      ((11/530 : ℚ), .nonneg false 2),
      ((1 : ℚ), .incl 2),
      ((11/530 : ℚ), .nonneg false 3),
      ((1 : ℚ), .incl 3),
      ((11/530 : ℚ), .nonneg false 4),
      ((1 : ℚ), .incl 4),
      ((11/530 : ℚ), .nonneg false 5),
      ((1 : ℚ), .incl 5),
      ((1 : ℚ), .incl 6),
      ((1 : ℚ), .incl 7),
      ((8/265 : ℚ), .nonneg false 8),
      ((1 : ℚ), .incl 8),
      ((27/265 : ℚ), .nonneg false 9),
      ((1 : ℚ), .incl 9),
      ((27/265 : ℚ), .nonneg false 10),
      ((1 : ℚ), .incl 10),
      ((27/265 : ℚ), .nonneg false 11),
      ((1 : ℚ), .incl 11),
      ((27/265 : ℚ), .nonneg false 12),
      ((1 : ℚ), .incl 12),
      ((54/265 : ℚ), .box false 14),
      ((28/265 : ℚ), .box false 17),
      ((117/530 : ℚ), .nonneg false 22),
      ((82/265 : ℚ), .incl 23),
      ((82/265 : ℚ), .incl 24),
      ((82/265 : ℚ), .incl 25),
      ((82/265 : ℚ), .incl 26),
      ((82/265 : ℚ), .incl 27),
      ((82/265 : ℚ), .incl 28),
      ((82/265 : ℚ), .incl 29),
      ((82/265 : ℚ), .incl 30),
      ((74/265 : ℚ), .incl 31),
      ((11/53 : ℚ), .incl 32),
      ((11/53 : ℚ), .incl 33),
      ((137/530 : ℚ), .incl 34),
      ((59/530 : ℚ), .incl 39),
      ((59/530 : ℚ), .incl 40),
      ((117/530 : ℚ), .nonneg false 44),
      ((17/265 : ℚ), .nonneg true 59),
      ((13/530 : ℚ), .incl 60),
      ((9/106 : ℚ), .box true 65),
      ((137/530 : ℚ), .incl 66),
      ((79/530 : ℚ), .box true 87),
      ((5/106 : ℚ), .shift 1 false true 15 16 37 38),
      ((27/530 : ℚ), .shift 1 false false 21 22 44 45),
      ((27/530 : ℚ), .shift 1 true true 33 34 56 57),
      ((47/530 : ℚ), .shift 1 true true 37 38 60 61),
      ((39/265 : ℚ), .shift 1 false false 38 41 61 63),
      ((41/265 : ℚ), .shift 1 false true 38 41 61 63),
      ((23/530 : ℚ), .shift 1 true true 41 42 63 64),
      ((44/265 : ℚ), .shift 1 true true 42 43 64 65),
      ((11/265 : ℚ), .shift 1 false true 64 65 86 87),
      ((13/106 : ℚ), .refl true 39 42 61 63 [(0, (2 : ℚ))]),
      ((9/530 : ℚ), .refl true 67 68 34 35 [(1, (3 : ℚ))]),
      ((1/53 : ℚ), .dil 2 false 19 20 38 40),
      ((1/53 : ℚ), .dil 2 false 20 21 40 42),
      ((19/530 : ℚ), .dil 2 true 32 33 66 68),
      ((9/265 : ℚ), .dil 2 true 41 44 81 86),
      ((63/530 : ℚ), .dil 3 false 13 14 44 46),
      ((27/530 : ℚ), .orefl 0 3 false true false true 13 15 56 59 [(0, (1/2 : ℚ))] []),
      ((19/265 : ℚ), .orefl 0 3 false true false true 13 16 53 59 [(0, (1/2 : ℚ))] []),
      ((19/265 : ℚ), .orefl 0 2 false true false true 13 21 61 75 [] [(0, (1/2 : ℚ))]),
      ((27/530 : ℚ), .orefl 0 3 false true false true 14 15 56 57 [(0, (1/2 : ℚ))] []),
      ((49/106 : ℚ), .orefl 0 1 false true false true 15 35 67 87 [] []),
      ((9/265 : ℚ), .orefl 0 1 false true true false 15 44 59 87 [] []),
      ((13/106 : ℚ), .orefl 0 1 false true false true 16 39 63 86 [] []),
      ((1/53 : ℚ), .orefl 0 2 false true false true 18 19 64 66 [] []),
      ((4/265 : ℚ), .orefl 0 2 false true true false 31 33 34 38 [] []),
      ((1/53 : ℚ), .orefl 0 1 false true false true 34 42 61 68 [] []),
      ((11/265 : ℚ), .orefl 0 1 false true true false 35 37 65 67 [] []),
      ((23/106 : ℚ), .orefl 0 1 false true true false 35 38 64 67 [] []),
      ((117/530 : ℚ), .orefl 0 1 false true false true 35 44 59 67 [] []),
      ((13/530 : ℚ), .orefl 0 1 false true true false 38 43 60 64 [] []),
      ((28/265 : ℚ), .orefl 0 2 false true true false 43 44 16 17 [] []),
      ((137/530 : ℚ), .circle ⟨1, false, 1, 0, some (false, [(0, (2 : ℚ))])⟩ ⟨1, false, 63, 41, none⟩ ⟨1, false, 66, 44, none⟩ [(0, (1/2 : ℚ))] [(1, (1 : ℚ))] []),
      ((9/265 : ℚ), .circle ⟨1, false, 41, 18, none⟩ ⟨1, false, 41, 18, none⟩ ⟨1, false, 81, 59, none⟩ [] [(1, (1 : ℚ))] []),
      ((8/265 : ℚ), .circle ⟨1, true, 44, 21, none⟩ ⟨1, false, 23, 0, some (false, [])⟩ ⟨1, true, 66, 44, none⟩ [] [] [(1, (1 : ℚ))]),
      ((19/265 : ℚ), .circle ⟨1, true, 44, 21, none⟩ ⟨1, false, 32, 9, none⟩ ⟨1, true, 75, 53, none⟩ [] [(0, (1/2 : ℚ))] [(1, (1 : ℚ))]),
      ((9/265 : ℚ), .circle ⟨1, true, 44, 21, none⟩ ⟨1, false, 38, 16, none⟩ ⟨1, true, 81, 59, none⟩ [] [] [(1, (1 : ℚ))]),
      ((69/530 : ℚ), .circle ⟨1, true, 44, 21, none⟩ ⟨1, false, 44, 21, none⟩ ⟨1, true, 86, 64, none⟩ [] [(0, (1 : ℚ))] [(1, (1 : ℚ))]),
      ((72/265 : ℚ), .circle ⟨1, true, 44, 21, none⟩ ⟨1, false, 45, 22, none⟩ ⟨1, true, 87, 65, none⟩ [] [] [(1, (1 : ℚ))]),
      ((63/530 : ℚ), .circle ⟨1, true, 44, 21, none⟩ ⟨1, false, 46, 23, none⟩ ⟨1, true, 88, 66, none⟩ [] [(1, (1 : ℚ))] [(1, (1 : ℚ))]),
      ((11/530 : ℚ), .circle ⟨1, true, 56, 33, none⟩ ⟨1, false, 6, 0, some (false, [(0, (1 : ℚ))])⟩ ⟨1, true, 65, 43, none⟩ [(1, (5/2 : ℚ))] [(0, (1 : ℚ))] [(0, (3/2 : ℚ))]),
      ((8/265 : ℚ), .circle ⟨1, true, 56, 33, none⟩ ⟨1, false, 31, 8, none⟩ ⟨1, true, 88, 66, none⟩ [] [(1, (1 : ℚ))] [(0, (3/2 : ℚ))]),
      ((522/265 : ℚ), .zpre 13 []),
      ((1 : ℚ), .birth 13 [(0, (1/3 : ℚ))]),
      ((1 : ℚ), .birth 14 [(0, (2 : ℚ))]),
      ((256/265 : ℚ), .birth 15 [(0, (1 : ℚ))]),
      ((256/265 : ℚ), .birth 16 [(1, (1 : ℚ))]),
      ((256/265 : ℚ), .birth 17 [(0, (3/2 : ℚ))]),
      ((256/265 : ℚ), .birth 18 [(0, (1/2 : ℚ))]),
      ((256/265 : ℚ), .birth 19 [(0, (5/4 : ℚ))]),
      ((256/265 : ℚ), .birth 20 [(0, (2 : ℚ))]),
      ((82/265 : ℚ), .birth 21 [(0, (1 : ℚ))]),
      ((82/265 : ℚ), .birth 22 []),
      ((-9/265 : ℚ), .cond 81 [(0, (2 : ℚ))]),
      ((-9/265 : ℚ), .cond 82 [(0, (3 : ℚ))]),
      ((-9/265 : ℚ), .cond 83 [(0, (4 : ℚ))]),
      ((-9/265 : ℚ), .cond 84 [(0, (6 : ℚ))]),
      ((-9/265 : ℚ), .cond 85 [(0, (7/2 : ℚ))]),
      ((-9/265 : ℚ), .cond 86 [(0, (1 : ℚ))]),
      ((-62/265 : ℚ), .sym 38 39 63 64 [(0, (3/2 : ℚ))])] }
theorem a59upt3_000_ok : a59upt3_000.ok = true :=
  CJfamg.ScalarFast.ok_of _ (by decide +kernel)

def a59upt3_all : List PCert := [a59upt3_000]
theorem a59upt3_all_ok : ∀ c ∈ a59upt3_all, c.ok = true := by
  intro c hc
  simp only [a59upt3_all, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl
  · exact a59upt3_000_ok

end Leanify.ScalarR4.Data
end

section
-- from `Leanify.ScalarR4.Data.A59UPCover`
set_option maxRecDepth 100000
set_option linter.style.longLine false

namespace Leanify.ScalarR4.Data
open Leanify.ScalarR4

def a59up_words : List WCert := a59upw0_all
theorem a59up_words_ok : ∀ c ∈ a59up_words, c.ok = true := a59upw0_all_ok
theorem a59up_words_db : certsDB (59/140 : ℚ) (1/5 : ℚ) a59up_words = true := by decide +kernel
def a59up_t0 : List PCert := a59upt0_all ++ a59upt1_all ++ a59upt2_all ++ a59upt3_all
theorem a59up_t0_ok : ∀ c ∈ a59up_t0, c.ok = true := (pall_ok_append (pall_ok_append (pall_ok_append a59upt0_all_ok a59upt1_all_ok) a59upt2_all_ok) a59upt3_all_ok)
theorem a59up_t0_db : a59up_t0.all (tcertDB (59/140 : ℚ) (1/5 : ℚ) false) = true := by decide +kernel
def a59up_t1 : List PCert := ([] : List PCert)
theorem a59up_t1_ok : ∀ c ∈ a59up_t1, c.ok = true := (fun _ h => by simp [a59up_t1] at h)
theorem a59up_t1_db : a59up_t1.all (tcertDB (59/140 : ℚ) (1/5 : ℚ) true) = true := by decide +kernel
def a59up_half : List Aff := [⟨(-59/280 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(61/200 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(-7/40 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(61/200 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (-1 : ℚ), (1 : ℚ), (0 : ℚ)⟩]
def a59up_ext : List (List Aff) := [a59up_half]
def a59up_region : List Aff := [⟨(-2/25 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(61/200 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(-7/40 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(61/200 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (-1 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (2 : ℚ), (-1 : ℚ), (0 : ℚ)⟩]
/-- mixed cover: {'leaves': 44, 'splits': 43} -/
def a59up_cover : CTree :=
 (.split ⟨(-11/50 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-13/50 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/280 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 24 [[(0, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ))], [(6, (1 : ℚ))], [(7, (1 : ℚ))]])
 (.split ⟨(-59/420 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(1/5 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (1 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 16 [[(2, (1 : ℚ))], [(1, (1 : ℚ))], [(4, (1 : ℚ))], [(9, (1 : ℚ))], [(1, (1 : ℚ)), (4, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(9, (1 : ℚ))], [(11, (1 : ℚ))]])
 (.leaf 21 [[(4, (1 : ℚ))], [(0, (1 : ℚ)), (2, (1 : ℚ))], [(2, (1 : ℚ))]]))
 (.leaf 15 [[(0, (1 : ℚ))], [(2, (1 : ℚ))], [(3, (1 : ℚ))], [(8, (1 : ℚ))], [(2, (1 : ℚ)), (3, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (3, (1 : ℚ))], [(8, (1 : ℚ))], [(0, (2 : ℚ)), (8, (1 : ℚ))]]))
 (.split ⟨(-2/15 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 1 [[(0, (1 : ℚ))], [(1, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (2 : ℚ)), (10, (1 : ℚ))], [(1, (1 : ℚ)), (3, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (2 : ℚ)), (3, (1 : ℚ))], [(1, (3 : ℚ)), (10, (1 : ℚ))], [(10, (1 : ℚ))]])
 (.leaf 2 [[(3, (1/2 : ℚ)), (10, (1/2 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (2 : ℚ)), (10, (1 : ℚ))], [(0, (1 : ℚ)), (3, (1 : ℚ))], [(3, (1/2 : ℚ)), (10, (1/2 : ℚ))], [(0, (1 : ℚ))], [(3, (2 : ℚ)), (10, (1 : ℚ))], [(0, (3 : ℚ)), (10, (1 : ℚ))], [(10, (1 : ℚ))]]))))
 (.split ⟨(6/25 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/420 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 19 [[(3, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.split ⟨(-3/25 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(2/15 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 2 [[(1, (1 : ℚ))], [(0, (1 : ℚ))], [(5, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (5, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (2 : ℚ)), (5, (1 : ℚ))], [(0, (1 : ℚ)), (3, (1 : ℚ))], [(11, (1 : ℚ))]])
 (.leaf 1 [[(0, (1 : ℚ))], [(2, (1 : ℚ))], [(5, (1 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ)), (5, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (2 : ℚ)), (5, (1 : ℚ))], [(2, (1 : ℚ)), (3, (1 : ℚ))], [(0, (2 : ℚ)), (3, (1 : ℚ))]]))
 (.leaf 3 [[(4, (1/2 : ℚ)), (10, (1/2 : ℚ))], [(0, (1 : ℚ))], [(4, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (4, (1 : ℚ))], [(4, (1/2 : ℚ)), (10, (1/2 : ℚ))], [(0, (1 : ℚ))], [(4, (2 : ℚ)), (10, (1 : ℚ))], [(0, (1 : ℚ)), (2, (1 : ℚ))], [(10, (1 : ℚ))]])))
 (.split ⟨(-59/420 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 20 [[(1, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.split ⟨(2/15 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 2 [[(2, (1/2 : ℚ)), (10, (1/2 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (2, (1 : ℚ))], [(2, (1/2 : ℚ)), (10, (1/2 : ℚ))], [(0, (1 : ℚ))], [(2, (2 : ℚ)), (10, (1 : ℚ))], [(0, (1 : ℚ)), (3, (1 : ℚ))], [(10, (1 : ℚ))]])
 (.leaf 1 [[(0, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ)), (2, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (2 : ℚ)), (2, (1 : ℚ))], [(1, (1 : ℚ)), (3, (1 : ℚ))], [(0, (2 : ℚ)), (3, (1 : ℚ))]])))))
 (.split ⟨(-19/100 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-1/5 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/280 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/420 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 22 [[(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.split ⟨(-3/25 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(2/15 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 2 [[(1, (1 : ℚ))], [(0, (1 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (4, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (2 : ℚ)), (4, (1 : ℚ))], [(0, (1 : ℚ)), (3, (1 : ℚ))], [(1, (2 : ℚ)), (3, (1 : ℚ))]])
 (.leaf 1 [[(0, (1 : ℚ))], [(2, (1 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(2, (1 : ℚ)), (4, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (2 : ℚ)), (4, (1 : ℚ))], [(2, (1 : ℚ)), (3, (1 : ℚ))], [(0, (2 : ℚ)), (3, (1 : ℚ))]]))
 (.split ⟨(-59/560 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (2 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 3 [[(1, (1 : ℚ))], [(2, (1 : ℚ))], [(5, (1 : ℚ))], [(4, (1 : ℚ))], [(2, (1 : ℚ)), (5, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ)), (4, (1 : ℚ))], [(13, (1 : ℚ))]])
 (.leaf 4 [[(1, (1 : ℚ))], [(0, (1/2 : ℚ)), (5, (1/2 : ℚ))], [(5, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1/2 : ℚ)), (5, (3/2 : ℚ))], [(1, (1 : ℚ))], [(0, (1/2 : ℚ)), (5, (1/2 : ℚ))], [(1, (3 : ℚ)), (5, (1 : ℚ))], [(0, (1 : ℚ))], [(13, (1 : ℚ))]]))
 (.leaf 0 [[(4, (1/2 : ℚ)), (12, (1/2 : ℚ))], [(0, (1 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (4, (1 : ℚ))], [(4, (1/2 : ℚ)), (12, (1/2 : ℚ))], [(0, (1 : ℚ))], [(4, (5/2 : ℚ)), (12, (3/2 : ℚ))], [(0, (2 : ℚ)), (3, (1 : ℚ))], [(12, (1 : ℚ))]]))))
 (.split ⟨(-59/420 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 23 [[(1, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.split ⟨(-3/25 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(2/15 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 2 [[(1, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ)), (3, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (2 : ℚ)), (3, (1 : ℚ))], [(0, (1 : ℚ)), (6, (1 : ℚ))], [(1, (2 : ℚ)), (6, (1 : ℚ))]])
 (.leaf 1 [[(0, (1 : ℚ))], [(2, (1 : ℚ))], [(3, (1 : ℚ))], [(6, (1 : ℚ))], [(2, (1 : ℚ)), (3, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (2 : ℚ)), (3, (1 : ℚ))], [(2, (1 : ℚ)), (6, (1 : ℚ))], [(0, (2 : ℚ)), (6, (1 : ℚ))]]))
 (.leaf 3 [[(2, (1/2 : ℚ)), (11, (1/2 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ)), (2, (1 : ℚ))], [(2, (1/2 : ℚ)), (11, (1/2 : ℚ))], [(0, (1 : ℚ))], [(2, (2 : ℚ)), (11, (1 : ℚ))], [(0, (1 : ℚ)), (5, (1 : ℚ))], [(11, (1 : ℚ))]]))))
 (.split ⟨(-59/420 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 18 [[(2, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.split ⟨(-59/560 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-3/25 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(2/15 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 7 [[(1, (1 : ℚ))], [(0, (1 : ℚ))], [(5, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (5, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (2 : ℚ)), (5, (1 : ℚ))], [(0, (1 : ℚ)), (4, (1 : ℚ))], [(1, (2 : ℚ)), (4, (1 : ℚ))]])
 (.leaf 6 [[(0, (1 : ℚ))], [(3, (1 : ℚ))], [(5, (1 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ)), (5, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (2 : ℚ)), (5, (1 : ℚ))], [(3, (1 : ℚ)), (4, (1 : ℚ))], [(0, (2 : ℚ)), (4, (1 : ℚ))]]))
 (.split ⟨(-631/5600 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (2 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 9 [[(1, (1 : ℚ))], [(2, (1 : ℚ))], [(6, (1 : ℚ))], [(5, (1 : ℚ))], [(2, (1 : ℚ)), (6, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ)), (5, (1 : ℚ))], [(1, (2 : ℚ)), (5, (1 : ℚ))]])
 (.leaf 14 [[(1, (1 : ℚ))], [(0, (1/2 : ℚ)), (6, (1/2 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ)), (1, (2 : ℚ))], [(0, (1/2 : ℚ)), (6, (3/2 : ℚ))], [(1, (1 : ℚ))], [(0, (1/2 : ℚ)), (6, (1/2 : ℚ))], [(1, (3 : ℚ)), (6, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ)), (1, (4 : ℚ))]]))
 (.split ⟨(1221/11200 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 12 [[(3, (1 : ℚ))], [(0, (1 : ℚ))], [(6, (1 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ)), (6, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (3 : ℚ)), (6, (1 : ℚ))], [(0, (2 : ℚ)), (5, (1 : ℚ))], [(3, (2 : ℚ)), (5, (1 : ℚ))]])
 (.split ⟨(59/140 : ℚ), (-2 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 13 [[(1, (1 : ℚ))], [(2, (1 : ℚ))], [(7, (1 : ℚ))], [(6, (1 : ℚ))], [(2, (1 : ℚ)), (7, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (3 : ℚ)), (7, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (2 : ℚ)), (6, (1 : ℚ))]])
 (.leaf 9 [[(0, (1/2 : ℚ)), (6, (1/2 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (2, (2 : ℚ))], [(6, (1 : ℚ))], [(0, (1 : ℚ)), (2, (3 : ℚ))], [(0, (1/2 : ℚ)), (6, (1/2 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ)), (6, (1 : ℚ))], [(0, (1 : ℚ)), (6, (2 : ℚ))]])))))
 (.split ⟨(-1/10 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 5 [[(0, (1 : ℚ))], [(1, (1 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(1, (1 : ℚ)), (4, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (3 : ℚ)), (4, (1 : ℚ))], [(1, (2 : ℚ)), (3, (1 : ℚ))], [(11, (1 : ℚ))]])
 (.leaf 11 [[(4, (1/2 : ℚ)), (11, (1/2 : ℚ))], [(0, (1 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ)), (4, (1 : ℚ))], [(4, (1/2 : ℚ)), (11, (1/2 : ℚ))], [(0, (1 : ℚ))], [(4, (5/2 : ℚ)), (11, (3/2 : ℚ))], [(0, (2 : ℚ)), (3, (1 : ℚ))], [(11, (1 : ℚ))]])))))
 (.split ⟨(-2/15 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/420 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 17 [[(6, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))]])
 (.leaf 6 [[(1, (1 : ℚ))], [(0, (1 : ℚ))], [(6, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (6, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (2 : ℚ)), (6, (1 : ℚ))], [(0, (1 : ℚ)), (2, (1 : ℚ))], [(1, (2 : ℚ)), (2, (1 : ℚ))]]))
 (.split ⟨(-1221/11200 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-3/25 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(-59/140 : ℚ), (2 : ℚ), (1 : ℚ), (0 : ℚ)⟩
 (.leaf 7 [[(1, (1 : ℚ))], [(3, (1 : ℚ))], [(8, (1 : ℚ))], [(4, (1 : ℚ))], [(3, (1 : ℚ)), (8, (1 : ℚ))], [(1, (1 : ℚ))], [(3, (1 : ℚ))], [(0, (1 : ℚ))], [(3, (1 : ℚ)), (4, (1 : ℚ))], [(1, (2 : ℚ)), (4, (1 : ℚ))]])
 (.leaf 8 [[(1, (1 : ℚ))], [(0, (1/2 : ℚ)), (8, (1/2 : ℚ))], [(8, (1 : ℚ))], [(0, (1 : ℚ)), (1, (2 : ℚ))], [(0, (1/2 : ℚ)), (8, (3/2 : ℚ))], [(1, (1 : ℚ))], [(0, (1/2 : ℚ)), (8, (1/2 : ℚ))], [(1, (3 : ℚ)), (8, (1 : ℚ))], [(0, (1 : ℚ))], [(0, (1 : ℚ)), (1, (4 : ℚ))]]))
 (.split ⟨(-631/5600 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/140 : ℚ), (-2 : ℚ), (-1 : ℚ), (0 : ℚ)⟩
 (.leaf 14 [[(1, (1 : ℚ))], [(2, (1 : ℚ))], [(9, (1 : ℚ))], [(5, (1 : ℚ))], [(2, (1 : ℚ)), (9, (1 : ℚ))], [(1, (1 : ℚ))], [(2, (1 : ℚ))], [(1, (3 : ℚ)), (9, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (2 : ℚ)), (5, (1 : ℚ))]])
 (.leaf 9 [[(0, (1/2 : ℚ)), (5, (1/2 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ)), (2, (2 : ℚ))], [(5, (1 : ℚ))], [(0, (1 : ℚ)), (2, (3 : ℚ))], [(0, (1/2 : ℚ)), (5, (1/2 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ)), (5, (1 : ℚ))], [(0, (1 : ℚ)), (5, (2 : ℚ))]]))
 (.leaf 13 [[(2, (1 : ℚ))], [(0, (1 : ℚ))], [(8, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (8, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (3 : ℚ)), (8, (1 : ℚ))], [(0, (2 : ℚ)), (4, (1 : ℚ))], [(2, (2 : ℚ)), (4, (1 : ℚ))]])))
 (.split ⟨(-1/10 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.split ⟨(59/560 : ℚ), (-1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 5 [[(1, (1 : ℚ))], [(0, (1 : ℚ))], [(8, (1 : ℚ))], [(4, (1 : ℚ))], [(0, (1 : ℚ)), (8, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (3 : ℚ)), (8, (1 : ℚ))], [(0, (2 : ℚ)), (4, (1 : ℚ))], [(1, (2 : ℚ)), (4, (1 : ℚ))]])
 (.leaf 12 [[(0, (1 : ℚ))], [(2, (1 : ℚ))], [(8, (1 : ℚ))], [(4, (1 : ℚ))], [(2, (1 : ℚ)), (8, (1 : ℚ))], [(0, (1 : ℚ))], [(2, (1 : ℚ))], [(0, (3 : ℚ)), (8, (1 : ℚ))], [(2, (2 : ℚ)), (4, (1 : ℚ))], [(0, (2 : ℚ)), (4, (1 : ℚ))]]))
 (.split ⟨(-9/100 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ)⟩
 (.leaf 11 [[(0, (1 : ℚ))], [(1, (1 : ℚ))], [(8, (1 : ℚ))], [(4, (1 : ℚ))], [(1, (1 : ℚ)), (8, (1 : ℚ))], [(0, (1 : ℚ))], [(1, (1 : ℚ))], [(0, (3 : ℚ)), (8, (1 : ℚ))], [(1, (2 : ℚ)), (4, (1 : ℚ))], [(11, (1 : ℚ))]])
 (.leaf 10 [[(8, (1/2 : ℚ)), (11, (1/2 : ℚ))], [(0, (1 : ℚ))], [(8, (1 : ℚ))], [(0, (2 : ℚ)), (11, (1 : ℚ))], [(0, (1 : ℚ)), (8, (1 : ℚ))], [(8, (1/2 : ℚ)), (11, (1/2 : ℚ))], [(0, (1 : ℚ))], [(8, (5/2 : ℚ)), (11, (3/2 : ℚ))], [(0, (4 : ℚ)), (11, (1 : ℚ))], [(11, (1 : ℚ))]])))))))
theorem a59up_cover_ok : a59up_cover.ok (mixDoms a59up_words a59up_t0 a59up_t1 a59up_ext) a59up_region = true := by decide +kernel

end Leanify.ScalarR4.Data
end

section
-- from `Leanify.ScalarR4.Data.A59MP`
set_option maxRecDepth 100000
set_option linter.style.longLine false

namespace Leanify.ScalarR4.Data
open Leanify.ScalarR4

/-- `middle_core_physical/01_01_presence_zero9_80.json` -/
def a59mp_000 : PCert :=
  { d := (59/140 : ℚ),
    dom := [⟨(-1/6 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(7/40 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩],
    pts := [⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(1/5 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (-3/2 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(2/5 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(81/140 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (-5/2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(9/80 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-5 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(1/5 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(2/5 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(81/140 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (-3/2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(3/5 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(243/280 : ℚ), (0 : ℚ), (-7/2 : ℚ), (0 : ℚ)⟩, ⟨(221/280 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-4 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (5 : ℚ), (0 : ℚ)⟩, ⟨(1/5 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(2/5 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(81/140 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(3/5 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(243/280 : ℚ), (0 : ℚ), (-5/2 : ℚ), (0 : ℚ)⟩, ⟨(221/280 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(199/280 : ℚ), (0 : ℚ), (-3/2 : ℚ), (0 : ℚ)⟩, ⟨(4/5 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(3/2 : ℚ), (0 : ℚ), (-6 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (6 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(2/5 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(81/140 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(3/5 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(243/280 : ℚ), (0 : ℚ), (-3/2 : ℚ), (0 : ℚ)⟩, ⟨(221/280 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(199/280 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(4/5 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(3/2 : ℚ), (0 : ℚ), (-5 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (7 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(81/140 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(3/5 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(243/280 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(221/280 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(199/280 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(4/5 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(3/2 : ℚ), (0 : ℚ), (-4 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (5 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (8 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (9/2 : ℚ), (0 : ℚ)⟩, ⟨(81/140 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(243/280 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(221/280 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(199/280 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(4/5 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(3/2 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (6 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (9 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (9/2 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (5 : ℚ), (0 : ℚ)⟩, ⟨(37/280 : ℚ), (0 : ℚ), (11/2 : ℚ), (0 : ℚ)⟩, ⟨(81/140 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(243/280 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(221/280 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(81/280 : ℚ), (0 : ℚ), (5 : ℚ), (0 : ℚ)⟩, ⟨(59/280 : ℚ), (0 : ℚ), (11/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩],
    ord := [[(0, (3 : ℚ))], [(1, (4 : ℚ))], [(1, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(1, (1 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (2 : ℚ))], [(1, (1 : ℚ))], [(0, (1/2 : ℚ))], [(1, (9/2 : ℚ))], [(0, (3 : ℚ))], [(0, (3 : ℚ))], [(0, (3 : ℚ))], [(1, (4 : ℚ))], [(1, (1/2 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(1, (1 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (1 : ℚ))], [(1, (3/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (3 : ℚ))], [(0, (1/2 : ℚ))], [(1, (9/2 : ℚ))], [(0, (3 : ℚ))], [(0, (3 : ℚ))], [(0, (3 : ℚ))], [(1, (4 : ℚ))], [(1, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(1, (1 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (1 : ℚ))], [(1, (3/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (1/2 : ℚ))], [(1, (4 : ℚ))], [(0, (3 : ℚ))], [(0, (3 : ℚ))], [(0, (3 : ℚ))], [(0, (3 : ℚ))], [(1, (9/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (3/2 : ℚ))], [(1, (1 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (1 : ℚ))], [(1, (3/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (1/2 : ℚ))], [(1, (4 : ℚ))], [(0, (3 : ℚ))], [(0, (3 : ℚ))], [(0, (3 : ℚ))], [(0, (3 : ℚ))], [(1, (9/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (1 : ℚ))], [(1, (3/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (1/2 : ℚ))], [(1, (4 : ℚ))], [(0, (3 : ℚ))], [(0, (3 : ℚ))], [(0, (3 : ℚ))], [(0, (3 : ℚ))], [(1, (9/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (1/2 : ℚ))], [(1, (4 : ℚ))], [(0, (3 : ℚ))], [(0, (3 : ℚ))], [(0, (3 : ℚ))], [(0, (3 : ℚ))], [(1, (9/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (3 : ℚ))], [(0, (1/2 : ℚ))], [(1, (9/2 : ℚ))]],
    iA := 0, iT := 15, iD := 42, last := false, n := 0, iY := 0, iSL := 0, density := 0, bound := (29177/147140 : ℚ), zp := some ⟨(9/80 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, pres := some (⟨(167/400 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(59/140 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩),
    rows := [
      ((1045/1051 : ℚ), .incl 0),
      ((652/3153 : ℚ), .nonneg false 1),
      ((2483/3153 : ℚ), .incl 1),
      ((652/3153 : ℚ), .nonneg false 2),
      ((2483/3153 : ℚ), .incl 2),
      ((652/3153 : ℚ), .nonneg false 3),
      ((2483/3153 : ℚ), .incl 3),
      ((652/3153 : ℚ), .nonneg false 4),
      ((2483/3153 : ℚ), .incl 4),
      ((652/3153 : ℚ), .nonneg false 5),
      ((2483/3153 : ℚ), .incl 5),
      ((652/3153 : ℚ), .nonneg false 6),
      ((2483/3153 : ℚ), .incl 6),
      ((1183/3153 : ℚ), .nonneg false 7),
      ((2908/3153 : ℚ), .incl 7),
      ((1183/3153 : ℚ), .nonneg false 8),
      ((2830/3153 : ℚ), .incl 8),
      ((1045/1051 : ℚ), .nonneg false 9),
      ((1 : ℚ), .incl 9),
      ((652/3153 : ℚ), .incl 15),
      ((284/1051 : ℚ), .incl 19),
      ((1597/6306 : ℚ), .incl 20),
      ((2635/6306 : ℚ), .incl 21),
      ((986/3153 : ℚ), .incl 22),
      ((202/1051 : ℚ), .incl 27),
      ((419/3153 : ℚ), .nonneg true 30),
      ((595/6306 : ℚ), .incl 35),
      ((284/3153 : ℚ), .incl 37),
      ((2254/3153 : ℚ), .incl 41),
      ((2/1051 : ℚ), .incl 42),
      ((2/1051 : ℚ), .incl 43),
      ((2/1051 : ℚ), .incl 44),
      ((135/1051 : ℚ), .incl 49),
      ((2/1051 : ℚ), .box true 52),
      ((2/1051 : ℚ), .incl 53),
      ((1163/6306 : ℚ), .incl 59),
      ((1163/6306 : ℚ), .incl 60),
      ((595/6306 : ℚ), .incl 61),
      ((595/6306 : ℚ), .incl 62),
      ((595/6306 : ℚ), .incl 64),
      ((595/6306 : ℚ), .incl 65),
      ((60/1051 : ℚ), .incl 66),
      ((60/1051 : ℚ), .incl 67),
      ((617/3153 : ℚ), .incl 68),
      ((599/3153 : ℚ), .incl 69),
      ((208/1051 : ℚ), .incl 70),
      ((202/1051 : ℚ), .incl 72),
      ((815/3153 : ℚ), .incl 73),
      ((437/3153 : ℚ), .box true 74),
      ((100/1051 : ℚ), .incl 74),
      ((221/2102 : ℚ), .incl 75),
      ((173/1051 : ℚ), .incl 77),
      ((2851/6306 : ℚ), .incl 78),
      ((2851/6306 : ℚ), .incl 79),
      ((2851/6306 : ℚ), .incl 80),
      ((1547/6306 : ℚ), .incl 81),
      ((893/6306 : ℚ), .shift 1 true true 40 41 57 58),
      ((1205/2102 : ℚ), .shift 1 false false 41 42 58 59),
      ((131/3153 : ℚ), .shift 1 true true 55 57 72 73),
      ((6/1051 : ℚ), .shift 1 false true 68 69 84 85),
      ((6/1051 : ℚ), .shift 1 true true 69 70 85 86),
      ((6/1051 : ℚ), .shift 1 false true 70 71 86 87),
      ((1072/3153 : ℚ), .refl false 40 41 41 42 [(1, (1/2 : ℚ))]),
      ((467/6306 : ℚ), .refl true 22 23 75 76 [(0, (2 : ℚ))]),
      ((425/3153 : ℚ), .refl true 66 67 32 33 [(1, (1 : ℚ))]),
      ((515/6306 : ℚ), .dil 2 true 20 22 42 47),
      ((515/6306 : ℚ), .dil 2 true 22 24 47 49),
      ((2/1051 : ℚ), .dil 3 false 14 15 48 51),
      ((548/3153 : ℚ), .pres true false 15 23 33 41 [] [(0, (1/2 : ℚ))]),
      ((730/3153 : ℚ), .pres true false 37 40 15 18 [] [(0, (1/2 : ℚ))]),
      ((1625/6306 : ℚ), .orefl 0 1 false true true false 11 20 78 87 [] [(0, (3 : ℚ))]),
      ((3/1051 : ℚ), .orefl 0 2 false true false true 13 14 68 73 [] [(1, (9 : ℚ))]),
      ((94/3153 : ℚ), .orefl 0 1 false true true false 16 20 78 81 [] []),
      ((184/1051 : ℚ), .orefl 0 1 false true true false 16 21 77 81 [] []),
      ((2/1051 : ℚ), .orefl 0 1 false true true false 16 39 60 81 [] []),
      ((142/1051 : ℚ), .orefl 0 2 false true true false 18 19 58 59 [] []),
      ((284/3153 : ℚ), .orefl 0 3 false true false true 19 20 33 37 [(1, (2 : ℚ))] [(0, (1/4 : ℚ))]),
      ((467/6306 : ℚ), .orefl 0 1 false true false true 20 22 76 78 [] []),
      ((445/6306 : ℚ), .orefl 0 2 false true true false 20 23 51 57 [(0, (1 : ℚ))] []),
      ((425/3153 : ℚ), .orefl 0 1 false true false true 20 32 67 78 [] []),
      ((85/1051 : ℚ), .orefl 0 1 false true false true 20 40 59 78 [] []),
      ((131/3153 : ℚ), .orefl 0 1 false true true false 21 27 72 77 [] []),
      ((421/3153 : ℚ), .orefl 0 1 false true false true 21 38 61 77 [] []),
      ((208/3153 : ℚ), .orefl 0 1 false true true false 23 25 73 75 [] []),
      ((509/3153 : ℚ), .orefl 0 1 false true true false 24 32 67 74 [] []),
      ((2/1051 : ℚ), .orefl 0 1 false true false true 24 34 65 74 [] []),
      ((7/3153 : ℚ), .orefl 0 1 false true false true 25 30 68 73 [(1, (9/2 : ℚ))] []),
      ((289/3153 : ℚ), .orefl 0 1 false true true false 30 31 68 70 [] [(0, (3 : ℚ))]),
      ((7/3153 : ℚ), .orefl 0 1 false true false true 30 37 62 70 [] [(0, (3 : ℚ))]),
      ((130/3153 : ℚ), .orefl 0 1 false true true false 30 38 61 70 [] [(0, (3 : ℚ))]),
      ((509/3153 : ℚ), .orefl 0 1 false true true false 32 41 58 67 [] []),
      ((72/1051 : ℚ), .orefl 0 2 false true false true 36 37 23 25 [] []),
      ((140/1051 : ℚ), .orefl 0 1 false true true false 38 41 58 61 [] []),
      ((2/1051 : ℚ), .orefl 0 1 false true false true 39 41 58 60 [] []),
      ((800/3153 : ℚ), .orefl 0 1 false true true false 40 42 57 59 [] []),
      ((122/3153 : ℚ), .bsum 1 1 true 15 18 false 15 20 33 41 [] []),
      ((130/3153 : ℚ), .circle ⟨1, false, 23, 7, none⟩ ⟨1, false, 25, 9, none⟩ ⟨1, false, 49, 31, none⟩ [] [(0, (3 : ℚ))] []),
      ((144/1051 : ℚ), .circle ⟨1, false, 25, 9, none⟩ ⟨1, false, 25, 9, none⟩ ⟨1, false, 53, 36, none⟩ [(0, (7/2 : ℚ))] [(1, (3/2 : ℚ))] []),
      ((16/1051 : ℚ), .circle ⟨1, false, 25, 9, none⟩ ⟨1, false, 40, 23, none⟩ ⟨1, false, 66, 49, none⟩ [] [(0, (2 : ℚ))] []),
      ((295/3153 : ℚ), .circle ⟨1, false, 25, 9, none⟩ ⟨1, false, 42, 25, none⟩ ⟨1, false, 70, 53, none⟩ [(0, (7/2 : ℚ))] [(1, (5/2 : ℚ))] []),
      ((131/3153 : ℚ), .circle ⟨1, false, 25, 9, none⟩ ⟨1, false, 44, 27, none⟩ ⟨1, false, 70, 53, none⟩ [(0, (6 : ℚ))] [(1, (5/2 : ℚ))] []),
      ((13/1051 : ℚ), .circle ⟨1, false, 40, 23, none⟩ ⟨1, false, 42, 25, none⟩ ⟨1, false, 82, 66, none⟩ [] [(0, (1 : ℚ))] []),
      ((1673/6306 : ℚ), .circle ⟨1, true, 33, 15, none⟩ ⟨1, false, 42, 25, none⟩ ⟨1, true, 75, 59, none⟩ [] [(1, (1 : ℚ))] [(0, (1 : ℚ))]),
      ((466/3153 : ℚ), .circle ⟨1, true, 40, 23, none⟩ ⟨1, false, 25, 9, none⟩ ⟨1, true, 66, 49, none⟩ [] [(0, (3 : ℚ))] [(1, (2 : ℚ))]),
      ((7/3153 : ℚ), .circle ⟨1, true, 40, 23, none⟩ ⟨1, false, 37, 20, none⟩ ⟨1, true, 78, 62, none⟩ [] [(0, (1 : ℚ))] [(1, (2 : ℚ))]),
      ((1547/6306 : ℚ), .circle ⟨1, true, 40, 23, none⟩ ⟨1, false, 42, 25, none⟩ ⟨1, true, 82, 66, none⟩ [] [(0, (2 : ℚ))] [(1, (2 : ℚ))]),
      ((425/3153 : ℚ), .circle ⟨1, true, 42, 25, none⟩ ⟨1, false, 51, 33, none⟩ ⟨1, true, 91, 75, none⟩ [] [(1, (2 : ℚ))] [(1, (1 : ℚ))]),
      ((253/6306 : ℚ), .circle ⟨1, true, 51, 33, none⟩ ⟨1, false, 66, 49, none⟩ ⟨1, true, 111, 97, none⟩ [] [] [(0, (2 : ℚ))]),
      ((131/3153 : ℚ), .circle ⟨1, true, 61, 44, none⟩ ⟨1, false, 55, 38, none⟩ ⟨1, true, 111, 97, none⟩ [] [] [(1, (5/2 : ℚ))]),
      ((2/1051 : ℚ), .circle ⟨1, true, 65, 48, none⟩ ⟨1, false, 52, 34, none⟩ ⟨1, true, 111, 97, none⟩ [] [] [(1, (6 : ℚ))]),
      ((323/3153 : ℚ), .circle ⟨1, true, 68, 51, none⟩ ⟨1, false, 23, 7, none⟩ ⟨1, true, 89, 73, none⟩ [] [(1, (1 : ℚ))] [(0, (3 : ℚ))]),
      ((6/1051 : ℚ), .circle ⟨1, true, 87, 71, none⟩ ⟨1, false, 25, 9, none⟩ ⟨1, true, 111, 97, none⟩ [(1, (2 : ℚ))] [] [(0, (3 : ℚ))]),
      ((26/1051 : ℚ), .circle ⟨1, true, 90, 74, none⟩ ⟨1, false, 23, 7, none⟩ ⟨1, true, 111, 97, none⟩ [(0, (1/2 : ℚ))] [] [(0, (3/2 : ℚ))]),
      ((652/3153 : ℚ), .circle ⟨1, true, 96, 81, none⟩ ⟨1, false, 16, 1, none⟩ ⟨1, true, 111, 97, none⟩ [] [] [(1, (4 : ℚ))]),
      ((6/1051 : ℚ), .circle ⟨1, true, 99, 84, none⟩ ⟨1, false, 13, 0, some (false, [(0, (6 : ℚ))])⟩ ⟨1, true, 111, 97, none⟩ [] [] [(0, (5 : ℚ))]),
      ((2096/1051 : ℚ), .zpre 10 []),
      ((1 : ℚ), .birth 10 [(0, (2 : ℚ))]),
      ((4681/6306 : ℚ), .birth 11 [(0, (3/2 : ℚ))]),
      ((4681/6306 : ℚ), .birth 12 [(0, (6 : ℚ))]),
      ((4681/6306 : ℚ), .birth 13 [(0, (3 : ℚ))]),
      ((4681/6306 : ℚ), .birth 14 []),
      ((-1625/6306 : ℚ), .cond 82 []),
      ((-1625/6306 : ℚ), .cond 83 [(0, (3 : ℚ))]),
      ((-1625/6306 : ℚ), .cond 84 [(0, (6 : ℚ))]),
      ((-1625/6306 : ℚ), .cond 85 [(0, (9 : ℚ))]),
      ((-1625/6306 : ℚ), .cond 86 [(0, (9/2 : ℚ))]),
      ((-323/3153 : ℚ), .cond 89 [(0, (3 : ℚ))]),
      ((-245/3153 : ℚ), .cond 90 [(0, (7/2 : ℚ))]),
      ((-670/3153 : ℚ), .cond 91 [(0, (4 : ℚ))]),
      ((-670/3153 : ℚ), .cond 92 [(0, (3/2 : ℚ))]),
      ((-670/3153 : ℚ), .cond 93 [(0, (2 : ℚ))]),
      ((-670/3153 : ℚ), .cond 94 [(0, (5/2 : ℚ))]),
      ((-670/3153 : ℚ), .cond 95 [(0, (2 : ℚ))]),
      ((-6/1051 : ℚ), .cond 96 [(1, (2 : ℚ))]),
      ((2023/6306 : ℚ), .stail 97 []),
      ((2023/6306 : ℚ), .stail 98 [(0, (3 : ℚ))]),
      ((2059/6306 : ℚ), .stail 99 [(0, (6 : ℚ))]),
      ((2059/6306 : ℚ), .stail 100 [(0, (9 : ℚ))]),
      ((2059/6306 : ℚ), .stail 101 [(0, (9/2 : ℚ))]),
      ((2059/6306 : ℚ), .stail 102 [(0, (5 : ℚ))]),
      ((2059/6306 : ℚ), .stail 103 [(0, (11/2 : ℚ))]),
      ((2059/6306 : ℚ), .stail 104 [(0, (3 : ℚ))]),
      ((2059/6306 : ℚ), .stail 105 [(0, (7/2 : ℚ))]),
      ((2059/6306 : ℚ), .stail 106 [(0, (4 : ℚ))]),
      ((2059/6306 : ℚ), .stail 107 [(0, (3/2 : ℚ))]),
      ((2059/6306 : ℚ), .stail 108 [(0, (2 : ℚ))]),
      ((2059/6306 : ℚ), .stail 109 [(0, (5 : ℚ))]),
      ((2059/6306 : ℚ), .stail 110 [(0, (11/2 : ℚ))]),
      ((-6/1051 : ℚ), .sym 0 1 96 97 [(1, (3 : ℚ))]),
      ((-670/3153 : ℚ), .sym 1 2 95 96 [(0, (1 : ℚ))]),
      ((-670/3153 : ℚ), .sym 2 3 94 95 [(0, (3/2 : ℚ))]),
      ((-670/3153 : ℚ), .sym 3 4 93 94 [(0, (1 : ℚ))]),
      ((-670/3153 : ℚ), .sym 4 5 92 93 [(0, (1/2 : ℚ))]),
      ((-670/3153 : ℚ), .sym 5 7 91 92 [(0, (3 : ℚ))]),
      ((-245/3153 : ℚ), .sym 7 8 90 91 [(0, (5/2 : ℚ))]),
      ((-323/3153 : ℚ), .sym 8 9 89 90 [(0, (2 : ℚ))]),
      ((98/3153 : ℚ), .sym 21 22 76 77 [(0, (1 : ℚ))]),
      ((2/1051 : ℚ), .sym 23 24 74 75 [(0, (3/2 : ℚ))]),
      ((1/3153 : ℚ), .sym 25 27 72 73 [(0, (7/2 : ℚ))]),
      ((476/3153 : ℚ), .sym 27 28 71 72 [(0, (3 : ℚ))]),
      ((-130/3153 : ℚ), .sym 28 31 68 71 [(0, (4 : ℚ))]),
      ((595/6306 : ℚ), .sym 35 36 63 64 [(1, (1/2 : ℚ))]),
      ((2/1051 : ℚ), .sym 38 39 60 61 []),
      ((905/6306 : ℚ), .sym 41 42 57 58 []),
      ((-125/3153 : ℚ), .sym 42 43 56 57 [(0, (1 : ℚ))]),
      ((-125/3153 : ℚ), .sym 43 44 55 56 [(0, (5/2 : ℚ))]),
      ((2/1051 : ℚ), .sym 44 45 54 55 [(0, (2 : ℚ))]),
      ((2/1051 : ℚ), .sym 48 49 51 52 [(0, (3 : ℚ))]),
      ((135/2102 : ℚ), .sym 49 50 50 51 [])] }
theorem a59mp_000_ok : a59mp_000.ok = true :=
  CJfamg.ScalarFast.ok_of _ (by decide +kernel)


end Leanify.ScalarR4.Data
end

section
-- from `Leanify.ScalarR4.Data.A59WS`
set_option maxRecDepth 100000
set_option linter.style.longLine false

namespace Leanify.ScalarR4.Data
open Leanify.ScalarR4

/-- `intervals/near_core_no_right.json` -/
def a59ws_000 : PCert :=
  { d := (167/400 : ℚ),
    dom := [⟨(-1/6 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(7/40 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩],
    pts := [⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (-3/2 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (-5/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(101/800 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(1/20 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(233/400 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (-5/2 : ℚ), (0 : ℚ)⟩, ⟨(167/400 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(699/800 : ℚ), (0 : ℚ), (-9/2 : ℚ), (0 : ℚ)⟩, ⟨(633/800 : ℚ), (0 : ℚ), (-4 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (-3/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-5 : ℚ), (0 : ℚ)⟩, ⟨(3/4 : ℚ), (0 : ℚ), (-7/2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(101/800 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(233/400 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (-3/2 : ℚ), (0 : ℚ)⟩, ⟨(167/400 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(699/800 : ℚ), (0 : ℚ), (-7/2 : ℚ), (0 : ℚ)⟩, ⟨(633/800 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-4 : ℚ), (0 : ℚ)⟩, ⟨(3/4 : ℚ), (0 : ℚ), (-5/2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (5 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (3/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(101/800 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(233/400 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(167/400 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(699/800 : ℚ), (0 : ℚ), (-5/2 : ℚ), (0 : ℚ)⟩, ⟨(633/800 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (5/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ)⟩, ⟨(3/4 : ℚ), (0 : ℚ), (-3/2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (6 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (7/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(101/800 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(233/400 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(167/400 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(699/800 : ℚ), (0 : ℚ), (-3/2 : ℚ), (0 : ℚ)⟩, ⟨(633/800 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (9/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(3/4 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (7 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (11/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(101/800 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(233/400 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(167/400 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(699/800 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(633/800 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (13/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(3/4 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (5 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (8 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (15/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(101/800 : ℚ), (0 : ℚ), (9/2 : ℚ), (0 : ℚ)⟩, ⟨(233/400 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(167/400 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(699/800 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(633/800 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (17/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (9/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(3/4 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (9/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (6 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (9 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (9/2 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (19/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (5 : ℚ), (0 : ℚ)⟩, ⟨(101/800 : ℚ), (0 : ℚ), (11/2 : ℚ), (0 : ℚ)⟩, ⟨(233/400 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(167/400 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(699/800 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(633/800 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (5 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (21/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (11/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩],
    ord := [[(0, (3 : ℚ))], [(1, (9/2 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (3 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (3 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(1, (9/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3 : ℚ))], [(1, (9/2 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (3 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(1, (9/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3 : ℚ))], [(1, (9/2 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (3 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(1, (9/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3 : ℚ))], [(1, (9/2 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (3 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(1, (9/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3 : ℚ))], [(1, (9/2 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (3 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(1, (9/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3 : ℚ))], [(1, (9/2 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (3 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(1, (9/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3 : ℚ))], [(1, (9/2 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (3 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(1, (9/2 : ℚ))]],
    iA := 0, iT := 19, iD := 45, last := false, n := 0, iY := 0, iSL := 0, density := 0, bound := (1/5 : ℚ), zp := some ⟨(1/20 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, zints := [(⟨(1/2 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(167/400 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩)],
    rows := [
      ((27639/118145 : ℚ), .nonneg false 0),
      ((1 : ℚ), .incl 0),
      ((19236/118145 : ℚ), .nonneg false 1),
      ((1 : ℚ), .incl 1),
      ((1 : ℚ), .incl 2),
      ((12237/118145 : ℚ), .nonneg false 3),
      ((1 : ℚ), .incl 3),
      ((57887/118145 : ℚ), .nonneg false 4),
      ((106939/118145 : ℚ), .incl 4),
      ((81404/118145 : ℚ), .nonneg false 5),
      ((1 : ℚ), .incl 5),
      ((20702/118145 : ℚ), .nonneg false 15),
      ((35679/118145 : ℚ), .nonneg false 16),
      ((35679/118145 : ℚ), .nonneg false 17),
      ((7687/23629 : ℚ), .nonneg false 18),
      ((86986/118145 : ℚ), .incl 19),
      ((86986/118145 : ℚ), .incl 20),
      ((86986/118145 : ℚ), .incl 21),
      ((94016/118145 : ℚ), .incl 22),
      ((35144/118145 : ℚ), .nonneg false 23),
      ((15221/118145 : ℚ), .incl 25),
      ((3228/118145 : ℚ), .incl 26),
      ((5746/118145 : ℚ), .incl 27),
      ((139/118145 : ℚ), .nonneg true 29),
      ((832/23629 : ℚ), .nonneg false 36),
      ((11206/118145 : ℚ), .incl 36),
      ((7237/118145 : ℚ), .incl 37),
      ((7237/118145 : ℚ), .incl 38),
      ((1606/23629 : ℚ), .incl 39),
      ((21386/23629 : ℚ), .incl 44),
      ((31478/118145 : ℚ), .incl 45),
      ((37224/118145 : ℚ), .incl 46),
      ((2243/23629 : ℚ), .nonneg false 47),
      ((2712/118145 : ℚ), .incl 47),
      ((7848/118145 : ℚ), .nonneg false 48),
      ((2712/118145 : ℚ), .incl 48),
      ((6817/118145 : ℚ), .nonneg false 49),
      ((3743/118145 : ℚ), .incl 49),
      ((2112/23629 : ℚ), .incl 50),
      ((1031/118145 : ℚ), .incl 53),
      ((832/23629 : ℚ), .nonneg false 55),
      ((832/23629 : ℚ), .incl 56),
      ((1606/23629 : ℚ), .box true 57),
      ((5512/118145 : ℚ), .incl 58),
      ((932/118145 : ℚ), .nonneg true 68),
      ((2035/23629 : ℚ), .incl 70),
      ((9144/118145 : ℚ), .incl 71),
      ((4984/118145 : ℚ), .incl 72),
      ((3367/118145 : ℚ), .incl 75),
      ((1177/23629 : ℚ), .incl 76),
      ((11627/118145 : ℚ), .box true 81),
      ((3594/118145 : ℚ), .incl 81),
      ((3594/118145 : ℚ), .incl 82),
      ((832/23629 : ℚ), .box true 91),
      ((6357/118145 : ℚ), .shift 1 false false 26 27 44 45),
      ((5746/118145 : ℚ), .shift 1 false false 27 28 45 46),
      ((832/23629 : ℚ), .shift 1 true true 32 33 50 51),
      ((832/23629 : ℚ), .shift 1 true true 55 56 73 74),
      ((11627/118145 : ℚ), .refl true 23 24 82 83 [(1, (1/2 : ℚ))]),
      ((23254/118145 : ℚ), .refl true 47 51 55 59 [(0, (3 : ℚ))]),
      ((1593/23629 : ℚ), .refl true 62 63 43 44 [(1, (1 : ℚ))]),
      ((7256/118145 : ℚ), .refl true 80 81 25 26 [(1, (2 : ℚ))]),
      ((14284/118145 : ℚ), .refl true 83 87 19 23 [(0, (1 : ℚ))]),
      ((703/23629 : ℚ), .dil 2 true 19 21 37 43),
      ((703/23629 : ℚ), .dil 2 true 21 22 43 44),
      ((4357/47258 : ℚ), .dil 2 false 22 23 44 45),
      ((7407/118145 : ℚ), .dil 2 false 23 26 45 51),
      ((45211/118145 : ℚ), .dil 2 true 23 26 45 51),
      ((803/23629 : ℚ), .dil 2 true 40 41 80 81),
      ((11627/118145 : ℚ), .dil 2 false 41 44 81 87),
      ((803/23629 : ℚ), .dil 2 true 41 44 81 87),
      ((2518/118145 : ℚ), .circle ⟨1, false, 3, 0, some (false, [(0, (9/4 : ℚ))])⟩ ⟨1, false, 73, 55, none⟩ ⟨1, false, 76, 58, none⟩ [] [(1, (11/4 : ℚ))] []),
      ((3298/23629 : ℚ), .circle ⟨1, false, 8, 0, some (false, [(0, (7/2 : ℚ))])⟩ ⟨1, false, 8, 0, some (false, [(0, (7/2 : ℚ))])⟩ ⟨1, false, 15, 0, some (false, [(0, (6 : ℚ))])⟩ [] [(0, (5 : ℚ))] []),
      ((2466/118145 : ℚ), .circle ⟨1, false, 8, 0, some (false, [(0, (7/2 : ℚ))])⟩ ⟨1, false, 73, 55, none⟩ ⟨1, false, 80, 62, none⟩ [] [(1, (3/2 : ℚ))] []),
      ((611/118145 : ℚ), .circle ⟨1, false, 12, 0, some (false, [(0, (2 : ℚ))])⟩ ⟨1, false, 45, 27, none⟩ ⟨1, false, 59, 41, none⟩ [(0, (3 : ℚ))] [(1, (2 : ℚ))] []),
      ((1606/23629 : ℚ), .circle ⟨1, false, 22, 3, none⟩ ⟨1, false, 37, 19, none⟩ ⟨1, false, 58, 40, none⟩ [] [(1, (7/4 : ℚ))] []),
      ((22643/118145 : ℚ), .circle ⟨1, false, 23, 4, none⟩ ⟨1, false, 37, 19, none⟩ ⟨1, false, 59, 41, none⟩ [] [(1, (2 : ℚ))] []),
      ((2614/23629 : ℚ), .circle ⟨1, false, 26, 8, none⟩ ⟨1, false, 44, 26, none⟩ ⟨1, false, 69, 51, none⟩ [] [(0, (2 : ℚ))] []),
      ((3367/118145 : ℚ), .circle ⟨1, false, 30, 12, none⟩ ⟨1, false, 44, 26, none⟩ ⟨1, false, 75, 57, none⟩ [(0, (3 : ℚ))] [(1, (5/2 : ℚ))] []),
      ((52/118145 : ℚ), .circle ⟨1, false, 33, 15, none⟩ ⟨1, false, 44, 26, none⟩ ⟨1, false, 80, 62, none⟩ [(0, (6 : ℚ))] [(1, (3/2 : ℚ))] []),
      ((15221/118145 : ℚ), .circle ⟨1, true, 25, 7, none⟩ ⟨1, false, 99, 81, none⟩ ⟨1, true, 123, 105, none⟩ [] [] [(1, (3 : ℚ))]),
      ((139/118145 : ℚ), .circle ⟨1, true, 30, 12, none⟩ ⟨1, false, 69, 51, none⟩ ⟨1, true, 101, 83, none⟩ [(0, (3 : ℚ))] [] [(1, (1 : ℚ))]),
      ((1031/118145 : ℚ), .circle ⟨1, true, 31, 13, none⟩ ⟨1, false, 22, 3, none⟩ ⟨1, true, 53, 35, none⟩ [] [(0, (1 : ℚ))] [(1, (3/4 : ℚ))]),
      ((1177/23629 : ℚ), .circle ⟨1, true, 32, 14, none⟩ ⟨1, false, 44, 26, none⟩ ⟨1, true, 77, 59, none⟩ [(0, (3 : ℚ))] [(1, (2 : ℚ))] [(1, (1/2 : ℚ))]),
      ((5447/118145 : ℚ), .circle ⟨1, true, 37, 19, none⟩ ⟨1, false, 44, 26, none⟩ ⟨1, true, 80, 62, none⟩ [] [(1, (1/2 : ℚ))] [(0, (1 : ℚ))]),
      ((793/118145 : ℚ), .circle ⟨1, true, 44, 26, none⟩ ⟨1, false, 11, 0, some (false, [(0, (5 : ℚ))])⟩ ⟨1, true, 57, 39, none⟩ [(0, (6 : ℚ))] [(1, (1/2 : ℚ))] [(1, (3/2 : ℚ))]),
      ((3154/23629 : ℚ), .circle ⟨1, true, 44, 26, none⟩ ⟨1, false, 23, 4, none⟩ ⟨1, true, 68, 50, none⟩ [(0, (3 : ℚ))] [(1, (3/2 : ℚ))] [(1, (3/2 : ℚ))]),
      ((4663/118145 : ℚ), .circle ⟨1, true, 44, 26, none⟩ ⟨1, false, 29, 11, none⟩ ⟨1, true, 75, 57, none⟩ [(0, (6 : ℚ))] [(1, (3/2 : ℚ))] [(1, (3/2 : ℚ))]),
      ((13863/118145 : ℚ), .circle ⟨1, true, 44, 26, none⟩ ⟨1, false, 44, 26, none⟩ ⟨1, true, 87, 69, none⟩ [] [(0, (2 : ℚ))] [(1, (3/2 : ℚ))]),
      ((3367/118145 : ℚ), .circle ⟨1, true, 44, 26, none⟩ ⟨1, false, 48, 30, none⟩ ⟨1, true, 93, 75, none⟩ [(0, (3 : ℚ))] [(1, (5/2 : ℚ))] [(1, (3/2 : ℚ))]),
      ((16433/118145 : ℚ), .circle ⟨1, true, 44, 26, none⟩ ⟨1, false, 51, 33, none⟩ ⟨1, true, 98, 80, none⟩ [(0, (6 : ℚ))] [(1, (3/2 : ℚ))] [(1, (3/2 : ℚ))]),
      ((5191/118145 : ℚ), .circle ⟨1, true, 44, 26, none⟩ ⟨1, false, 54, 36, none⟩ ⟨1, true, 98, 80, none⟩ [(0, (3/2 : ℚ))] [(1, (3/2 : ℚ))] [(1, (3/2 : ℚ))]),
      ((7095/23629 : ℚ), .circle ⟨1, true, 44, 26, none⟩ ⟨1, false, 55, 37, none⟩ ⟨1, true, 98, 80, none⟩ [] [(1, (3/2 : ℚ))] [(1, (3/2 : ℚ))]),
      ((793/118145 : ℚ), .circle ⟨1, true, 44, 26, none⟩ ⟨1, false, 57, 39, none⟩ ⟨1, true, 101, 83, none⟩ [] [] [(1, (3/2 : ℚ))]),
      ((1031/118145 : ℚ), .circle ⟨1, true, 44, 26, none⟩ ⟨1, false, 71, 53, none⟩ ⟨1, true, 116, 98, none⟩ [(0, (3 : ℚ))] [(1, (5/2 : ℚ))] [(1, (3/2 : ℚ))]),
      ((2518/118145 : ℚ), .circle ⟨1, true, 44, 26, none⟩ ⟨1, false, 79, 61, none⟩ ⟨1, true, 123, 105, none⟩ [(0, (1/2 : ℚ))] [] [(1, (3/2 : ℚ))]),
      ((5746/118145 : ℚ), .circle ⟨1, true, 46, 28, none⟩ ⟨1, false, 77, 59, none⟩ ⟨1, true, 123, 105, none⟩ [(0, (1/2 : ℚ))] [] [(1, (7/2 : ℚ))]),
      ((139/118145 : ℚ), .circle ⟨1, true, 47, 29, none⟩ ⟨1, false, 77, 59, none⟩ ⟨1, true, 123, 105, none⟩ [] [] [(1, (3 : ℚ))]),
      ((1031/118145 : ℚ), .circle ⟨1, true, 49, 31, none⟩ ⟨1, false, 22, 3, none⟩ ⟨1, true, 71, 53, none⟩ [] [] [(0, (1/4 : ℚ))]),
      ((345/23629 : ℚ), .circle ⟨1, true, 50, 32, none⟩ ⟨1, false, 1, 0, some (false, [(1, (2 : ℚ))])⟩ ⟨1, true, 53, 35, none⟩ [(1, (9/2 : ℚ))] [(0, (1 : ℚ))] [(0, (1/2 : ℚ))]),
      ((832/23629 : ℚ), .circle ⟨1, true, 51, 33, none⟩ ⟨1, false, 72, 54, none⟩ ⟨1, true, 123, 105, none⟩ [(0, (3/2 : ℚ))] [] [(1, (4 : ℚ))]),
      ((2756/118145 : ℚ), .circle ⟨1, true, 53, 35, none⟩ ⟨1, false, 70, 52, none⟩ ⟨1, true, 123, 105, none⟩ [(0, (3/2 : ℚ))] [] [(1, (1 : ℚ))]),
      ((345/23629 : ℚ), .circle ⟨1, true, 54, 36, none⟩ ⟨1, false, 47, 29, none⟩ ⟨1, true, 101, 83, none⟩ [(0, (3/2 : ℚ))] [] [(0, (1/2 : ℚ))]),
      ((4663/118145 : ℚ), .circle ⟨1, true, 68, 50, none⟩ ⟨1, false, 22, 3, none⟩ ⟨1, true, 93, 75, none⟩ [(0, (5/4 : ℚ))] [(1, (5/2 : ℚ))] [(0, (3/2 : ℚ))]),
      ((2035/23629 : ℚ), .circle ⟨1, true, 68, 50, none⟩ ⟨1, false, 47, 29, none⟩ ⟨1, true, 116, 98, none⟩ [(0, (3 : ℚ))] [(1, (5/2 : ℚ))] [(0, (3/2 : ℚ))]),
      ((2756/118145 : ℚ), .circle ⟨1, true, 72, 54, none⟩ ⟨1, false, 52, 34, none⟩ ⟨1, true, 123, 105, none⟩ [] [] [(0, (3/2 : ℚ))]),
      ((7237/118145 : ℚ), .circle ⟨1, true, 73, 55, none⟩ ⟨1, false, 23, 4, none⟩ ⟨1, true, 95, 77, none⟩ [] [(1, (3 : ℚ))] [(0, (3 : ℚ))]),
      ((2518/118145 : ℚ), .circle ⟨1, true, 76, 58, none⟩ ⟨1, false, 1, 0, some (false, [(1, (2 : ℚ))])⟩ ⟨1, true, 79, 61, none⟩ [(1, (19/4 : ℚ))] [] [(0, (7/4 : ℚ))]),
      ((1593/23629 : ℚ), .circle ⟨1, true, 81, 63, none⟩ ⟨1, false, 43, 25, none⟩ ⟨1, true, 123, 105, none⟩ [] [] [(0, (1 : ℚ))]),
      ((2756/118145 : ℚ), .circle ⟨1, true, 88, 70, none⟩ ⟨1, false, 36, 18, none⟩ ⟨1, true, 123, 105, none⟩ [] [] [(1, (1/2 : ℚ))]),
      ((832/23629 : ℚ), .circle ⟨1, true, 90, 72, none⟩ ⟨1, false, 1, 0, some (false, [(1, (2 : ℚ))])⟩ ⟨1, true, 92, 74, none⟩ [(0, (3/2 : ℚ))] [(1, (7 : ℚ))] [(0, (5/2 : ℚ))]),
      ((2756/118145 : ℚ), .circle ⟨1, true, 90, 72, none⟩ ⟨1, false, 34, 16, none⟩ ⟨1, true, 123, 105, none⟩ [] [] [(0, (5/2 : ℚ))]),
      ((16381/118145 : ℚ), .circle ⟨1, true, 91, 73, none⟩ ⟨1, false, 33, 15, none⟩ ⟨1, true, 123, 105, none⟩ [] [] [(0, (4 : ℚ))]),
      ((7237/118145 : ℚ), .circle ⟨1, true, 95, 77, none⟩ ⟨1, false, 29, 11, none⟩ ⟨1, true, 123, 105, none⟩ [] [] [(0, (3 : ℚ))]),
      ((23517/118145 : ℚ), .circle ⟨1, true, 98, 80, none⟩ ⟨1, false, 24, 5, none⟩ ⟨1, true, 123, 105, none⟩ [(1, (2 : ℚ))] [] [(0, (3/2 : ℚ))]),
      ((22376/118145 : ℚ), .circle ⟨1, true, 98, 80, none⟩ ⟨1, false, 26, 8, none⟩ ⟨1, true, 123, 105, none⟩ [] [] [(0, (3/2 : ℚ))]),
      ((2756/118145 : ℚ), .circle ⟨1, true, 106, 88, none⟩ ⟨1, false, 12, 0, some (false, [(0, (2 : ℚ))])⟩ ⟨1, true, 119, 101, none⟩ [(0, (3/2 : ℚ))] [(1, (1 : ℚ))] [(0, (1/2 : ℚ))]),
      ((1606/23629 : ℚ), .circle ⟨1, true, 108, 90, none⟩ ⟨1, false, 2, 0, some (false, [(0, (5/2 : ℚ))])⟩ ⟨1, true, 111, 93, none⟩ [(0, (3/2 : ℚ))] [(1, (7/2 : ℚ))] [(0, (7/2 : ℚ))]),
      ((11107/118145 : ℚ), .circle ⟨1, true, 108, 90, none⟩ ⟨1, false, 11, 0, some (false, [(0, (5 : ℚ))])⟩ ⟨1, true, 119, 101, none⟩ [(0, (3/2 : ℚ))] [(1, (1 : ℚ))] [(0, (7/2 : ℚ))]),
      ((11206/118145 : ℚ), .circle ⟨1, true, 118, 100, none⟩ ⟨1, false, 2, 0, some (false, [(0, (5/2 : ℚ))])⟩ ⟨1, true, 123, 105, none⟩ [(0, (1 : ℚ))] [] [(0, (1/2 : ℚ))]),
      ((199549/118145 : ℚ), .zpre 6 []),
      ((389129/236290 : ℚ), .zint 44 45 0 [] []),
      ((1 : ℚ), .birth 6 [(0, (4 : ℚ))]),
      ((102924/118145 : ℚ), .birth 7 [(0, (7/2 : ℚ))]),
      ((102924/118145 : ℚ), .birth 8 [(0, (3 : ℚ))]),
      ((102924/118145 : ℚ), .birth 9 [(0, (11/2 : ℚ))]),
      ((102924/118145 : ℚ), .birth 10 [(0, (5 : ℚ))]),
      ((102924/118145 : ℚ), .birth 11 [(0, (2 : ℚ))]),
      ((20557/23629 : ℚ), .birth 12 [(0, (7/4 : ℚ))]),
      ((101754/118145 : ℚ), .birth 13 [(0, (3/2 : ℚ))]),
      ((95869/118145 : ℚ), .birth 14 [(0, (6 : ℚ))]),
      ((83648/118145 : ℚ), .birth 15 [(0, (9/2 : ℚ))]),
      ((95869/118145 : ℚ), .birth 16 [(0, (3 : ℚ))]),
      ((95869/118145 : ℚ), .birth 17 [(0, (3/2 : ℚ))]),
      ((95869/118145 : ℚ), .birth 18 []),
      ((-15221/118145 : ℚ), .cond 87 []),
      ((-15221/118145 : ℚ), .cond 88 [(0, (3/2 : ℚ))]),
      ((-15221/118145 : ℚ), .cond 89 [(0, (3 : ℚ))]),
      ((-27442/118145 : ℚ), .cond 90 [(0, (9/2 : ℚ))]),
      ((-15221/118145 : ℚ), .cond 91 [(0, (6 : ℚ))]),
      ((-15221/118145 : ℚ), .cond 92 [(0, (9 : ℚ))]),
      ((-15221/118145 : ℚ), .cond 93 [(0, (9/2 : ℚ))]),
      ((-15221/118145 : ℚ), .cond 94 [(0, (19/4 : ℚ))]),
      ((-15221/118145 : ℚ), .cond 95 [(0, (5 : ℚ))]),
      ((-15221/118145 : ℚ), .cond 96 [(0, (11/2 : ℚ))]),
      ((-15221/118145 : ℚ), .cond 97 [(0, (3 : ℚ))]),
      ((-15221/118145 : ℚ), .cond 98 [(0, (7/2 : ℚ))]),
      ((-11206/118145 : ℚ), .cond 100 [(0, (3/2 : ℚ))]),
      ((25498/23629 : ℚ), .stail 105 []),
      ((130246/118145 : ℚ), .stail 106 [(0, (3/2 : ℚ))]),
      ((130246/118145 : ℚ), .stail 107 [(0, (3 : ℚ))]),
      ((149383/118145 : ℚ), .stail 108 [(0, (9/2 : ℚ))]),
      ((149383/118145 : ℚ), .stail 109 [(0, (6 : ℚ))]),
      ((149383/118145 : ℚ), .stail 110 [(0, (9 : ℚ))]),
      ((141353/118145 : ℚ), .stail 111 [(0, (9/2 : ℚ))]),
      ((141353/118145 : ℚ), .stail 112 [(0, (19/4 : ℚ))]),
      ((141353/118145 : ℚ), .stail 113 [(0, (5 : ℚ))]),
      ((141353/118145 : ℚ), .stail 114 [(0, (11/2 : ℚ))]),
      ((141353/118145 : ℚ), .stail 115 [(0, (3 : ℚ))]),
      ((130147/118145 : ℚ), .stail 116 [(0, (7/2 : ℚ))]),
      ((130147/118145 : ℚ), .stail 117 [(0, (4 : ℚ))]),
      ((141353/118145 : ℚ), .stail 118 [(0, (3/2 : ℚ))]),
      ((25498/23629 : ℚ), .stail 119 [(0, (2 : ℚ))]),
      ((25498/23629 : ℚ), .stail 120 [(0, (5 : ℚ))]),
      ((25498/23629 : ℚ), .stail 121 [(0, (21/4 : ℚ))]),
      ((25498/23629 : ℚ), .stail 122 [(0, (11/2 : ℚ))]),
      ((-11206/118145 : ℚ), .sym 4 5 100 101 [(0, (1/2 : ℚ))]),
      ((-12221/118145 : ℚ), .sym 15 16 90 91 [(0, (7/2 : ℚ))]),
      ((3594/118145 : ℚ), .sym 19 23 83 87 []),
      ((11627/118145 : ℚ), .sym 23 24 82 83 [(1, (1/2 : ℚ))]),
      ((-2518/118145 : ℚ), .sym 26 27 79 80 [(0, (1 : ℚ))]),
      ((12931/118145 : ℚ), .sym 36 37 69 70 [(1, (2 : ℚ))]),
      ((2518/118145 : ℚ), .sym 44 45 61 62 []),
      ((-11397/118145 : ℚ), .sym 47 51 55 59 [(0, (3 : ℚ))])] }
theorem a59ws_000_ok : a59ws_000.ok = true :=
  CJfamg.ScalarFast.ok_of _ (by decide +kernel)

/-- `intervals/near_core_right_point.json` -/
def a59ws_001 : PCert :=
  { d := (167/400 : ℚ),
    dom := [⟨(-1/6 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(7/40 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩],
    pts := [⟨(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (-3/2 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (-5/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(101/800 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(1/20 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(233/400 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (-5/2 : ℚ), (0 : ℚ)⟩, ⟨(167/400 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(699/800 : ℚ), (0 : ℚ), (-9/2 : ℚ), (0 : ℚ)⟩, ⟨(633/800 : ℚ), (0 : ℚ), (-4 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (-3/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-5 : ℚ), (0 : ℚ)⟩, ⟨(3/4 : ℚ), (0 : ℚ), (-7/2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (-1/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(101/800 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(233/400 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (-3/2 : ℚ), (0 : ℚ)⟩, ⟨(167/400 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(699/800 : ℚ), (0 : ℚ), (-7/2 : ℚ), (0 : ℚ)⟩, ⟨(633/800 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (1/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-4 : ℚ), (0 : ℚ)⟩, ⟨(3/4 : ℚ), (0 : ℚ), (-5/2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (5 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (3/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(101/800 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(233/400 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(167/400 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(699/800 : ℚ), (0 : ℚ), (-5/2 : ℚ), (0 : ℚ)⟩, ⟨(633/800 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (5/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ)⟩, ⟨(3/4 : ℚ), (0 : ℚ), (-3/2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (6 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (7/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(101/800 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(233/400 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(167/400 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(699/800 : ℚ), (0 : ℚ), (-3/2 : ℚ), (0 : ℚ)⟩, ⟨(633/800 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (9/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ)⟩, ⟨(3/4 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (7 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (11/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(101/800 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(233/400 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(167/400 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(699/800 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(633/800 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (13/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)⟩, ⟨(3/4 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (5 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (8 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (15/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(101/800 : ℚ), (0 : ℚ), (9/2 : ℚ), (0 : ℚ)⟩, ⟨(233/400 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (5/2 : ℚ), (0 : ℚ)⟩, ⟨(167/400 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(699/800 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)⟩, ⟨(633/800 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (17/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (9/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, ⟨(3/4 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (9/2 : ℚ), (0 : ℚ)⟩, ⟨(0 : ℚ), (0 : ℚ), (6 : ℚ), (0 : ℚ)⟩, ⟨(-1/2 : ℚ), (0 : ℚ), (9 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (9/2 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (19/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (5 : ℚ), (0 : ℚ)⟩, ⟨(101/800 : ℚ), (0 : ℚ), (11/2 : ℚ), (0 : ℚ)⟩, ⟨(233/400 : ℚ), (0 : ℚ), (3 : ℚ), (0 : ℚ)⟩, ⟨(1/2 : ℚ), (0 : ℚ), (7/2 : ℚ), (0 : ℚ)⟩, ⟨(167/400 : ℚ), (0 : ℚ), (4 : ℚ), (0 : ℚ)⟩, ⟨(699/800 : ℚ), (0 : ℚ), (3/2 : ℚ), (0 : ℚ)⟩, ⟨(633/800 : ℚ), (0 : ℚ), (2 : ℚ), (0 : ℚ)⟩, ⟨(233/800 : ℚ), (0 : ℚ), (5 : ℚ), (0 : ℚ)⟩, ⟨(1/4 : ℚ), (0 : ℚ), (21/4 : ℚ), (0 : ℚ)⟩, ⟨(167/800 : ℚ), (0 : ℚ), (11/2 : ℚ), (0 : ℚ)⟩, ⟨(1 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)⟩],
    ord := [[(0, (3 : ℚ))], [(1, (9/2 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (3 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (3 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(1, (9/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3 : ℚ))], [(1, (9/2 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (3 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(1, (9/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3 : ℚ))], [(1, (9/2 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (3 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(1, (9/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3 : ℚ))], [(1, (9/2 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (3 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(1, (9/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3 : ℚ))], [(1, (9/2 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (3 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(1, (9/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3 : ℚ))], [(1, (9/2 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (3 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(1, (9/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3/2 : ℚ))], [(0, (3 : ℚ))], [(1, (9/2 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (1/2 : ℚ))], [(1, (5/2 : ℚ))], [(0, (1/2 : ℚ))], [(0, (3 : ℚ))], [(0, (1/4 : ℚ))], [(0, (1/4 : ℚ))], [(1, (9/2 : ℚ))]],
    iA := 0, iT := 19, iD := 45, last := false, n := 0, iY := 0, iSL := 0, density := 0, bound := (86871/444400 : ℚ), zp := some ⟨(1/20 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩, pres := some (⟨(1/2 : ℚ), (0 : ℚ), (-1/2 : ℚ), (0 : ℚ)⟩, ⟨(167/400 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)⟩),
    rows := [
      ((50/1111 : ℚ), .nonneg false 0),
      ((1 : ℚ), .incl 0),
      ((1 : ℚ), .incl 1),
      ((1 : ℚ), .incl 2),
      ((1 : ℚ), .incl 3),
      ((741/1111 : ℚ), .nonneg false 4),
      ((1120/1111 : ℚ), .incl 4),
      ((750/1111 : ℚ), .nonneg false 5),
      ((1 : ℚ), .incl 5),
      ((719/1111 : ℚ), .nonneg false 7),
      ((50/1111 : ℚ), .nonneg false 15),
      ((50/1111 : ℚ), .nonneg false 18),
      ((35/202 : ℚ), .incl 19),
      ((35/202 : ℚ), .incl 20),
      ((35/202 : ℚ), .incl 21),
      ((35/202 : ℚ), .incl 22),
      ((35/202 : ℚ), .incl 23),
      ((103/2222 : ℚ), .incl 26),
      ((2/101 : ℚ), .incl 27),
      ((2/101 : ℚ), .incl 28),
      ((18/1111 : ℚ), .incl 29),
      ((4/1111 : ℚ), .incl 34),
      ((4/1111 : ℚ), .incl 35),
      ((4/1111 : ℚ), .incl 36),
      ((1055/2222 : ℚ), .incl 37),
      ((1055/2222 : ℚ), .incl 38),
      ((1073/2222 : ℚ), .incl 39),
      ((1073/2222 : ℚ), .incl 40),
      ((1091/2222 : ℚ), .incl 41),
      ((1091/2222 : ℚ), .incl 42),
      ((67/1111 : ℚ), .box true 44),
      ((307/1111 : ℚ), .incl 52),
      ((307/1111 : ℚ), .incl 54),
      ((1469/2222 : ℚ), .incl 62),
      ((4/1111 : ℚ), .incl 72),
      ((4/1111 : ℚ), .incl 73),
      ((4/1111 : ℚ), .incl 74),
      ((2/101 : ℚ), .incl 75),
      ((2/101 : ℚ), .incl 76),
      ((307/2222 : ℚ), .incl 79),
      ((17/101 : ℚ), .incl 80),
      ((35/202 : ℚ), .incl 81),
      ((18/1111 : ℚ), .shift 1 false true 11 12 29 30),
      ((217/2222 : ℚ), .shift 1 false false 43 44 61 62),
      ((315/2222 : ℚ), .shift 1 false false 44 45 62 63),
      ((1469/2222 : ℚ), .shift 1 true true 44 45 62 63),
      ((873/2222 : ℚ), .refl false 43 44 44 45 [(1, (1/2 : ℚ))]),
      ((113/1111 : ℚ), .refl true 26 27 79 80 [(0, (1 : ℚ))]),
      ((1567/2222 : ℚ), .refl true 43 44 62 63 [(0, (1/2 : ℚ))]),
      ((9/1111 : ℚ), .refl true 65 69 37 41 [(0, (2 : ℚ))]),
      ((113/1111 : ℚ), .refl true 80 81 25 26 [(1, (2 : ℚ))]),
      ((9/1111 : ℚ), .refl true 99 100 5 7 [(1, (1/2 : ℚ))]),
      ((18/1111 : ℚ), .refl true 101 105 0 4 []),
      ((375/1111 : ℚ), .dil 2 false 4 8 9 15),
      ((18/1111 : ℚ), .dil 2 true 23 26 45 51),
      ((31/101 : ℚ), .pres false true 23 25 37 39 [] []),
      ((368/1111 : ℚ), .pres true false 39 43 19 23 [] []),
      ((9/1111 : ℚ), .pres true false 41 43 19 21 [] []),
      ((325/1111 : ℚ), .circle ⟨1, false, 9, 0, some (false, [(0, (3 : ℚ))])⟩ ⟨1, false, 25, 7, none⟩ ⟨1, false, 33, 15, none⟩ [] [(0, (4 : ℚ))] []),
      ((18/1111 : ℚ), .circle ⟨1, false, 11, 0, some (false, [(0, (5 : ℚ))])⟩ ⟨1, false, 43, 25, none⟩ ⟨1, false, 57, 39, none⟩ [(0, (13/2 : ℚ))] [(1, (3/2 : ℚ))] []),
      ((619/2222 : ℚ), .circle ⟨1, false, 25, 7, none⟩ ⟨1, false, 27, 9, none⟩ ⟨1, false, 51, 33, none⟩ [] [(0, (3 : ℚ))] []),
      ((81/2222 : ℚ), .circle ⟨1, false, 25, 7, none⟩ ⟨1, false, 55, 37, none⟩ ⟨1, false, 79, 61, none⟩ [] [(1, (1 : ℚ))] []),
      ((31/2222 : ℚ), .circle ⟨1, false, 26, 8, none⟩ ⟨1, false, 26, 8, none⟩ ⟨1, false, 51, 33, none⟩ [] [(0, (3 : ℚ))] []),
      ((18/1111 : ℚ), .circle ⟨1, false, 27, 9, none⟩ ⟨1, false, 43, 25, none⟩ ⟨1, false, 69, 51, none⟩ [] [(0, (2 : ℚ))] []),
      ((23/202 : ℚ), .circle ⟨1, false, 27, 9, none⟩ ⟨1, false, 55, 37, none⟩ ⟨1, false, 81, 63, none⟩ [] [(1, (2 : ℚ))] []),
      ((18/1111 : ℚ), .circle ⟨1, false, 30, 12, none⟩ ⟨1, false, 43, 25, none⟩ ⟨1, false, 75, 57, none⟩ [(0, (7/2 : ℚ))] [(1, (5/2 : ℚ))] []),
      ((49/2222 : ℚ), .circle ⟨1, false, 44, 26, none⟩ ⟨1, false, 44, 26, none⟩ ⟨1, false, 87, 69, none⟩ [] [(0, (1 : ℚ))] []),
      ((160/1111 : ℚ), .circle ⟨1, true, 33, 15, none⟩ ⟨1, false, 91, 73, none⟩ ⟨1, true, 123, 105, none⟩ [] [] [(1, (5 : ℚ))]),
      ((47/101 : ℚ), .circle ⟨1, true, 37, 19, none⟩ ⟨1, false, 43, 25, none⟩ ⟨1, true, 79, 61, none⟩ [] [] [(0, (1 : ℚ))]),
      ((9/1111 : ℚ), .circle ⟨1, true, 39, 21, none⟩ ⟨1, false, 83, 65, none⟩ ⟨1, true, 123, 105, none⟩ [(0, (1/2 : ℚ))] [] [(1, (1/2 : ℚ))]),
      ((2/11 : ℚ), .circle ⟨1, true, 43, 25, none⟩ ⟨1, false, 27, 9, none⟩ ⟨1, true, 69, 51, none⟩ [] [(0, (3 : ℚ))] [(1, (2 : ℚ))]),
      ((18/1111 : ℚ), .circle ⟨1, true, 43, 25, none⟩ ⟨1, false, 47, 29, none⟩ ⟨1, true, 93, 75, none⟩ [(0, (13/2 : ℚ))] [(1, (5/2 : ℚ))] [(1, (2 : ℚ))]),
      ((45/2222 : ℚ), .circle ⟨1, true, 43, 25, none⟩ ⟨1, false, 81, 63, none⟩ ⟨1, true, 123, 105, none⟩ [] [] [(1, (2 : ℚ))]),
      ((18/1111 : ℚ), .circle ⟨1, true, 44, 26, none⟩ ⟨1, false, 65, 47, none⟩ ⟨1, true, 111, 93, none⟩ [(0, (6 : ℚ))] [(1, (7/2 : ℚ))] [(1, (3/2 : ℚ))]),
      ((285/2222 : ℚ), .circle ⟨1, true, 45, 27, none⟩ ⟨1, false, 43, 25, none⟩ ⟨1, true, 87, 69, none⟩ [] [(0, (2 : ℚ))] [(1, (1 : ℚ))]),
      ((167/1111 : ℚ), .circle ⟨1, true, 51, 33, none⟩ ⟨1, false, 73, 55, none⟩ ⟨1, true, 123, 105, none⟩ [] [] [(1, (4 : ℚ))]),
      ((9/2222 : ℚ), .circle ⟨1, true, 63, 45, none⟩ ⟨1, false, 61, 43, none⟩ ⟨1, true, 123, 105, none⟩ [] [] []),
      ((4/101 : ℚ), .circle ⟨1, true, 69, 51, none⟩ ⟨1, false, 27, 9, none⟩ ⟨1, true, 99, 81, none⟩ [(0, (6 : ℚ))] [(1, (2 : ℚ))] [(1, (3 : ℚ))]),
      ((1341/2222 : ℚ), .circle ⟨1, true, 79, 61, none⟩ ⟨1, false, 45, 27, none⟩ ⟨1, true, 123, 105, none⟩ [] [] []),
      ((7/1111 : ℚ), .circle ⟨1, true, 91, 73, none⟩ ⟨1, false, 33, 15, none⟩ ⟨1, true, 123, 105, none⟩ [] [] [(0, (4 : ℚ))]),
      ((53/1111 : ℚ), .circle ⟨1, true, 99, 81, none⟩ ⟨1, false, 25, 7, none⟩ ⟨1, true, 123, 105, none⟩ [] [] [(0, (2 : ℚ))]),
      ((9/1111 : ℚ), .circle ⟨1, true, 101, 83, none⟩ ⟨1, false, 23, 4, none⟩ ⟨1, true, 123, 105, none⟩ [] [] []),
      ((50/1111 : ℚ), .circle ⟨1, true, 106, 88, none⟩ ⟨1, false, 1, 0, some (false, [(1, (2 : ℚ))])⟩ ⟨1, true, 108, 90, none⟩ [] [(1, (7/2 : ℚ))] [(0, (1/2 : ℚ))]),
      ((1861/1111 : ℚ), .zpre 6 []),
      ((1 : ℚ), .birth 6 [(0, (4 : ℚ))]),
      ((1 : ℚ), .birth 7 [(0, (7/2 : ℚ))]),
      ((1 : ℚ), .birth 8 [(0, (3 : ℚ))]),
      ((1 : ℚ), .birth 9 [(0, (11/2 : ℚ))]),
      ((1 : ℚ), .birth 10 [(0, (5 : ℚ))]),
      ((1 : ℚ), .birth 11 [(0, (2 : ℚ))]),
      ((1 : ℚ), .birth 12 [(0, (7/4 : ℚ))]),
      ((1 : ℚ), .birth 13 [(0, (3/2 : ℚ))]),
      ((1 : ℚ), .birth 14 [(0, (6 : ℚ))]),
      ((944/1111 : ℚ), .birth 15 [(0, (9/2 : ℚ))]),
      ((894/1111 : ℚ), .birth 16 [(0, (3 : ℚ))]),
      ((894/1111 : ℚ), .birth 17 [(0, (3/2 : ℚ))]),
      ((944/1111 : ℚ), .birth 18 []),
      ((-167/1111 : ℚ), .cond 87 []),
      ((-217/1111 : ℚ), .cond 88 [(0, (3/2 : ℚ))]),
      ((-217/1111 : ℚ), .cond 89 [(0, (3 : ℚ))]),
      ((-167/1111 : ℚ), .cond 90 [(0, (9/2 : ℚ))]),
      ((9/1111 : ℚ), .cond 100 [(0, (3/2 : ℚ))]),
      ((2241/2222 : ℚ), .stail 105 []),
      ((2341/2222 : ℚ), .stail 106 [(0, (3/2 : ℚ))]),
      ((2341/2222 : ℚ), .stail 107 [(0, (3 : ℚ))]),
      ((2241/2222 : ℚ), .stail 108 [(0, (9/2 : ℚ))]),
      ((2241/2222 : ℚ), .stail 109 [(0, (6 : ℚ))]),
      ((2241/2222 : ℚ), .stail 110 [(0, (9 : ℚ))]),
      ((2205/2222 : ℚ), .stail 111 [(0, (9/2 : ℚ))]),
      ((2205/2222 : ℚ), .stail 112 [(0, (19/4 : ℚ))]),
      ((2205/2222 : ℚ), .stail 113 [(0, (5 : ℚ))]),
      ((2205/2222 : ℚ), .stail 114 [(0, (11/2 : ℚ))]),
      ((2205/2222 : ℚ), .stail 115 [(0, (3 : ℚ))]),
      ((2205/2222 : ℚ), .stail 116 [(0, (7/2 : ℚ))]),
      ((2205/2222 : ℚ), .stail 117 [(0, (4 : ℚ))]),
      ((2205/2222 : ℚ), .stail 118 [(0, (3/2 : ℚ))]),
      ((2205/2222 : ℚ), .stail 119 [(0, (2 : ℚ))]),
      ((2205/2222 : ℚ), .stail 120 [(0, (5 : ℚ))]),
      ((2205/2222 : ℚ), .stail 121 [(0, (21/4 : ℚ))]),
      ((2205/2222 : ℚ), .stail 122 [(0, (11/2 : ℚ))]),
      ((9/1111 : ℚ), .sym 4 5 100 101 [(0, (1/2 : ℚ))]),
      ((-7/1111 : ℚ), .sym 15 16 90 91 [(0, (7/2 : ℚ))]),
      ((-57/1111 : ℚ), .sym 16 17 89 90 [(0, (2 : ℚ))]),
      ((-57/1111 : ℚ), .sym 17 18 88 89 [(0, (1/2 : ℚ))]),
      ((-7/1111 : ℚ), .sym 18 19 87 88 [(1, (1 : ℚ))]),
      ((271/2222 : ℚ), .sym 19 23 83 87 []),
      ((289/2222 : ℚ), .sym 23 24 82 83 [(1, (1/2 : ℚ))]),
      ((-48/1111 : ℚ), .sym 24 25 81 82 [(0, (2 : ℚ))]),
      ((-293/2222 : ℚ), .sym 25 26 80 81 [(0, (3/2 : ℚ))]),
      ((-2/101 : ℚ), .sym 29 33 73 77 [(0, (4 : ℚ))]),
      ((-15/1111 : ℚ), .sym 33 34 72 73 [(0, (5/2 : ℚ))]),
      ((-1/101 : ℚ), .sym 34 35 71 72 [(0, (1 : ℚ))]),
      ((-1/101 : ℚ), .sym 35 36 70 71 [(1, (1/2 : ℚ))]),
      ((-1/101 : ℚ), .sym 36 37 69 70 [(1, (2 : ℚ))]),
      ((-9/2222 : ℚ), .sym 37 41 65 69 [(1, (1 : ℚ))]),
      ((9/2222 : ℚ), .sym 41 42 64 65 [(1, (3/2 : ℚ))]),
      ((9/2222 : ℚ), .sym 42 43 63 64 [(0, (1 : ℚ))]),
      ((307/2222 : ℚ), .sym 45 46 60 61 [(0, (5/2 : ℚ))]),
      ((307/2222 : ℚ), .sym 46 47 59 60 [(0, (2 : ℚ))]),
      ((307/2222 : ℚ), .sym 47 51 55 59 [(0, (3 : ℚ))]),
      ((-307/2222 : ℚ), .sym 51 52 54 55 [(0, (3/2 : ℚ))]),
      ((307/2222 : ℚ), .sym 52 53 53 54 [])] }
theorem a59ws_001_ok : a59ws_001.ok = true :=
  CJfamg.ScalarFast.ok_of _ (by decide +kernel)


end Leanify.ScalarR4.Data
end

section
-- from `Leanify.ScalarR4.A59`
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set

namespace Leanify.ScalarR4
open Erdos361.W0Contract

/-- A one-parameter certificate applied at `y = τ`, with its source premises supplied. -/
theorem tcert_apply {M : Set ℝ} {τ a : ℝ} (W : WCtx M τ a) (haτ : a ≤ τ) (c : PCert)
    (hok : c.ok = true) (hl : c.last = false) (hden : c.density = 0)
    (hwin : c.win = false) (hth : c.third = 0)
    (hD : domHolds c.dom a τ τ)
    (hzp : ∀ v, c.zp = some v → ivm M 0 (v.ev a τ τ) = 0)
    (hzi : ∀ q ∈ c.zints, ivm M (q.1.ev a τ τ) (q.2.ev a τ τ) = 0)
    (hpr : ∀ p, c.pres = some p → ∃ x ∈ M, p.1.ev a τ τ ≤ x ∧ x ≤ p.2.ev a τ τ) :
    intervalMass M c.d + intervalMass (Jset M) c.d ≤ c.bound :=
  PCert.sound c hok
    { W := W, ymem := W.C.τmem, ay := haτ
      ylast := fun h => by rw [hl] at h; cases h
      sparse := fun h => by rw [hden] at h; cases h
      dense := fun h => by rw [hden] at h; cases h
      zpF := hzp, zintF := hzi, presF := hpr
      denseS := fun h => by rw [hden] at h; cases h
      winF := fun h => by rw [h] at hwin; cases hwin
      thirdF := fun h => by omega } hD

theorem WCtx.ivm0_small {M : Set ℝ} {τ a : ℝ} (W : WCtx M τ a) {s : ℝ} (hs : s ≤ a) :
    ivm M 0 s = 0 := W.F_small hs

theorem ivm_empty {X : Set ℝ} {u v : ℝ} (h : ¬ ∃ x ∈ X, u ≤ x ∧ x ≤ v) : ivm X u v = 0 := by
  have : X ∩ Icc u v = ∅ := by
    ext x; simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false]
    rintro ⟨hx, h1, h2⟩; exact h ⟨x, hx, h1, h2⟩
  unfold ivm; rw [this, measure_empty]; rfl

/-- `τ`-interval domains. -/
theorem domHolds_tau {l h : ℚ} {a t y : ℝ} (h1 : 0 ≤ (l : ℝ) + t) (h2 : 0 ≤ (h : ℝ) - t) :
    domHolds [⟨l, 0, 1, 0⟩, ⟨h, 0, -1, 0⟩] a t y := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> simp [Aff.ev] <;> linarith

section
variable {M : Set ℝ} {τ a : ℝ} (W : WCtx M τ a)
include W

/-- The analytic box `a ≥ d/2` of the upper range (`THEOREM.md` (7.1)): `V(d) ≤ 27/140`. -/
theorem WCtx.a59_half (haτ : a ≤ τ) (hτd : τ < 59 / 140) (ha : 59 / 280 ≤ a)
    (hτ : 7 / 40 ≤ τ) :
    intervalMass M (59 / 140) + intervalMass (Jset M) (59 / 140) ≤ 27 / 140 := by
  have ha0 := W.apos
  have hF1 := W.F_split (59 / 140 : ℝ)
  have hF0 : intervalMass M ((59 / 140 : ℝ) - a) = 0 := W.F_small (by linarith)
  have hT1 := W.T_split (59 / 140 : ℝ)
  have hT0 : intervalMass (Jset M) ((59 / 140 : ℝ) - a) = 0 := W.T_small (by linarith)
  have hTF := W.T_le_F (59 / 140 : ℝ)
  have key : 2 * intervalMass M (59 / 140 : ℝ) + intervalMass (Jset M) (59 / 140 : ℝ) ≤ 81 / 280 := by
    rcases le_total a (81 / 280) with h | h
    · have hw := W.C.Q_word_budget W.amem W.apos (z := (59 / 140 : ℝ)) hτd.le (by linarith) [(59 / 140 : ℝ), (59 / 140 : ℝ)]
        (by intro s hs; simp at hs; linarith)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hw
      have : max 0 ((59 / 140 : ℝ) + ((59 / 140 : ℝ) + (59 / 140 : ℝ)) - (1 + a)) ≤ max 0 (37 / 140 - a) :=
        max_le_max le_rfl (by linarith)
      have hm : a + max 0 (37 / 140 - a) ≤ 81 / 280 := by
        simp only [max_def]; split_ifs <;> linarith
      linarith
    · have hr := W.orefl_le true true false (by decide) (σ := 0) W.C.zero (pi := τ) (pj := (59 / 140 : ℝ))
        (L := 1 - (59 / 140 : ℝ)) (R := 2 * (59 / 140 : ℝ)) (by norm_num) (ℓ := 1) le_rfl (by simp) (by simp; linarith)
      have hdl := W.dil_le false (u := a) (v := (59 / 140 : ℝ)) (ℓ := 2) (by norm_num)
      simp only [Xk, ↓reduceIte, Bool.false_eq_true, Nat.cast_one, one_mul, Nat.cast_ofNat] at hr hdl
      have hmono := ivm_mono_int M (u := 2 * a) (v := 2 * (59 / 140 : ℝ)) (u' := 1 - (59 / 140 : ℝ)) (v' := 2 * (59 / 140 : ℝ))
        (by linarith) le_rfl
      have hs1 := ivm_split W.Mm (u := 0) (v := a) (w := (59 / 140 : ℝ)) ha0.le (by linarith)
      have hs2 := ivm_split W.Jm (u := 0) (v := τ) (w := (59 / 140 : ℝ)) W.C.τpos.le hτd.le
      have h0 : ivm M 0 a = 0 := W.F_small le_rfl
      have h0' : ivm (Jset M) 0 τ = 0 := W.birth_null le_rfl
      have e1 : intervalMass M (59 / 140 : ℝ) = ivm M 0 (59 / 140 : ℝ) := rfl
      have e2 : intervalMass (Jset M) (59 / 140 : ℝ) = ivm (Jset M) 0 (59 / 140 : ℝ) := rfl
      norm_num at hr hmono ⊢
      linarith
  linarith

end

/-- The analytic box pays. -/
theorem a59up_half_pays : Pays (59 / 140) (1 / 5) Data.a59up_half := by
  intro M τ a W haτ hτd hD
  have g0 := hD ⟨(-59/280 : ℚ), 1, 0, 0⟩ (by simp [Data.a59up_half])
  have g2 := hD ⟨(-7/40 : ℚ), 0, 1, 0⟩ (by simp [Data.a59up_half])
  simp [Aff.ev] at g0 g2
  have hτd' : τ < 59 / 140 := by have := hτd; push_cast at this; linarith
  have := W.a59_half haτ hτd' (by linarith) (by linarith)
  push_cast; linarith

/-- Lower right range `4/25 ≤ τ ≤ 1/6`: zero right interval, or an actual right point. -/
theorem a59_lower_right : A59Branch fun a τ => 4 / 25 ≤ τ ∧ τ ≤ 1 / 6 ∧ τ ≤ 2 * a := by
  intro M τ a W haτ hτd ⟨h1, h2, h3⟩ hT
  unfold Tset
  have hzp : ∀ c : PCert, c.zp = some ⟨0, 0, 1 / 2, 0⟩ →
      ∀ v, c.zp = some v → ivm M 0 (v.ev a τ τ) = 0 := by
    intro c hc v hv
    rw [hc, Option.some.injEq] at hv; subst hv
    simp only [Aff.ev]; push_cast
    exact W.ivm0_small (by linarith)
  by_cases hx : ∃ x ∈ M, 1 / 2 - τ / 2 ≤ x ∧ x ≤ 59 / 140
  · have := tcert_apply W haτ Data.a59lr_001 Data.a59lr_001_ok rfl rfl rfl rfl
      (by rw [show Data.a59lr_001.dom = [⟨-4/25, 0, 1, 0⟩, ⟨1/6, 0, -1, 0⟩] from rfl]
          exact domHolds_tau (by push_cast; linarith) (by push_cast; linarith))
      (hzp _ rfl) (by rw [show Data.a59lr_001.zints = [] from rfl]; simp)
      (by
        rw [show Data.a59lr_001.pres = some (⟨1/2, 0, -1/2, 0⟩, ⟨59/140, 0, 0, 0⟩) from rfl]
        rintro p hp; rw [Option.some.injEq] at hp; subst hp
        obtain ⟨x, hx, hx1, hx2⟩ := hx
        exact ⟨x, hx, by simp [Aff.ev]; linarith, by simp [Aff.ev]; linarith⟩)
    rw [show Data.a59lr_001.d = 59 / 140 from rfl,
      show Data.a59lr_001.bound = 757817 / 3803520 from rfl] at this
    push_cast at this; linarith
  · have := tcert_apply W haτ Data.a59lr_000 Data.a59lr_000_ok rfl rfl rfl rfl
      (by rw [show Data.a59lr_000.dom = [⟨-4/25, 0, 1, 0⟩, ⟨1/6, 0, -1, 0⟩] from rfl]
          exact domHolds_tau (by push_cast; linarith) (by push_cast; linarith))
      (hzp _ rfl)
      (by
        rw [show Data.a59lr_000.zints = [(⟨1/2, 0, -1/2, 0⟩, ⟨59/140, 0, 0, 0⟩)] from rfl]
        intro q hq; simp only [List.mem_singleton] at hq; subst hq
        apply ivm_empty; simp only [Aff.ev]; push_cast
        intro ⟨x, hxM, hx1, hx2⟩; exact hx ⟨x, hxM, by linarith, by linarith⟩)
      (by rw [show Data.a59lr_000.pres = none from rfl]; simp)
    rw [show Data.a59lr_000.d = 59 / 140 from rfl, show Data.a59lr_000.bound = 1 / 5 from rfl] at this
    push_cast at this; linarith

/-- Middle range `1/6 ≤ τ ≤ 7/40`, `a ≥ 9/80`: actual point in the old-anchor tail, or a null
tail and the W* right-point dichotomy at `167/400`. -/
theorem a59_middle : A59Branch fun a τ => 1 / 6 ≤ τ ∧ τ ≤ 7 / 40 ∧ 9 / 80 ≤ a := by
  intro M τ a W haτ hτd ⟨h1, h2, h3⟩ hT
  unfold Tset
  have hzp : ∀ (c : PCert) (z : ℚ), (z : ℝ) ≤ a → c.zp = some ⟨z, 0, 0, 0⟩ →
      ∀ v, c.zp = some v → ivm M 0 (v.ev a τ τ) = 0 := by
    intro c z hz hc v hv
    rw [hc, Option.some.injEq] at hv; subst hv
    simp only [Aff.ev]; push_cast
    exact W.ivm0_small (by linarith)
  have hdom : ∀ c : PCert, c.dom = [⟨-1/6, 0, 1, 0⟩, ⟨7/40, 0, -1, 0⟩] → domHolds c.dom a τ τ := by
    intro c hc; rw [hc]; exact domHolds_tau (by push_cast; linarith) (by push_cast; linarith)
  by_cases hx : ∃ x ∈ M, 167 / 400 ≤ x ∧ x ≤ 59 / 140
  · have := tcert_apply W haτ Data.a59mp_000 Data.a59mp_000_ok rfl rfl rfl rfl (hdom _ rfl)
      (hzp _ (9 / 80) (by push_cast; linarith) rfl)
      (by rw [show Data.a59mp_000.zints = [] from rfl]; simp)
      (by
        rw [show Data.a59mp_000.pres = some (⟨167/400, 0, 0, 0⟩, ⟨59/140, 0, 0, 0⟩) from rfl]
        rintro p hp; rw [Option.some.injEq] at hp; subst hp
        obtain ⟨x, hx, hx1, hx2⟩ := hx
        exact ⟨x, hx, by simp [Aff.ev]; linarith, by simp [Aff.ev]; linarith⟩)
    rw [show Data.a59mp_000.d = 59 / 140 from rfl,
      show Data.a59mp_000.bound = 29177 / 147140 from rfl] at this
    push_cast at this; linarith
  -- null tail: `V(59/140) = V(167/400)`
  have hnull : ivm M (167 / 400) (59 / 140) = 0 := ivm_empty hx
  have hs1 := ivm_split W.Mm (u := 0) (v := 167 / 400) (w := 59 / 140) (by norm_num) (by norm_num)
  have hs2 := ivm_split W.Jm (u := 0) (v := 167 / 400) (w := 59 / 140) (by norm_num) (by norm_num)
  have hJ := ivm_mono_set (Jset_subset W.C.toMon) (167 / 400 : ℝ) (59 / 140)
  have hJ0 := ivm_nonneg (Jset M) (167 / 400 : ℝ) (59 / 140)
  have e1 : intervalMass M (59 / 140) = ivm M 0 (59 / 140) := rfl
  have e2 : intervalMass (Jset M) (59 / 140) = ivm (Jset M) 0 (59 / 140) := rfl
  have e3 : intervalMass M (167 / 400) = ivm M 0 (167 / 400) := rfl
  have e4 : intervalMass (Jset M) (167 / 400) = ivm (Jset M) 0 (167 / 400) := rfl
  suffices hW : intervalMass M (167 / 400) + intervalMass (Jset M) (167 / 400) ≤ 1 / 5 by
    linarith
  by_cases hy : ∃ x ∈ M, 1 / 2 - τ / 2 ≤ x ∧ x ≤ 167 / 400
  · have := tcert_apply W haτ Data.a59ws_001 Data.a59ws_001_ok rfl rfl rfl rfl (hdom _ rfl)
      (hzp _ (1 / 20) (by push_cast; linarith) rfl)
      (by rw [show Data.a59ws_001.zints = [] from rfl]; simp)
      (by
        rw [show Data.a59ws_001.pres = some (⟨1/2, 0, -1/2, 0⟩, ⟨167/400, 0, 0, 0⟩) from rfl]
        rintro p hp; rw [Option.some.injEq] at hp; subst hp
        obtain ⟨x, hx, hx1, hx2⟩ := hy
        exact ⟨x, hx, by simp [Aff.ev]; linarith, by simp [Aff.ev]; linarith⟩)
    rw [show Data.a59ws_001.d = 167 / 400 from rfl,
      show Data.a59ws_001.bound = 86871 / 444400 from rfl] at this
    push_cast at this; linarith
  · have := tcert_apply W haτ Data.a59ws_000 Data.a59ws_000_ok rfl rfl rfl rfl (hdom _ rfl)
      (hzp _ (1 / 20) (by push_cast; linarith) rfl)
      (by
        rw [show Data.a59ws_000.zints = [(⟨1/2, 0, -1/2, 0⟩, ⟨167/400, 0, 0, 0⟩)] from rfl]
        intro q hq; simp only [List.mem_singleton] at hq; subst hq
        apply ivm_empty; simp only [Aff.ev]; push_cast
        intro ⟨x, hxM, hx1, hx2⟩; exact hy ⟨x, hxM, by linarith, by linarith⟩)
      (by rw [show Data.a59ws_000.pres = none from rfl]; simp)
    rw [show Data.a59ws_000.d = 167 / 400 from rfl, show Data.a59ws_000.bound = 1 / 5 from rfl] at this
    push_cast at this; linarith

/-- Region membership for generated covers. -/
macro "region_tac" r:ident : tactic => `(tactic| (
  simp only [domHolds, $r:ident, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Aff.ev]
  repeat' apply And.intro
  all_goals (push_cast; linarith)))

theorem a59_mix_apply {B : ℚ} {region : List Aff} (hp : Pays (59 / 140) B region)
    {M : Set ℝ} {τ a : ℝ} (W : WCtx M τ a) (haτ : a ≤ τ) (hτd : τ < 59 / 140)
    (hreg : domHolds region a τ 0) (hB : (B : ℝ) ≤ 1 / 5) :
    intervalMass M (59 / 140) + Tset M (59 / 140) ≤ 1 / 5 := by
  have := hp M τ a W haτ (by push_cast; linarith) hreg
  unfold Tset; push_cast at this; linarith

/-- **The 59/140 anchor**, from the packing lemma. -/
theorem anchor59_140 (hpk : PackingIntegral) : Anchor59_140 := by
  intro M0 hM0 hT0
  have hM := mon_of_rel hM0
  have hT : 0 < Tset (M0 ()) (59 / 140) := hT0
  obtain ⟨τ, hC, hτd, hF, hTe⟩ := normalize hM (d := 59 / 140) (by norm_num) (by norm_num) hT
  set M := sat (M0 ()) (1 - τ)
  show intervalMass (M0 ()) (59 / 140) + Tset (M0 ()) (59 / 140) ≤ 1 / 5
  rw [← hF, ← hTe]
  have hT' : 0 < Tset M (59 / 140) := by rw [hTe]; exact hT
  obtain ⟨a, W, haτ⟩ := exists_wctx hC
  have ha := W.apos
  rcases le_total (61 / 200) τ with hh | hh
  · exact a59_high hpk M τ a W haτ hτd hh hT'
  rcases le_total a (33 / 1000) with hp | hp
  · have hag := W.ag hpk hτd (by norm_num) (by linarith)
    unfold Tset
    refine hag.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg ha.le (sub_nonneg.2 hp)]
  rcases le_total a (2 / 25) with hs | hs
  · exact a59_mix_apply (mix_pays Data.a59rs_words_ok Data.a59rs_words_db Data.a59rs_t0_ok
      Data.a59rs_t0_db Data.a59rs_t1_ok Data.a59rs_t1_db (by simp [Data.a59rs_ext])
      Data.a59rs_cover_ok) W haτ hτd (by region_tac Data.a59rs_region) (by norm_num)
  rcases le_total (2 * a) τ with he | he
  · exact a59_mix_apply (mix_pays Data.a59re_words_ok Data.a59re_words_db Data.a59re_t0_ok
      Data.a59re_t0_db Data.a59re_t1_ok Data.a59re_t1_db (by simp [Data.a59re_ext])
      Data.a59re_cover_ok) W haτ hτd (by region_tac Data.a59re_region) (by norm_num)
  rcases le_total τ (4 / 25) with hl | hl
  · exact a59_mix_apply (mix_pays Data.a59lo_words_ok Data.a59lo_words_db Data.a59lo_t0_ok
      Data.a59lo_t0_db Data.a59lo_t1_ok Data.a59lo_t1_db (by simp [Data.a59lo_ext])
      Data.a59lo_cover_ok) W haτ hτd (by region_tac Data.a59lo_region) (by norm_num)
  rcases le_total τ (1 / 6) with hr | hr
  · exact a59_lower_right M τ a W haτ hτd ⟨hl, hr, he⟩ hT'
  rcases le_total τ (7 / 40) with hm | hm
  · rcases le_total a (9 / 80) with hs' | hs'
    · exact a59_mix_apply (mix_pays Data.a59mi_words_ok Data.a59mi_words_db Data.a59mi_t0_ok
        Data.a59mi_t0_db Data.a59mi_t1_ok Data.a59mi_t1_db (by simp [Data.a59mi_ext])
        Data.a59mi_cover_ok) W haτ hτd (by region_tac Data.a59mi_region) (by norm_num)
    · exact a59_middle M τ a W haτ hτd ⟨hr, hm, hs'⟩ hT'
  · exact a59_mix_apply (mix_pays Data.a59up_words_ok Data.a59up_words_db Data.a59up_t0_ok
      Data.a59up_t0_db Data.a59up_t1_ok Data.a59up_t1_db
      (by simp only [Data.a59up_ext, List.mem_singleton]; rintro D rfl; exact a59up_half_pays)
      Data.a59up_cover_ok) W haτ hτd (by region_tac Data.a59up_region) (by norm_num)


end Leanify.ScalarR4
end
end
