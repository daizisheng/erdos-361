import Erdos361.Paper.SharpStatement
import Erdos361.Paper.SharpPrime
import Erdos361.Paper.SharpBands
import Erdos361.Main

/-!
# The main theorem with both assertions (`thm:main`)

* `sharp_lower`: `F_c(n) ≥ n Γ_n(c) - 2` for all `c > 0`, `n ≥ 1` (`prop:sharp-lower`, App. C);
* `thm_main`: the asymptotic formula and the uniform lower bound.
-/

set_option autoImplicit false
noncomputable section
open Erdos361.Final Erdos361.W0Contract Erdos361.Entry Filter Asymptotics
namespace Erdos361.Paper

namespace Sharp

/-- App. C for `0 < c < 1`, `d = min(c, 1 - c)`. -/
theorem main_loss {c d : ℝ} {n : ℕ} (hn : 0 < n) (hc : 0 < c) (hc1 : c < 1) (hd : 0 < d)
    (hd2 : d ≤ 1 / 2) : (c = d → n * mPrime n d - 2 ≤ F n ⌊c * n⌋₊) ∧
      (c = 1 - d → n * (c - 1 / 2 + mPrime n d) - 2 ≤ F n ⌊c * n⌋₊) := by
  have hd1 : d ≤ 1 := by linarith
  have hM := mPrime_eq hn hd.le hd1
  have of_loss : Loss c d n (mPrime n d) → (c = d → n * mPrime n d - 2 ≤ F n ⌊c * n⌋₊) ∧
      (c = 1 - d → n * (c - 1 / 2 + mPrime n d) - 2 ≤ F n ⌊c * n⌋₊) :=
    fun h => ⟨fun e => by linarith [h.low e], h.high⟩
  rcases le_or_gt (mPrime n d) (d / snd n) with h | h
  · exact of_loss ((ray_loss hn hc hd hd2).mono h)
  rcases le_or_gt (stair (leastPrime n) d) (envelope d) with h' | h'
  · refine of_loss ((envelope_loss hn hc hd hd2 fun p hp hpn => ?_).mono ?_)
    · exact (stair_anti (leastPrime_spec hn).1.two_le (leastPrime_le hn hp hpn) hd1).trans h'
    · rw [hM] at h ⊢
      rcases le_total (d / snd n) (envelope d) with h1 | h1
      · exact max_le le_rfl (max_le h1 h')
      · exact absurd h (not_lt.mpr (max_le h1 (max_le le_rfl (h'.trans h1))))
  · have hg : d / snd n < stair (leastPrime n) d := by
      by_contra h1
      rw [not_lt] at h1
      rw [hM] at h
      exact absurd h (not_lt.mpr (max_le (h'.le.trans h1) (max_le le_rfl h1)))
    have hMs : mPrime n d = stair (leastPrime n) d := by
      rw [hM, max_eq_right hg.le, max_eq_right h'.le]
    obtain ⟨m, hm⟩ : ∃ m, leastPrime n = m + 1 := ⟨leastPrime n - 1, by
      have := (leastPrime_spec hn).1.two_le; omega⟩
    have hm0 : 0 < m := by have := (leastPrime_spec hn).1.two_le; omega
    rw [hMs]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have key := prime_case hn hc1 hd hd2 (Or.inl e.symm) h' hg
      rw [e] at key ⊢
      exact key
    · have key := prime_case hn hc1 hd hd2 (Or.inr (by linarith)) h' hg
      have hr := stair_reflect hm0 hc.le hc1.le
      rw [show 1 - c = d by linarith, ← hm] at hr
      rwa [show c - 1 / 2 + stair (leastPrime n) d = stair (leastPrime n) c by linarith]

/-- `c ≥ 1`: `F_c(n) ≥ ⌊cn⌋ - 1 - ⌊n/2⌋`. -/
theorem large_bound {c : ℝ} (hc : 1 ≤ c) {n : ℕ} (hn : 0 < n) :
    n * (c - 1 / 2) - 2 ≤ (F n ⌊c * n⌋₊ : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnm : n ≤ ⌊c * n⌋₊ := Nat.le_floor (by nlinarith)
  have h1 := Erdos361.Unified.F_large hn hnm
  have h2 := G_reflect (n := n) (m := n - 1) (by omega) (by omega)
  have h3 := G_le_F n (n - 1)
  have h4 : ⌊c * n⌋₊ ≤ F n ⌊c * n⌋₊ + n / 2 + 1 := by omega
  have h5 : (⌊c * n⌋₊ : ℝ) ≤ F n ⌊c * n⌋₊ + (n / 2 : ℕ) + 1 := by exact_mod_cast h4
  have h6 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := Nat.cast_div_le
  have h7 := Nat.lt_floor_add_one (c * n)
  linarith

end Sharp

/-- `prop:sharp-lower`: `F_c(n) ≥ n Γ_n(c) - 2` for all `c > 0` and `n ≥ 1`. -/
theorem sharp_lower : SharpLowerBound := by
  intro c hc n hn
  unfold subsetSumAvoidanceNumber finalMainTerm
  rw [Erdos361.Unified.maxCard_eq_F]
  split_ifs with h1 h2
  · exact (Sharp.main_loss hn hc (by linarith) hc h1).1 rfl
  · exact (Sharp.main_loss hn hc h2 (by linarith : (0 : ℝ) < 1 - c) (by linarith)).2 (by ring)
  · exact Sharp.large_bound (not_lt.mp h2) hn

/-- `finalMainTerm` is `Γ_n(c)` as defined in the paper: for `0 < c < 1` and `d = min(c, 1 - c)`,
`Γ_n(c) = (c - 1/2)₊ + max{S(d), d/g(n), P_{p(n)}(d)}`. -/
theorem finalMainTerm_eq {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {n : ℕ} (hn : 0 < n) :
    finalMainTerm c n = max 0 (c - 1 / 2) + max (envelope (min c (1 - c)))
      (max (min c (1 - c) / snd n) (stair (leastPrime n) (min c (1 - c)))) := by
  rw [← mPrime_eq hn (le_min hc.le (by linarith)) ((min_le_left _ _).trans hc1.le)]
  unfold finalMainTerm
  split_ifs with h1
  · rw [min_eq_left (by linarith), max_eq_left (by linarith), zero_add]
  · rw [not_le] at h1
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- The first assertion of `thm:main`, in the form `F_c(n) = n Γ_n(c) + o(n)`. -/
theorem asymptotic_formula : AsymptoticFormula := by
  intro c hc
  have hne : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact_mod_cast hn.ne'
  refine (isLittleO_iff_tendsto' (hne.mono fun n hn h => absurd h hn)).mpr ?_
  refine (erdos361_unconditional c hc).congr' ?_
  filter_upwards [hne] with n hn
  unfold fNorm
  field_simp

/-- **Main theorem** (`thm:main`), both assertions:
`F_c(n) = n Γ_n(c) + o(n)` for every fixed `c > 0`, and `F_c(n) ≥ n Γ_n(c) - 2` for all `c > 0`
and all `n ≥ 1`. -/
theorem thm_main : MainTheorem := ⟨asymptotic_formula, sharp_lower⟩

end Erdos361.Paper
end

run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Paper.thm_main
#print axioms Erdos361.Paper.thm_main
