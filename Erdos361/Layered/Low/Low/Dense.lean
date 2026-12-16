import Erdos361.Layered.Low.Low.WCost

/-! # W8LOW: the dense zero class of prop:cj-lowcut, class-level core

`dense_core`: kernel ray `[2E,∞)` (`E = d - φ_0`), the ray family `y ↦ [p̃(y)/P', ∞)` bounded by `J b` for all
`P' < P* = p̃(ν̄)`, `b < μ(Ω;d)`, `r d - J b ≤ 1/2`  ⇒  `False`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical Topology
open Finset MeasureTheory Filter Erdos361.Final Erdos361.W0Contract

namespace Shortcut.W8LOW.Low

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ} {U : AddSubgroup Q}

/-- the ray-family sum at scale `P` -/
noncomputable def raySum (Ω : Q → Set ℝ) (d : ℝ) (U : AddSubgroup Q) (P : ℝ) : ℝ :=
  ∑ y : Q ⧸ U, max 0 (d - wcost Ω d U y / P)

theorem raySum_limit {P b : ℝ} (hP : 0 < P) (h : ∀ P', 0 < P' → P' < P → raySum Ω d U P' ≤ b) :
    raySum Ω d U P ≤ b := by
  have hc : ContinuousAt (fun P' : ℝ => raySum Ω d U P') P := by
    unfold raySum
    fun_prop (disch := exact hP.ne')
  have ht : Tendsto (fun P' : ℝ => raySum Ω d U P') (𝓝[<] P) (𝓝 (raySum Ω d U P)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT hP] with P' hP'
  exact h P' hP'.1 hP'.2

theorem dense_core (C : Clock Ω ν σ a d) (hd1 : d ≤ 1)
    (hcond : ∀ u ∈ U, Set.Ici (2 * (d - phi Ω d U 0)) ⊆ Ω u) (hφ : d / 2 < phi Ω d U 0) {b : ℝ}
    (hray : ∀ P', 0 < P' → P' < wcost Ω d U (ν : Q ⧸ U) → raySum Ω d U P' ≤ U.index * b)
    (hb : b < prefixMass Ω d) (hr : (actSet Ω d U).card * d - U.index * b ≤ 1 / 2) : False := by
  have hd : 0 < d := C.ha.trans_le C.had
  set φ0 := phi Ω d U 0
  set E := d - φ0
  have hE0 : 0 ≤ E := by have := phi_le_d C (0 : Q ⧸ U); simp only [E]; linarith
  have hE : E < d / 2 := by simp only [E]; linarith
  set P := wcost Ω d U (ν : Q ⧸ U)
  have hPlb : 1 - 2 * E ≤ P := wcost_target C (by linarith) hcond
  have hP : 0 < P := by linarith
  have hlim := raySum_limit hP hray
  set B := actSet Ω d U
  have h0B : (0 : Q ⧸ U) ∈ B := mem_actSet.2 (zero_active C)
  set B' := B.erase 0
  set J : ℝ := (U.index : ℝ)
  have hJ : 0 < J := index_pos U
  -- `Jf = φ_0 + Σ_{B'} φ`
  have hJf : J * prefixMass Ω d = φ0 + ∑ y ∈ B', phi Ω d U y := by
    rw [pm_eq_sum U, ← Finset.add_sum_erase B _ h0B]
  -- ray sum lower bound
  have hray_lb : d + ∑ y ∈ B', (d - wcost Ω d U y / P) ≤ raySum Ω d U P := by
    unfold raySum
    have h1 : ∑ y ∈ B, max 0 (d - wcost Ω d U y / P) ≤ ∑ y : Q ⧸ U, max 0 (d - wcost Ω d U y / P) :=
      Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_left _ _
    rw [← Finset.add_sum_erase B _ h0B, wcost_zero C, zero_div, sub_zero, max_eq_right hd.le] at h1
    have h2 : ∑ y ∈ B', (d - wcost Ω d U y / P) ≤ ∑ y ∈ B', max 0 (d - wcost Ω d U y / P) :=
      Finset.sum_le_sum fun _ _ => le_max_right _ _
    linarith
  -- per-class bounds on `B'`
  set W := ∑ y ∈ B', wcost Ω d U y
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun y _ => wcost_nonneg C y
  have hφB : ∑ y ∈ B', phi Ω d U y ≤ ∑ y ∈ B', (d - wcost Ω d U y) := by
    apply Finset.sum_le_sum
    intro y hy
    have hyA : Active Ω d U y := mem_actSet.1 (Finset.mem_of_mem_erase hy)
    have := (rows_a3 C y).2
    have := wcost_le_birth C hyA
    linarith
  have hcardB' : (B'.card : ℝ) = B.card - 1 := by
    rw [Finset.card_erase_of_mem h0B]; push_cast [Finset.card_pos.2 ⟨0, h0B⟩]; ring
  have hsumd : ∑ y ∈ B', (d - wcost Ω d U y) = (B.card - 1) * d - W := by
    rw [Finset.sum_sub_distrib, sum_const, nsmul_eq_mul, hcardB']
  have hsumP : ∑ y ∈ B', (d - wcost Ω d U y / P) = (B.card - 1) * d - W / P := by
    rw [Finset.sum_sub_distrib, sum_const, nsmul_eq_mul, hcardB', ← Finset.sum_div]
  have hJb : J * b < J * prefixMass Ω d := mul_lt_mul_of_pos_left hb hJ
  -- `W ≤ r d - Jf - E < 1/2 - E`
  have hWub : W < 1 / 2 - E := by
    have := hφB; rw [hsumd] at this; simp only [E] at *; linarith
  -- `W / P ≤ W + E`
  have hkey : W / P ≤ W + E := by
    rw [div_le_iff₀ hP]
    rcases le_or_gt 1 P with h1 | h1
    · nlinarith
    · have hWP : W ≤ P / 2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hWP (by linarith : (0 : ℝ) ≤ 1 - P)]
  rw [hsumP] at hray_lb
  rw [hsumd] at hφB
  simp only [E] at hkey
  linarith

end Shortcut.W8LOW.Low
