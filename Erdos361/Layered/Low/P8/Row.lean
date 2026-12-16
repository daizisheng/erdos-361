import Erdos361.Layered.Low.P8.Tail

/-! # W8LOW: soundness of one parameter row of `p8final` (all `U ≥ first`) -/

set_option autoImplicit false

namespace Shortcut.W8LOW.P8

/-- a row together with the computed side conditions used by the soundness proof -/
def rowOK (M : ℕ) (H B : ℚ) (L first deep : ℕ) : Bool :=
  go M H B L first deep && decide (3 ≤ H) && decide (0 ≤ B) && decide (B < 1 / 2) &&
    decide (first < rowK H) &&
    match mkCoef M L (floorN H) with
    | some C => coefNN C && decide (C.d 4 ≤ 1 / 2)
    | none => false

theorem row_sound {M L : ℕ} {Hq Bq : ℚ} {first deep : ℕ} (hrow : rowOK M Hq Bq L first deep = true)
    {C : Coef} (hC : mkCoef M L (floorN Hq) = some C)
    {u h U : ℝ} {wf Fs : ℝ → ℝ} (S : Sys C M L (Hq : ℝ) (Bq : ℝ) u h U wf Fs) (hfirst : (first : ℝ) ≤ U) :
    False := by
  simp only [rowOK, hC, Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨⟨hgo, hH3⟩, hB0⟩, hB2⟩, hfK⟩, hnn, hD4⟩ := hrow
  have Cnn := coefNN_sound hnn
  have hH3r : (3 : ℝ) ≤ Hq := by exact_mod_cast hH3
  have hB0r : (0 : ℝ) ≤ Bq := by exact_mod_cast hB0
  by_cases hK : U ≤ rowK Hq
  · by_cases hend : U < 2 ∧ floorN Hq = 4
    · -- the endpoint segment is inside the row's range only for `first = 1`
      have hf1 : first ≤ 1 := by
        have : (first : ℝ) < 2 := lt_of_le_of_lt hfirst hend.1
        have : first < 2 := by exact_mod_cast this
        omega
      have hgo' := hgo
      unfold go at hgo'
      rw [hC] at hgo'
      simp only [Bool.and_eq_true, List.all_eq_true] at hgo'
      have hmem : 1 ∈ List.range' first ((if 6 ≤ Hq then 128 else 50) - first) := by
        rw [List.mem_range'_1]
        have : first < rowK Hq := hfK
        unfold rowK at this
        constructor
        · by_contra hc
          have : first = 0 := by omega
          subst this
          have h1 : (1 : ℝ) ≤ U := le_trans S.one_le_u S.u_le_U
          omega
        · split_ifs <;> omega
      have := hgo'.2 1 hmem
      rw [if_pos ⟨rfl, hend.2⟩] at this
      exact endpoint_sound S Hq Bq rfl rfl hB0r hB2 hend.2 hD4 Cnn hend.1 this
    · exact go_mid_sound Hq Bq first deep hgo hC hnn S rfl rfl hH3r hB0r hfirst hK hfK hend
  · push Not at hK
    have hgo' := hgo
    unfold go at hgo'
    rw [hC] at hgo'
    simp only [Bool.and_eq_true] at hgo'
    have hK1 : 1 ≤ rowK Hq := by unfold rowK; split_ifs <;> norm_num
    exact tail_sound S Hq Bq rfl rfl hH3r Cnn (K := rowK Hq) (N := 400) hK1 hK.le (by norm_num) hgo'.1

end Shortcut.W8LOW.P8
