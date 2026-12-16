import Erdos361.Layered.Low.P8.Sys

/-! # W8LOW: monotonicity facts for the soundness of `p8final` -/

set_option autoImplicit false

namespace Shortcut.W8LOW.P8

/-- `R(x,y)` is nonincreasing in `x` above `1` (the checker evaluates at `x = v_i ≥` true time). -/
theorem rankR_anti (M : ℕ) {t x y : ℝ} (ht : 1 < t) (htx : t ≤ x) : rankR M x y ≤ rankR M t y := by
  have hx : 1 < x := lt_of_lt_of_le ht htx
  unfold rankR
  rw [if_neg (not_le.2 hx), if_neg (not_le.2 ht)]
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  rcases lt_or_ge y 0 with hy | hy
  · -- both sides are `0`
    have h1 : 2 * y / x - max 0 (1 - 2 / x) / M ≤ 0 := by
      have : 2 * y / x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have : 0 ≤ max 0 (1 - 2 / x) / M := div_nonneg (le_max_left _ _) hM
      linarith
    have h2 : (if x < 2 then y / (x - 1) else 0) ≤ 0 := by
      split_ifs
      · exact div_nonpos_of_nonpos_of_nonneg hy.le (by linarith)
      · exact le_rfl
    calc max 0 (max (2 * y / x - max 0 (1 - 2 / x) / M) (if x < 2 then y / (x - 1) else 0))
        = 0 := by simp [h1, h2]
      _ ≤ _ := le_max_left _ _
  · apply max_le_max le_rfl
    apply max_le_max
    · have e1 : 2 * y / x ≤ 2 * y / t := div_le_div_of_nonneg_left (by linarith) (by linarith) htx
      have e2 : max 0 (1 - 2 / t) ≤ max 0 (1 - 2 / x) := by
        apply max_le_max le_rfl
        have : 2 / x ≤ 2 / t := div_le_div_of_nonneg_left (by norm_num) (by linarith) htx
        linarith
      have e3 : max 0 (1 - 2 / t) / M ≤ max 0 (1 - 2 / x) / M := div_le_div_of_nonneg_right e2 hM
      linarith
    · split_ifs with h1 h2 h2
      · exact div_le_div_of_nonneg_left hy (by linarith) (by linarith)
      · exact absurd (lt_of_le_of_lt htx h1) h2
      · exact div_nonneg hy (by linarith)
      · exact le_rfl

/-- generic invariant for `List.foldl` over `List.range n` -/
theorem foldl_range_inv {α : Type*} (step : α → ℕ → α) (Inv : ℕ → α → Prop) (init : α) (n : ℕ)
    (h0 : Inv 0 init) (hs : ∀ i st, i < n → Inv i st → Inv (i + 1) (step st i)) :
    Inv n ((List.range n).foldl step init) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    exact hs n _ (Nat.lt_succ_self n) (ih (fun i st hi h => hs i st (by omega) h))

end Shortcut.W8LOW.P8
