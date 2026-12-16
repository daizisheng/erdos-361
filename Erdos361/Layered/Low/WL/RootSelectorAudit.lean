import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
open Finset
namespace Shortcut.W8LOW.WL.CoreJiaRootAudit

/-- Scalar repair: shift both inputs, then use monotonicity to restore one shift. -/
theorem shifted_superadditive
    (H : ℝ → ℝ) (B c x y : ℝ)
    (hnonneg : ∀ t, 0 ≤ H t) (hmono : Monotone H)
    (hzero : ∀ t, t ≤ 0 → H t = 0)
    (hsuper : ∀ u v, 0 ≤ u → 0 ≤ v → u+v ≤ B → H u+H v ≤ H (u+v))
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y ≤ B) :
    H (x-c)+H (y-c) ≤ H (x+y-c) := by
  by_cases hxc : 0 ≤ x-c
  · by_cases hyc : 0 ≤ y-c
    · exact (hsuper (x-c) (y-c) hxc hyc (by linarith)).trans
        (hmono (by linarith))
    · rw [hzero (y-c) (by linarith),add_zero]
      exact hmono (by linarith)
  · rw [hzero (x-c) (by linarith),zero_add]
    exact hmono (by linarith)

/-- All integer multiples consume the SAME base window; no label-generation premise is added. -/
theorem all_multiple_windows
    (H : ℝ → ℝ) (B a x y : ℝ) (n : ℕ)
    (hnonneg : ∀ t, 0 ≤ H t) (hmono : Monotone H)
    (hzero : ∀ t, t ≤ 0 → H t = 0)
    (hsuper : ∀ u v, 0 ≤ u → 0 ≤ v → u+v ≤ B → H u+H v ≤ H (u+v))
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y ≤ B) :
    (∑ j ∈ range n, H (x-j*a))+(∑ j ∈ range n, H (y-j*a)) ≤
      ∑ j ∈ range n, H (x+y-j*a) := by
  rw [← sum_add_distrib]
  exact sum_le_sum (fun j _ => shifted_superadditive H B ((j:ℝ)*a) x y
    hnonneg hmono hzero hsuper (mul_nonneg (Nat.cast_nonneg j) ha) hx hy hxy)

/-- The sum in the repair is exactly the multiple window, with no mass error. -/
theorem telescope_window (F : ℝ → ℝ) (a t : ℝ) (n : ℕ) :
    (∑ j ∈ range n, (F (t-j*a)-F (t-j*a-a))) = F t-F (t-n*a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    have he : t-(n:ℝ)*a-a=t-(n+1:ℕ)*a := by push_cast; ring
    rw [he]
    ring
end Shortcut.W8LOW.WL.CoreJiaRootAudit
