import Mathlib

/-! # W8LOW: lem:cj-d23-thirdbudget (arithmetic part)

The four lower bounds for `S(d)` from the ladders `U_7`, `U_10`, `U_3` (constructions section) are hypotheses;
the piecewise comparison of the proof is formalized. -/

set_option autoImplicit false

namespace Shortcut.W8LOW.Low

/-- **lem:cj-d23-thirdbudget**: on `[2/7, 1/3]`, `S(d) ≥ 12d/67` and `S(d) ≥ d - 1/4`, given
`S ≥ 3/56` (`U_7`, `d ≥ 2/7`), `S ≥ d - 27/110` on `[3/11, 3/10]` and `S ≥ 3/55` for `d ≥ 3/10` (`U_10`),
and `S ≥ d - 1/4` (`U_3`). Equality `12d/67 = 3/55 = d - 1/4` at `d = 67/220`. -/
theorem thirdbudget (S d : ℝ) (hd1 : 2 / 7 ≤ d) (hd2 : d ≤ 1 / 3) (h7 : 3 / 56 ≤ S)
    (h10a : 3 / 11 ≤ d → d ≤ 3 / 10 → d - 27 / 110 ≤ S) (h10b : 3 / 10 ≤ d → 3 / 55 ≤ S)
    (h3 : d - 1 / 4 ≤ S) : 12 / 67 * d ≤ S ∧ d - 1 / 4 ≤ S := by
  refine ⟨?_, h3⟩
  rcases le_or_gt d (921 / 3080) with h1 | h1
  · linarith
  rcases le_or_gt d (3 / 10) with h2 | h2
  · have := h10a (by linarith) h2; linarith
  rcases le_or_gt d (67 / 220) with h4 | h4
  · have := h10b h2.le; linarith
  · linarith


end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.thirdbudget
