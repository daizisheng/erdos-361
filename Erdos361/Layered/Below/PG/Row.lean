-- W8T: verbatim copy of CoreJia/Shortcut/G62/PartG/Row.lean (only the namespace/module prefix renamed to
-- Shortcut.W8T.PG), so that W8T does not depend on G62 modules of the removal list.
import Mathlib.Tactic

/-! # Part G: vertex rows `(den, nums)`, `π i = nums[i]/den`. -/

namespace Shortcut.W8T.PG.Chk

abbrev Row := ℕ × Array ℤ

def rowVal (p : Row) (i : ℕ) : ℚ := (p.2.getD i 0 : ℚ) / (p.1 : ℚ)

end Shortcut.W8T.PG.Chk
