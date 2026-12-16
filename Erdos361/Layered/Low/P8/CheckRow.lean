import Erdos361.Layered.Low.P8.Row

/-! `p8final` with the computed side conditions of `rowOK` (`native_decide`; see `Check.lean`). -/

namespace Shortcut.W8LOW.P8

def allRowsOK : Bool := rows.all fun r => rowOK r.1 r.2.1 r.2.2.1 r.2.2.2 1 7

theorem allRowsOK_ok : allRowsOK = true := by native_decide

theorem extraRowOK_ok : rowOK 16 (1628 / 511) (104 / 511) 7 2 7 = true := by native_decide

end Shortcut.W8LOW.P8
