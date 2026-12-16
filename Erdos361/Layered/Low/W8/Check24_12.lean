import Erdos361.Layered.Low.W8.Data24_12

/-! Lemma 8.157 check for the target orbit `(n,c) = (24,12)`.
`native_decide`: about 10^5–10^6 search nodes and 10^4 rational certificates; the kernel evaluator
(measured ≈ 1.5·10^4 list-loop iterations/s, scratch/Bench2.lean) would need hours (see REPORT.md). -/

namespace Shortcut.W8LOW.W8

theorem check_24_12 : checkGroup 24 12 (parse data_24_12) = true := by native_decide

end Shortcut.W8LOW.W8

#print axioms Shortcut.W8LOW.W8.check_24_12
