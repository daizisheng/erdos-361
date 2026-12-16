import Erdos361.Layered.Low.W8.Data25_5

/-! Lemma 8.157 check for the target orbit `(n,c) = (25,5)`.
`native_decide`: about 10^5–10^6 search nodes and 10^4 rational certificates; the kernel evaluator
(measured ≈ 1.5·10^4 list-loop iterations/s, scratch/Bench2.lean) would need hours (see REPORT.md). -/

namespace Shortcut.W8LOW.W8

theorem check_25_5 : checkGroup 25 5 (parse data_25_5) = true := by native_decide

end Shortcut.W8LOW.W8

#print axioms Shortcut.W8LOW.W8.check_25_5
