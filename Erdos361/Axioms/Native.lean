import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Erdos361.Axioms.Check

/-! Axiom check for the final theorem once `native_decide` is used (main agent, 2026-12-14; the user accepts
`native_decide`). Allowed: the three standard axioms, and axioms created by `native_decide`. In Lean v4.34 such an
axiom is named `<decl>._native.native_decide.ax_<i>_<j>` and states `b = true` for a closed `Bool` term `b`; both the
name shape and the statement shape are checked (`nativeDecideAxiomName`, `nativeDecideAxiomType` from `CheckAxioms`). The project contains no `axiom` declarations of its own. -/

namespace Erdos361.Final

def requireStandardOrNativeDecideAxioms (declaration : Lean.Name) : Lean.Elab.Command.CommandElabM Unit := do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← Lean.getEnv
  let mut nNative : Nat := 0
  for axiomName in (← Lean.collectAxioms declaration) do
    if allowed.contains axiomName then continue
    match env.find? axiomName with
    | some (.axiomInfo ai) =>
      if nativeDecideAxiomName axiomName && nativeDecideAxiomType ai.type then
        nNative := nNative + 1
      else
        throwError "{declaration} depends on the extra axiom {axiomName}"
    | _ => throwError "{declaration} depends on the extra axiom {axiomName}"
  Lean.logInfo m!"{declaration}: standard axioms plus {nNative} native_decide axioms"

end Erdos361.Final
