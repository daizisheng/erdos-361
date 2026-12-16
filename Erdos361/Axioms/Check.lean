import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Axiom gate used by ``run_cmd Erdos361.Final.requireStandardAxioms ``decl``.
Allowed: `propext`, `Classical.choice`, `Quot.sound`, and nothing else. -/

namespace Erdos361.Final

def requireStandardAxioms (declaration : Lean.Name) : Lean.Elab.Command.CommandElabM Unit := do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for axiomName in (← Lean.collectAxioms declaration) do
    unless allowed.contains axiomName do
      throwError "{declaration} depends on the extra axiom {axiomName}"

end Erdos361.Final
