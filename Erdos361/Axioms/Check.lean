import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Axiom gate used by `run_cmd Erdos361.Final.requireStandardAxioms ``decl` throughout the development.
Allowed: `propext`, `Classical.choice`, `Quot.sound`, and the axioms that `native_decide` creates (the user accepts
`native_decide`, 2026-12-14). In Lean v4.34 such an axiom is named `<decl>._native.native_decide.ax_<i>_<j>` and
states `b = true` for a closed `Bool` term `b`; both the name shape and the statement shape are checked, so a
hand-written axiom cannot pass by imitating the name. -/

namespace Erdos361.Final

/-- Name shape `<decl>._native.native_decide.ax_…`. -/
def nativeDecideAxiomName : Lean.Name → Bool
  | .str (.str (.str _ "_native") "native_decide") s => s.startsWith "ax_"
  | _ => false

/-- Statement shape `@Eq Bool b Bool.true` with `b` closed. -/
def nativeDecideAxiomType (ty : Lean.Expr) : Bool :=
  ty.isAppOfArity ``Eq 3 && ty.appFn!.appFn!.appArg!.isConstOf ``Bool &&
    ty.appArg!.isConstOf ``Bool.true && !ty.hasLooseBVars && !ty.hasFVar && !ty.hasMVar

def requireStandardAxioms (declaration : Lean.Name) : Lean.Elab.Command.CommandElabM Unit := do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← Lean.getEnv
  for axiomName in (← Lean.collectAxioms declaration) do
    if allowed.contains axiomName then continue
    match env.find? axiomName with
    | some (.axiomInfo ai) =>
      unless nativeDecideAxiomName axiomName && nativeDecideAxiomType ai.type do
        throwError "{declaration} depends on the extra axiom {axiomName}"
    | _ => throwError "{declaration} depends on the extra axiom {axiomName}"

end Erdos361.Final
