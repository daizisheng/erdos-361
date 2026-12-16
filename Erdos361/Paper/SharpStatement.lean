import Erdos361.Model.Final.Statement
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# The statement of the main theorem, with both assertions (`thm:main`)

`F_c(n)` is `subsetSumAvoidanceNumber c n` and `Γ_n(c)` is `finalMainTerm c n`, both from
`Model/Final/Statement.lean`.  This file contains definitions only.
-/

set_option autoImplicit false
open Filter Asymptotics
namespace Erdos361.Paper
open Erdos361.Final

/-- First assertion of `thm:main`: `F_c(n) = n Γ_n(c) + o(n)` for every fixed `c > 0`. -/
def AsymptoticFormula : Prop :=
  ∀ c : ℝ, 0 < c →
    (fun n : ℕ => (subsetSumAvoidanceNumber c n : ℝ) - n * finalMainTerm c n)
      =o[atTop] (fun n : ℕ => (n : ℝ))

/-- Second assertion of `thm:main`: `F_c(n) ≥ n Γ_n(c) - 2` for all real `c > 0` and all `n ≥ 1`. -/
def SharpLowerBound : Prop :=
  ∀ c : ℝ, 0 < c → ∀ n : ℕ, 1 ≤ n →
    (n : ℝ) * finalMainTerm c n - 2 ≤ subsetSumAvoidanceNumber c n

/-- `thm:main`. -/
def MainTheorem : Prop := AsymptoticFormula ∧ SharpLowerBound

end Erdos361.Paper
