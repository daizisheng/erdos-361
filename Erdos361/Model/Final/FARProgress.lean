import Erdos361.Model.Final.Models
import Mathlib.Tactic
import Erdos361.W0.MeasuredFibers
import Erdos361.W0.Vendor.Kneser
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Erdos361.W0.TerminalMass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Group.Integral
import Erdos361.W0.CircleProjection
import Erdos361.W0.PeriodKneser
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.ZMod.Basic
import Erdos361.Model.ZeroFibre.Structure
import Erdos361.W0.SingleBand
import Erdos361.W0.Completion
import Erdos361.W0.QuotientModel
import Erdos361.W0.FiniteKneser

/-! Existing FAR results, reconciled with the exact final-assembly model and
candidate. The proved local envelope is used only on its verified window.
Full FAR remains the global obligation in Models.lean. -/
set_option linter.unusedSectionVars false
noncomputable section
open Set
namespace Erdos361.Final
open Erdos361.W0Contract Erdos361.W0Foundations
variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

theorem TargetAdmissible.toZeroFibre {Ω : Q → Set ℝ} {ν : Q}
    (h : TargetAdmissible Ω ν) : Erdos361.ZeroFibre.TargetAdmissible Ω ν :=
  ⟨h.nonnegative,h.closed,h.origin,h.additive,h.avoids⟩















end Erdos361.Final
