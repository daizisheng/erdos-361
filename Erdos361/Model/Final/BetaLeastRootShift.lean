import Erdos361.W0.FiniteKneser
import Erdos361.W0.CompactKneser
import Erdos361.W0.PeriodKneser
import Erdos361.Model.Final.BetaReturnCarrier
import Erdos361.Model.Final.Models
import Erdos361.W0.MeasuredFibers
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.LocallyFinite
import Mathlib.MeasureTheory.Measure.Regular
import Erdos361.Model.Final.FARProgress
import Mathlib.GroupTheory.Index
import Erdos361.W0.QuadraticGrowth
import Erdos361.Model.Final.BetaReturnReflection
import Erdos361.W0.CertificateProfile
import Mathlib.Tactic
import Erdos361.Model.ZeroFibre.Structure
import Erdos361.W0.Vendor.Kneser
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Erdos361.Model.Final.BetaReturnWindowSum
import Erdos361.W0.Foundations

noncomputable section
open Set MeasureTheory
namespace Erdos361.Final.LeastRoot
open Erdos361.W0Contract Erdos361.W0Foundations Erdos361.ZeroFibre
variable {Q:Type*} [Fintype Q] [AddCommGroup Q]

def IsLeastPositive (Ω:Q→Set ℝ) (c:ℝ) : Prop :=
  0<c ∧ (∃g,c∈Ω g) ∧ ∀g t,t∈Ω g → 0<t → c≤t

theorem mass_zero_below {Ω:Q→Set ℝ} {nu:Q} (hΩ:TargetAdmissible Ω nu)
    {c t:ℝ} (hc:IsLeastPositive Ω c) (ht:t≤c) : prefixMass Ω t=0 := by
  classical
  have hz (g:Q) : intervalMass (Ω g) t=0 := by
    have hsub : Ω g∩Icc 0 t⊆({0,c}:Set ℝ) := by
      rintro x ⟨hx,hx0,hxt⟩
      by_cases h:x=0
      · simp [h]
      have hp:0<x := lt_of_le_of_ne hx0 (Ne.symm h)
      have he:x=c := le_antisymm (hxt.trans ht) (hc.2.2 g x hx hp)
      simp [he]
    have hv : volume (Ω g∩Icc 0 t)=0 :=
      le_antisymm ((measure_mono hsub).trans_eq (((Set.finite_singleton c).insert 0).measure_zero volume)) zero_le
    simp [intervalMass,hv]
  simp [prefixMass,hz]



end Erdos361.Final.LeastRoot
