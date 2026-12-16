import Erdos361.Layered.Window.SummitRoot

/-! Optional numerical adapter. Both branches of the ordinary window use
the same budget inequalities. At a fixed budget these inequalities descend
along every quotient q ↠ m, keeping the same natural representative r. -/

set_option autoImplicit false
open Erdos361.W0Contract
namespace Shortcut.WIN.Summit
open Erdos361.Final

structure Budget (q r : ℕ) (d B : ℝ) : Prop where
  zero : 0 ≤ B
  env : envelope d ≤ B
  div : ∀ k : ℕ, 0 < k → k ∣ q → ¬ k ∣ r → d / (k : ℝ) ≤ B
  prime : ∀ p : ℕ, p.Prime → p ∣ q → ¬ p ∣ r → stair p d ≤ B



theorem candidate_budget (q : ℕ) [NeZero q] (r : ℕ) (d : ℝ) :
    Budget q r d (cyclicCandidate q r d) := by
  let K : Set ℕ := Set.Iic q
  have hf : K.Finite := Set.finite_Iic _
  have hb : BddAbove (cyclicValues q r d) := by
    have hlow := hf.image (fun k : ℕ => d / (k : ℝ))
    have hhigh := hf.image (fun p : ℕ => stair p d)
    apply ((hlow.union hhigh).insert 0).bddAbove.mono
    intro x hx
    rcases hx with ((hzero | ⟨k, _, hk, _, rfl⟩) | ⟨p, _, hp, _, rfl⟩)
    · exact Or.inl (show x = 0 from hzero)
    · exact Or.inr (Or.inl ⟨k, Nat.le_of_dvd (NeZero.pos q) hk, rfl⟩)
    · exact Or.inr (Or.inr ⟨p, Nat.le_of_dvd (NeZero.pos q) hp, rfl⟩)
  have h0 : (0 : ℝ) ∈ cyclicValues q r d := Or.inl (Or.inl rfl)
  refine ⟨(le_csSup hb h0).trans (le_max_right _ _), le_max_left _ _, ?_, ?_⟩
  · intro k hk hkq hkr
    exact (le_csSup hb (show d / (k : ℝ) ∈ cyclicValues q r d from
      Or.inl (Or.inr ⟨k, hk, hkq, hkr, rfl⟩))).trans (le_max_right _ _)
  · intro p hp hpq hpr
    exact (le_csSup hb (show stair p d ∈ cyclicValues q r d from
      Or.inr ⟨p, hp, hpq, hpr, rfl⟩)).trans (le_max_right _ _)










end Shortcut.WIN.Summit
