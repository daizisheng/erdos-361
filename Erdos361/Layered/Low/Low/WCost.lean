import Erdos361.Layered.Low.Low.L2

/-! # W8LOW: capped word cost on `Q/U` (dense zero class of prop:cj-lowcut)

`wcost y = inf ({1} ∪ {Σ β_{z_i} : z_i active, Σ z_i = y})`: the minimal word cost with letter costs the
births, capped at `1`.  It is `≥ 0`, `≤ 1`, `= 0` at `0`, `≤ β_y` on active classes and subadditive. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset MeasureTheory Erdos361.Final Erdos361.W0Contract

namespace Shortcut.W8LOW.Low

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ}

/-- costs of words reaching `y` -/
def wset (Ω : Q → Set ℝ) (d : ℝ) (U : AddSubgroup Q) (y : Q ⧸ U) : Set ℝ :=
  insert 1 {s | ∃ l : List (Q ⧸ U), (∀ z ∈ l, Active Ω d U z) ∧ l.sum = y ∧ s = (l.map (birth Ω d U)).sum}

/-- the capped word cost -/
noncomputable def wcost (Ω : Q → Set ℝ) (d : ℝ) (U : AddSubgroup Q) (y : Q ⧸ U) : ℝ := sInf (wset Ω d U y)

variable {U : AddSubgroup Q}

theorem wset_nonneg (C : Clock Ω ν σ a d) {y : Q ⧸ U} {s : ℝ} (hs : s ∈ wset Ω d U y) : 0 ≤ s := by
  rcases hs with rfl | ⟨l, -, -, rfl⟩
  · norm_num
  · apply List.sum_nonneg
    intro x hx
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
    exact C.ha.le.trans (le_birth C z)

theorem wset_bdd (C : Clock Ω ν σ a d) (y : Q ⧸ U) : BddBelow (wset Ω d U y) :=
  ⟨0, fun _ hs => wset_nonneg C hs⟩

theorem wcost_nonneg (C : Clock Ω ν σ a d) (y : Q ⧸ U) : 0 ≤ wcost Ω d U y :=
  le_csInf ⟨1, Set.mem_insert _ _⟩ fun _ hs => wset_nonneg C hs

theorem wcost_le (C : Clock Ω ν σ a d) {y : Q ⧸ U} {s : ℝ} (hs : s ∈ wset Ω d U y) : wcost Ω d U y ≤ s :=
  csInf_le (wset_bdd C y) hs

theorem wcost_le_one (C : Clock Ω ν σ a d) (y : Q ⧸ U) : wcost Ω d U y ≤ 1 :=
  wcost_le C (Set.mem_insert _ _)

theorem wcost_zero (C : Clock Ω ν σ a d) : wcost Ω d U 0 = 0 :=
  le_antisymm (wcost_le C (Set.mem_insert_of_mem _ ⟨[], by simp, by simp, by simp⟩)) (wcost_nonneg C 0)

theorem wcost_le_birth (C : Clock Ω ν σ a d) {y : Q ⧸ U} (hy : Active Ω d U y) :
    wcost Ω d U y ≤ birth Ω d U y :=
  wcost_le C (Set.mem_insert_of_mem _ ⟨[y], by simpa using hy, by simp, by simp⟩)

theorem wcost_add (C : Clock Ω ν σ a d) (y z : Q ⧸ U) :
    wcost Ω d U (y + z) ≤ wcost Ω d U y + wcost Ω d U z := by
  have key : ∀ s ∈ wset Ω d U y, ∀ t ∈ wset Ω d U z, wcost Ω d U (y + z) ≤ s + t := by
    intro s hs t ht
    have h1 := wcost_le_one C (y + z)
    have hs0 := wset_nonneg C hs
    have ht0 := wset_nonneg C ht
    rcases hs with rfl | ⟨l, hl, hly, rfl⟩
    · linarith
    rcases ht with rfl | ⟨m, hm, hmz, rfl⟩
    · linarith
    apply wcost_le C
    refine Set.mem_insert_of_mem _ ⟨l ++ m, ?_, by simp [hly, hmz], by simp⟩
    intro w hw
    rcases List.mem_append.1 hw with h | h
    exacts [hl w h, hm w h]
  have hy : ∀ s ∈ wset Ω d U y, wcost Ω d U (y + z) - wcost Ω d U z ≤ s := by
    intro s hs
    have : wcost Ω d U (y + z) - s ≤ wcost Ω d U z :=
      le_csInf ⟨1, Set.mem_insert _ _⟩ fun t ht => by have := key s hs t ht; linarith
    linarith
  have : wcost Ω d U (y + z) - wcost Ω d U z ≤ wcost Ω d U y := le_csInf ⟨1, Set.mem_insert _ _⟩ hy
  linarith

/-- lower bound for the capped cost: every word reaching `y` costs at least `c ≤ 1` -/
theorem le_wcost {y : Q ⧸ U} {c : ℝ} (hc : c ≤ 1)
    (h : ∀ l : List (Q ⧸ U), (∀ z ∈ l, Active Ω d U z) → l.sum = y → c ≤ (l.map (birth Ω d U)).sum) :
    c ≤ wcost Ω d U y := by
  apply le_csInf ⟨1, Set.mem_insert _ _⟩
  rintro s (rfl | ⟨l, hl, hly, rfl⟩)
  · exact hc
  · exact h l hl hly

/-- **target cost**: if the kernel labels contain `[T,∞)`, every word reaching `ν̄` costs `≥ 1 - T` -/
theorem wcost_target (C : Clock Ω ν σ a d) {T : ℝ} (hT : 0 ≤ T) (hcond : ∀ u ∈ U, Set.Ici T ⊆ Ω u) :
    1 - T ≤ wcost Ω d U (ν : Q ⧸ U) := by
  apply le_wcost (by linarith)
  intro l hl hsum
  by_contra hlt
  push Not at hlt
  set S := (l.map (birth Ω d U)).sum
  set ε := (1 - T - S) / (l.length + 1)
  have hL : (0 : ℝ) < l.length + 1 := by positivity
  have hε : 0 < ε := div_pos (by linarith) hL
  have hεL : (l.length : ℝ) * ε < 1 - T - S := by
    have : ((l.length : ℝ) + 1) * ε = 1 - T - S := by simp only [ε]; field_simp
    nlinarith
  obtain ⟨g, e, he, hg, hel⟩ := list_point C hε l hl
  have hmem : ν - g ∈ U := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hg, hsum, sub_self]
  have h1 : 1 - e ∈ Ω (ν - g) := hcond _ hmem (by simp only [Set.mem_Ici]; linarith)
  have h2 := C.adm.additive _ _ _ _ he h1
  rw [show g + (ν - g) = ν by abel, show e + (1 - e) = 1 by ring] at h2
  exact C.adm.avoids h2

end Shortcut.W8LOW.Low
