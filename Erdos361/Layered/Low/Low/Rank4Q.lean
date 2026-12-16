import Erdos361.Layered.Low.Low.Select

/-! # W8LOW: the second stabiliser quotient of the rank-four/six case (prop:cj-lowcut)

General form of the selection: for a subgroup `L`, finsets `T, A` and `m`, put `S = 2T + mA + L` and
`P = Stab(S)`.  If `γ ∉ S` then on `C/P`: `γ' ∉ 2T' + mA'`, trivial stabiliser, `m(|A'|-1) + 2|T'| ≤ [C:P]`,
and `L ≤ P`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset

namespace Shortcut.W8LOW.Low

variable {C : Type*} [Fintype C] [AddCommGroup C]

/-- the sumset `2T + mA + L` -/
noncomputable def selG (T A : Finset C) (m : ℕ) (L : AddSubgroup C) : Finset C := 2 • T + m • A + subF L

theorem selG_closed (T A : Finset C) (m : ℕ) (L : AddSubgroup C) : L ≤ stabQ (selG T A m L) := by
  apply le_stabQ
  intro x hx g hg
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.1 hx
  refine Finset.mem_add.2 ⟨u, hu, g + v, ?_, by abel⟩
  simp only [subF, mem_filter, mem_univ, true_and] at hv ⊢
  exact L.add_mem hg hv

theorem img_selG {L P : AddSubgroup C} (hLP : L ≤ P) (T A : Finset C) (m : ℕ) :
    img (selG T A m L) P = 2 • img T P + m • img A P := by
  unfold selG
  rw [img_add, img_add, img_nsmul, img_nsmul, img_subF hLP]
  ext y; simp [Finset.mem_add]

theorem select_G {T A : Finset C} (hT : T.Nonempty) (hA : A.Nonempty) {m : ℕ} {L : AddSubgroup C} {γ : C}
    (hγ : γ ∉ selG T A m L) :
    let P := stabQ (selG T A m L)
    L ≤ P ∧ (γ : C ⧸ P) ∉ 2 • img T P + m • img A P ∧
      (2 • img T P + m • img A P).addStab = {0} ∧
      m * ((img A P).card - 1) + 2 * (img T P).card ≤ P.index := by
  intro P
  have hLP : L ≤ P := selG_closed T A m L
  have hSne : (selG T A m L).Nonempty := by
    unfold selG
    exact ((hT.nsmul).add (hA.nsmul)).add ⟨0, by simp [subF]⟩
  have hγ' : (γ : C ⧸ P) ∉ 2 • img T P + m • img A P := by
    rw [← img_selG hLP T A m]; exact fun h => hγ (stabQ_mem h)
  have hst : (2 • img T P + m • img A P).addStab = {0} := by
    rw [← img_selG hLP T A m]; exact stabQ_trivial hSne
  refine ⟨hLP, hγ', hst, ?_⟩
  have := L1_count (hT.image _) (hA.image _) m hst hγ'
  rwa [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]

/-- `2T + (m+1)A + L ⊆ 2T + (m+1)·A` when `L ⊆ A` (so it avoids `γ`) -/
theorem selG_sub {T A : Finset C} {L : AddSubgroup C} (hLA : ∀ x ∈ L, x ∈ A) (m : ℕ) :
    selG T A m L ⊆ 2 • T + (m + 1) • A := by
  intro x hx
  unfold selG at hx
  obtain ⟨u, hu, l, hl, rfl⟩ := Finset.mem_add.1 hx
  obtain ⟨t, ht, b, hb, rfl⟩ := Finset.mem_add.1 hu
  simp only [subF, mem_filter, mem_univ, true_and] at hl
  refine Finset.mem_add.2 ⟨t, ht, b + l, ?_, by abel⟩
  rw [succ_nsmul]
  exact Finset.mem_add.2 ⟨b, hb, l, hLA l hl, rfl⟩

end Shortcut.W8LOW.Low
