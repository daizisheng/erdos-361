import Erdos361.Layered.Low.Low.StabQuot
import Erdos361.Layered.Low.Low.Rows
import Erdos361.Layered.Low.Low.Bridge

/-! # W8LOW: the selection step of prop:cj-lowcut (L1)

For a σ-subgroup `H`, a nonempty `Z̃ ⊆ Q` and `k`, put `S = 2Z̃ + k·A(d) + H` and `U = Stab_Q(S)`. If `ν ∉ S` then
on `C = Q/U` with `T = Z̃‾`, `B = A(d)‾`: `γ ∉ 2T + kB`, `Stab(2T+kB) = 0`, `k(r-1) + 2t ≤ [Q:U]`.
* `hf_avoid`: `ν ∉ 2Z̃ + kA(d) + H` for `Z̃` = labels of half-full `H`-classes, when `(k+2)d ≤ 1` (classrows (g)). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset Erdos361.Final

namespace Shortcut.W8LOW.Low

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- the finset of `H` -/
noncomputable def subF (H : AddSubgroup Q) : Finset Q := univ.filter (· ∈ H)

theorem mem_nsmul_list (A : Finset Q) : ∀ (k : ℕ) {x : Q}, x ∈ k • A →
    ∃ l : List Q, l.length = k ∧ (∀ y ∈ l, y ∈ A) ∧ l.sum = x
  | 0, x, hx => ⟨[], rfl, by simp, by simpa [zero_nsmul, eq_comm] using hx⟩
  | k + 1, x, hx => by
    rw [succ_nsmul] at hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.1 hx
    obtain ⟨l, hl, hlA, rfl⟩ := mem_nsmul_list A k hu
    exact ⟨v :: l, by simp [hl], by
      intro y hy; rcases List.mem_cons.1 hy with rfl | h; exacts [hv, hlA y h], by
      simp [add_comm]⟩

/-- the sumset `2Z̃ + kA(d) + H` -/
noncomputable def selS (Ω : Q → Set ℝ) (d : ℝ) (H : AddSubgroup Q) (Z : Finset Q) (k : ℕ) : Finset Q :=
  2 • Z + k • At Ω d + subF H

theorem img_subF {H U : AddSubgroup Q} (hHU : H ≤ U) : img (subF H) U = {0} := by
  ext y
  simp only [mem_img, subF, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨g, hg, rfl⟩; exact (QuotientAddGroup.eq_zero_iff g).2 (hHU hg)
  · rintro rfl; exact ⟨0, H.zero_mem, rfl⟩

theorem selS_closed (Ω : Q → Set ℝ) (d : ℝ) (H : AddSubgroup Q) (Z : Finset Q) (k : ℕ) :
    H ≤ stabQ (selS Ω d H Z k) := by
  apply le_stabQ
  intro x hx g hg
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.1 hx
  refine Finset.mem_add.2 ⟨u, hu, g + v, ?_, by abel⟩
  simp only [subF, mem_filter, mem_univ, true_and] at hv ⊢
  exact H.add_mem hg hv

theorem img_selS {H U : AddSubgroup Q} (hHU : H ≤ U) (Ω : Q → Set ℝ) (d : ℝ) (Z : Finset Q) (k : ℕ) :
    img (selS Ω d H Z k) U = 2 • img Z U + k • img (At Ω d) U := by
  unfold selS
  rw [img_add, img_add, img_nsmul, img_nsmul, img_subF hHU]
  ext y; simp [Finset.mem_add]

/-- **(L1)** for the selected quotient -/
theorem select_L1 {Ω : Q → Set ℝ} {d : ℝ} {H : AddSubgroup Q} {Z : Finset Q} (hZ : Z.Nonempty) {k : ℕ}
    (hA : (At Ω d).Nonempty) {ν : Q} (hν : ν ∉ selS Ω d H Z k) :
    let U := stabQ (selS Ω d H Z k)
    H ≤ U ∧ (ν : Q ⧸ U) ∉ 2 • img Z U + k • img (At Ω d) U ∧
      (2 • img Z U + k • img (At Ω d) U).addStab = {0} ∧
      k * ((img (At Ω d) U).card - 1) + 2 * (img Z U).card ≤ U.index := by
  intro U
  have hHU : H ≤ U := selS_closed Ω d H Z k
  have hSne : (selS Ω d H Z k).Nonempty := by
    unfold selS
    exact ((hZ.nsmul).add (hA.nsmul)).add ⟨0, by simp [subF]⟩
  have hγ : (ν : Q ⧸ U) ∉ 2 • img Z U + k • img (At Ω d) U := by
    rw [← img_selS hHU Ω d Z k]; exact fun h => hν (stabQ_mem h)
  have hst : (2 • img Z U + k • img (At Ω d) U).addStab = {0} := by
    rw [← img_selS hHU Ω d Z k]; exact stabQ_trivial hSne
  refine ⟨hHU, hγ, hst, ?_⟩
  have := L1_count (hZ.image _) (hA.image _) k hst hγ
  rwa [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]

end Shortcut.W8LOW.Low
