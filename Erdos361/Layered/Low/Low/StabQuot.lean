import Erdos361.Layered.Low.Low.Reflect
import Erdos361.Layered.Low.Low.WinQuot
import Erdos361.W0.Vendor.MulStab

/-! # W8LOW: quotient by the stabiliser of a sumset (the final quotient of prop:cj-lowcut)

* `stabQ_mem`: for `U = Stab_Q(S)`, `x̄ ∈ S̄ ⇒ x ∈ S`;
* `stabQ_trivial`: `Stab(S̄) = {0}` in `Q/U` (vendored `addStab_image_coe_quotient`);
* `img_nsmul`: `(kA)‾ = k·Ā`;
* `L1_count`: `Stab(2T+kB) = {0}`, `γ ∉ 2T+kB` ⇒ `k(|B|-1) + 2|T| ≤ |C|` (iterated Kneser, `kneserL`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset

namespace Shortcut.W8LOW.Low

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- the stabiliser of `S` as a subgroup -/
def stabQ (S : Finset Q) : AddSubgroup Q := AddAction.stabilizer Q (S : Set Q)

theorem stabQ_mem {S : Finset Q} {x : Q} (hx : (x : Q ⧸ stabQ S) ∈ img S (stabQ S)) : x ∈ S := by
  obtain ⟨s, hs, hsx⟩ := mem_img.1 hx
  have hm : x - s ∈ stabQ S := by
    rw [QuotientAddGroup.eq] at hsx
    have : -s + x = x - s := by abel
    rw [← this]; exact hsx
  have h2 : (x - s) +ᵥ (S : Set Q) = S := hm
  have : x ∈ (x - s) +ᵥ (S : Set Q) := ⟨s, hs, by simp⟩
  rw [h2] at this; exact_mod_cast this

theorem stabQ_trivial {S : Finset Q} (hS : S.Nonempty) : (img S (stabQ S)).addStab = {0} := by
  have := Finset.addStab_image_coe_quotient hS
  unfold img stabQ; convert this

theorem le_stabQ {S : Finset Q} {H : AddSubgroup Q} (h : ∀ x ∈ S, ∀ g ∈ H, g + x ∈ S) : H ≤ stabQ S := by
  intro g hg
  show g ∈ AddAction.stabilizer Q (S : Set Q)
  rw [AddAction.mem_stabilizer_iff]
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩; exact h x hx g hg
  · intro x hx
    refine ⟨-g + x, h x hx (-g) (H.neg_mem hg), by simp⟩

theorem img_nsmul (A : Finset Q) (H : AddSubgroup Q) : ∀ k : ℕ, img (k • A) H = k • img A H
  | 0 => by ext y; simp [img]
  | k + 1 => by rw [succ_nsmul, succ_nsmul, img_add, img_nsmul A H k]

/-- **(L1), count**: trivial stabiliser and `γ ∉ 2T + kB` ⇒ `k(|B|-1) + 2|T| ≤ |C|` -/
theorem L1_count {C : Type*} [AddCommGroup C] [Fintype C] [DecidableEq C] {T B : Finset C}
    (hT : T.Nonempty) (hB : B.Nonempty) (k : ℕ) (hst : (2 • T + k • B).addStab = {0}) {γ : C}
    (hγ : γ ∉ 2 • T + k • B) : k * (B.card - 1) + 2 * T.card ≤ Fintype.card C := by
  set L : List (Finset C) := T :: T :: List.replicate k B
  have hsum : L.sum = 2 • T + k • B := by
    simp only [L, List.sum_cons, List.sum_replicate, two_nsmul, add_assoc]
  have hK := kneserL L (by simp [L]) (by
    intro S hS
    simp only [L, List.mem_cons, List.mem_replicate] at hS
    rcases hS with rfl | rfl | ⟨_, rfl⟩ <;> assumption)
  rw [hsum, hst] at hK
  have e0 : ∀ S : Finset C, S + {0} = S := fun S => by
    ext x; simp [Finset.mem_add]
  simp only [L, e0, List.map_cons, List.map_replicate, List.sum_cons, List.sum_replicate,
    smul_eq_mul, List.length_cons, List.length_replicate, Finset.card_singleton, mul_one] at hK
  have hlt : (2 • T + k • B).card < Fintype.card C :=
    Finset.card_lt_univ_of_notMem hγ
  rcases Nat.eq_zero_or_pos B.card with h0 | _
  · exact absurd h0 (Finset.card_ne_zero.2 hB)
  · have : k * (B.card - 1) + k = k * B.card := by
      rw [← Nat.mul_succ]; congr 1; omega
    nlinarith

end Shortcut.W8LOW.Low
