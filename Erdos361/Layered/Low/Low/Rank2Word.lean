import Erdos361.Layered.Low.Low.EarlyHalf
import Erdos361.Layered.Low.Low.SubClass
import Erdos361.Layered.Low.Low.RowsH

/-! # W8LOW: the word bound of the rank-two half-full case (prop:cj-lowcut)

`rank2_word`: `y` a half-full `U`-class, `ν̄ = (2+l) y` (`l ≥ 2`), `β_y ≤ τ ≤ d`, `φ_y > d - (β_y+τ)/2` ⇒
`1 + a ≤ 2d + (l-2) β_y + 2τ` (a half-full `H`-class `z ⊆ y` twice, `l-2` earliest points of `y`, and two early
points of `y` completing the label sum, then classrows (g) on `G/H`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset MeasureTheory Set Erdos361.Final Erdos361.W0Contract

namespace Shortcut.W8LOW.Low

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ}

theorem birth_le_pt (C : Clock Ω ν σ a d) {H : AddSubgroup Q} (hσH : σ ∈ H) {g : Q} {x : ℝ} (hx : x ∈ Ω g)
    (hxd : x ≤ d) : birth Ω d H (g : Q ⧸ H) ≤ max x a := by
  have hd : 0 ≤ d := C.ha.le.trans C.had
  rcases (C.adm.nonnegative g x hx).lt_or_eq with h0 | h0
  · exact (birth_le_of hd (mem_lab.2 rfl) hx h0 hxd).trans (le_max_left _ _)
  · have h1 : x + a ∈ Ω (g + σ) := C.adm.additive _ _ _ _ hx C.root
    rw [← h0, zero_add] at h1
    have h2 : ((g + σ : Q) : Q ⧸ H) = (g : Q ⧸ H) := by
      rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff σ).2 hσH, add_zero]
    have := birth_le_of hd (mem_lab.2 h2) h1 C.ha C.had
    exact this.trans (le_max_right _ _)

theorem rank2_word (C : Clock Ω ν σ a d) {H U : AddSubgroup Q} (hσH : σ ∈ H) (hHU : H ≤ U)
    {y : Q ⧸ U} (hy : HalfFull Ω a d U y) {l : ℕ} (hl : 2 ≤ l) (hγ : (ν : Q ⧸ U) = (2 + l) • y)
    {τ : ℝ} (hτ1 : birth Ω d U y ≤ τ) (hτ2 : τ ≤ d) (hφ : d - (birth Ω d U y + τ) / 2 < phi Ω d U y) :
    1 + a ≤ 2 * d + (l - 2) * birth Ω d U y + 2 * τ := by
  have hd : 0 ≤ d := C.ha.le.trans C.had
  have hσU : σ ∈ U := hHU hσH
  obtain ⟨zl, hzl, hz⟩ := halfFull_sub hHU hy
  have hyA : Active Ω d U y := HalfFull.active C hy
  have hβa : a ≤ birth Ω d U y := le_birth C y
  apply le_of_forall_pos_le_add
  intro ε hε
  have hε' : 0 < ε / ((l : ℝ) + 1) := by positivity
  obtain ⟨g0, hg0, x0, hx0, -, hx0d, hx0l⟩ := birth_approx' hd hyA hε' C.adm.nonnegative
  set c : Q := ν - zl - zl - (l - 2) • g0
  have hc : (c : Q ⧸ U) = y + y := by
    simp only [c, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_nsmul, hzl, mem_lab.1 hg0, hγ]
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [show 2 + (m + 2) = m + 4 by ring, add_nsmul]
    abel
  obtain ⟨e₁, he₁, e₂, he₂, hsum⟩ := early_pair C y hτ1 hτ2 hφ hc
  obtain ⟨-, x₁, hx₁, hx₁τ⟩ := mem_filter.1 he₁
  obtain ⟨-, x₂, hx₂, hx₂τ⟩ := mem_filter.1 he₂
  -- the word on `Q/H`
  set w : List (Q ⧸ H) := (e₁ : Q ⧸ H) :: (e₂ : Q ⧸ H) :: List.replicate (l - 2) (g0 : Q ⧸ H)
  have hact : ∀ v ∈ w, Active Ω d H v := by
    intro v hv
    simp only [w, List.mem_cons, List.mem_replicate] at hv
    rcases hv with rfl | rfl | ⟨-, rfl⟩
    · exact ⟨e₁, mem_lab.2 rfl, x₁, hx₁, hx₁τ.trans hτ2⟩
    · exact ⟨e₂, mem_lab.2 rfl, x₂, hx₂, hx₂τ.trans hτ2⟩
    · exact ⟨g0, mem_lab.2 rfl, x0, hx0, hx0d⟩
  have hws : (zl : Q ⧸ H) + zl + w.sum = (ν : Q ⧸ H) := by
    have hQ : zl + zl + (e₁ + (e₂ + (l - 2) • g0)) = ν := by
      rw [← add_assoc e₁, hsum]; simp only [c]; abel
    simp only [w, List.sum_cons, List.sum_replicate]
    rw [← hQ]
    simp only [QuotientAddGroup.mk_add, QuotientAddGroup.mk_nsmul]
  have hrow := rows_g C hσH _ _ hz hz w hact hws
  have h1 := half_le (Ω := Ω) (a := a) hd (zl : Q ⧸ H)
  have hb1 := birth_le_pt C hσH hx₁ (hx₁τ.trans hτ2)
  have hb2 := birth_le_pt C hσH hx₂ (hx₂τ.trans hτ2)
  have hb0 := birth_le_pt C hσH hx0 hx0d
  have hτa : a ≤ τ := hβa.trans hτ1
  have hsumw : (w.map (birth Ω d H)).sum ≤ 2 * τ + (l - 2) * (birth Ω d U y + ε / (l + 1)) := by
    simp only [w, List.map_cons, List.map_replicate, List.sum_cons, List.sum_replicate, nsmul_eq_mul]
    have e1 : birth Ω d H (e₁ : Q ⧸ H) ≤ τ := hb1.trans (max_le hx₁τ hτa)
    have e2 : birth Ω d H (e₂ : Q ⧸ H) ≤ τ := hb2.trans (max_le hx₂τ hτa)
    have e0 : birth Ω d H (g0 : Q ⧸ H) ≤ birth Ω d U y + ε / (l + 1) :=
      hb0.trans (max_le hx0l.le (by linarith))
    have hl2 : ((l - 2 : ℕ) : ℝ) = (l : ℝ) - 2 := by
      rw [Nat.cast_sub hl]; norm_num
    rw [hl2]
    have : (0 : ℝ) ≤ (l : ℝ) - 2 := by
      have : (2 : ℝ) ≤ l := by exact_mod_cast hl
      linarith
    nlinarith
  have hεl : ((l : ℝ) - 2) * (ε / (l + 1)) ≤ ε := by
    have hlp : (0 : ℝ) < (l : ℝ) + 1 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hlp]
    nlinarith
  nlinarith

end Shortcut.W8LOW.Low
