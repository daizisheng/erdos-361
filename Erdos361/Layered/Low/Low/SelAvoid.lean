import Erdos361.Layered.Low.Low.Select
import Erdos361.Layered.Low.Low.Slope

/-! # W8LOW: the two avoidance inputs of the selection (prop:cj-lowcut)

* `avoid_half` (case A): `ν ∉ 2Z̃ + kA(d) + H`, `Z̃` = labels of half-full `H`-classes, if `(k+2)d ≤ 1`
  (lem:cj-d23-classrows (g));
* `avoid_fam` (case B): `FamAvoid Ω σ ν k d` ⇒ `ν ∉ 2{0} + kA(d) + ⟨σ⟩`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset Erdos361.Final

namespace Shortcut.W8LOW.Low

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ}

/-- labels of half-full `H`-classes -/
noncomputable def halfL (Ω : Q → Set ℝ) (a d : ℝ) (H : AddSubgroup Q) : Finset Q :=
  univ.filter fun g => HalfFull Ω a d H (g : Q ⧸ H)

theorem active_of_At {H : AddSubgroup Q} {g : Q} (hg : g ∈ At Ω d) : Active Ω d H (g : Q ⧸ H) := by
  unfold At at hg
  obtain ⟨e, he, he0, hed⟩ := (mem_filter.1 hg).2
  exact ⟨g, mem_lab.2 rfl, e, he, hed⟩

theorem avoid_half (C : Clock Ω ν σ a d) {H : AddSubgroup Q} (hσH : σ ∈ H) {k : ℕ}
    (hkd : ((k : ℝ) + 2) * d ≤ 1) : ν ∉ selS Ω d H (halfL Ω a d H) k := by
  intro hν
  have hd : 0 ≤ d := C.ha.le.trans C.had
  unfold selS at hν
  obtain ⟨u, hu, h, hh, rfl⟩ := mem_add.1 hν
  obtain ⟨zz, hzz, x, hx, rfl⟩ := mem_add.1 hu
  rw [two_nsmul] at hzz
  obtain ⟨z, hz, w, hw, rfl⟩ := mem_add.1 hzz
  obtain ⟨l, hl, hlA, rfl⟩ := mem_nsmul_list _ k hx
  simp only [halfL, mem_filter, mem_univ, true_and] at hz hw
  simp only [subF, mem_filter, mem_univ, true_and] at hh
  have hsum : (z : Q ⧸ H) + w + (l.map ((↑) : Q → Q ⧸ H)).sum = ((z + w + l.sum + h : Q) : Q ⧸ H) := by
    have h0 : ((h : Q) : Q ⧸ H) = 0 := (QuotientAddGroup.eq_zero_iff h).2 hh
    have : ((l.sum : Q) : Q ⧸ H) = (l.map ((↑) : Q → Q ⧸ H)).sum :=
      map_list_sum (QuotientAddGroup.mk' H) l
    simp only [QuotientAddGroup.mk_add, h0, add_zero, this]
  have hrow := rows_g C hσH _ _ hz hw (l.map ((↑) : Q → Q ⧸ H))
    (by intro y hy; obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy; exact active_of_At (hlA g hg)) hsum
  have h1 := half_le (Ω := Ω) (a := a) hd (z : Q ⧸ H)
  have h2 := half_le (Ω := Ω) (a := a) hd (w : Q ⧸ H)
  have h3 : ((l.map ((↑) : Q → Q ⧸ H)).map (birth Ω d H)).sum ≤ k * d := by
    have := List.sum_le_card_nsmul ((l.map ((↑) : Q → Q ⧸ H)).map (birth Ω d H)) d
      (by intro x hx; obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact birth_le hd y)
    simpa [hl] using this
  have := C.ha
  nlinarith

theorem replicate_sum_At (k : ℕ) (t : ℝ) : ((List.replicate k t).map (At Ω)).sum = k • At Ω t := by
  rw [List.map_replicate, List.sum_replicate]

theorem cyc_eq_subF (σ : Q) : cyc σ = subF (AddSubgroup.zmultiples σ) := by
  ext g; rw [mem_cyc]; simp [subF]

theorem avoid_fam {k : ℕ} (h : FamAvoid Ω σ ν k d) :
    ν ∉ selS Ω d (AddSubgroup.zmultiples σ) {0} k := by
  unfold FamAvoid at h
  unfold selS
  rw [replicate_sum_At, cyc_eq_subF] at h
  have e : 2 • ({0} : Finset Q) + k • At Ω d = k • At Ω d := by
    ext x; simp [two_nsmul, Finset.mem_add]
  rwa [e]

end Shortcut.W8LOW.Low
