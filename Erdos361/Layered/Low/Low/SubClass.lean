import Erdos361.Layered.Low.Low.SelAvoid

/-! # W8LOW: classes of a larger subgroup are averages of sub-classes

* `sum_lab_fiber`: `Σ_{g ∈ c} f g = Σ_{y ⊆ c} Σ_{g ∈ y} f g` for `H ≤ U`;
* `sum_lab_le`: per-`H`-class bounds `Σ_y f ≤ m |H|` give `Σ_c f ≤ m |U|`;
* `halfFull_sub`: a half-full `U`-class contains a half-full `H`-class;
* `halfFull_mem_T`: hence it lies in `T = (halfL H)‾`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset MeasureTheory Erdos361.Final

namespace Shortcut.W8LOW.Low

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ}

/-- the `H`-classes inside the `U`-class `c` -/
noncomputable def subs (H U : AddSubgroup Q) (c : Q ⧸ U) : Finset (Q ⧸ H) :=
  (lab U c).image ((↑) : Q → Q ⧸ H)

theorem lab_filter {H U : AddSubgroup Q} (hHU : H ≤ U) {c : Q ⧸ U} {y : Q ⧸ H} (hy : y ∈ subs H U c) :
    (lab U c).filter (fun g : Q => ((g : Q ⧸ H)) = y) = lab H y := by
  obtain ⟨g0, hg0, rfl⟩ := mem_image.1 hy
  ext g
  rw [mem_filter, mem_lab, mem_lab]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [← mem_lab.1 hg0]
    apply QuotientAddGroup.eq.2
    exact hHU (QuotientAddGroup.eq.1 h)

theorem sum_lab_fiber {H U : AddSubgroup Q} (hHU : H ≤ U) (c : Q ⧸ U) (f : Q → ℝ) :
    ∑ g ∈ lab U c, f g = ∑ y ∈ subs H U c, ∑ g ∈ lab H y, f g := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := lab U c) (t := subs H U c) (g := ((↑) : Q → Q ⧸ H))
    (fun g hg => mem_image_of_mem _ hg)]
  exact Finset.sum_congr rfl fun y hy => by rw [lab_filter hHU hy]

theorem sum_lab_le {H U : AddSubgroup Q} (hHU : H ≤ U) (c : Q ⧸ U) (f : Q → ℝ) (m : ℝ)
    (h : ∀ y ∈ subs H U c, ∑ g ∈ lab H y, f g ≤ m * (lab H y).card) :
    ∑ g ∈ lab U c, f g ≤ m * (lab U c).card := by
  have hc : ((lab U c).card : ℝ) = ∑ y ∈ subs H U c, ((lab H y).card : ℝ) := by
    have := sum_lab_fiber hHU c (fun _ => (1 : ℝ))
    simpa using this
  rw [sum_lab_fiber hHU, hc, Finset.mul_sum]
  exact Finset.sum_le_sum h

theorem halfFull_sub {H U : AddSubgroup Q} (hHU : H ≤ U) {c : Q ⧸ U} (hc : HalfFull Ω a d U c) :
    ∃ g : Q, (g : Q ⧸ U) = c ∧ HalfFull Ω a d H (g : Q ⧸ H) := by
  by_contra hno
  push Not at hno
  obtain ⟨v, hv0, hvd, hv⟩ := hc
  have hb : ∀ y ∈ subs H U c, ∑ g ∈ lab H y, (volume (win Ω a v g)).toReal ≤
      (a * (Fintype.card Q : ℝ) / (2 * H.index) / (lab H y).card) * (lab H y).card := by
    intro y hy
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hy
    have hnh := hno g (mem_lab.1 hg)
    have hle : str Ω a H (g : Q ⧸ H) v ≤ a / (2 * H.index) := by
      by_contra hlt; exact hnh ⟨v, hv0, hvd, lt_of_not_ge hlt⟩
    unfold str at hle
    have hpos : (0 : ℝ) < (lab H (g : Q ⧸ H)).card := by
      exact_mod_cast Finset.card_pos.2 ⟨g, mem_lab.2 rfl⟩
    rw [div_mul_cancel₀ _ hpos.ne']
    rw [div_le_iff₀ card_pos'] at hle
    calc _ ≤ a / (2 * H.index) * Fintype.card Q := hle
      _ = _ := by ring
  -- all the per-class bounds have the same constant `a |Q| / (2 [Q:H] |H|) = a/2`
  have hconst : ∀ y : Q ⧸ H, a * (Fintype.card Q : ℝ) / (2 * H.index) / (lab H y).card = a / 2 := by
    intro y
    have h1 := card_lab_mul_index H y
    have hI := index_pos H
    have hL : (0 : ℝ) < (lab H y).card := by
      have : ((lab H y).card : ℝ) * H.index > 0 := by rw [h1]; exact card_pos'
      exact pos_of_mul_pos_left this hI.le
    rw [← h1]; field_simp
  have hb' : ∀ y ∈ subs H U c, ∑ g ∈ lab H y, (volume (win Ω a v g)).toReal ≤ a / 2 * (lab H y).card := by
    intro y hy; have := hb y hy; rwa [hconst] at this
  have hU := sum_lab_le hHU c _ _ hb'
  have h1 := card_lab_mul_index U c
  have hI := index_pos U
  unfold str at hv
  rw [lt_div_iff₀ card_pos'] at hv
  rw [← h1] at hv
  have : a / (2 * U.index) * ((lab U c).card * U.index) = a / 2 * (lab U c).card := by
    field_simp
  linarith

theorem halfFull_mem_T {H U : AddSubgroup Q} (hHU : H ≤ U) {c : Q ⧸ U} (hc : HalfFull Ω a d U c) :
    c ∈ img (halfL Ω a d H) U := by
  obtain ⟨g, rfl, hg⟩ := halfFull_sub hHU hc
  exact mem_img.2 ⟨g, by simp [halfL, hg], rfl⟩

end Shortcut.W8LOW.Low
