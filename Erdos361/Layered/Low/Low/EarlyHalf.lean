import Erdos361.Layered.Low.Low.L2

/-! # W8LOW: early labels of a dense class (rank-two case of prop:cj-lowcut)

* `early_half`: if `φ_y > d - (β_y + τ)/2` (`β_y ≤ τ ≤ d`), more than half of the labels of `y` have a point `≤ τ`;
* `early_pair`: then every label of the class `2y` is a sum of two such early labels (pigeonhole). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset MeasureTheory Set Erdos361.Final Erdos361.W0Contract

namespace Shortcut.W8LOW.Low

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ} {U : AddSubgroup Q}

theorem vol_le_of_lb (g : Q) {v b : ℝ} (hb : ∀ x ∈ Ω g, 0 < x → x ≤ v → b ≤ x) :
    (volume (Ω g ∩ Icc 0 v)).toReal ≤ max 0 (v - b) := by
  have hsub : Ω g ∩ Icc 0 v ⊆ {0} ∪ Icc b v := by
    rintro x ⟨hx, h0, hv⟩
    rcases h0.lt_or_eq with h | h
    · exact Or.inr ⟨hb x hx h hv, hv⟩
    · exact Or.inl h.symm
  have h1 : volume (Ω g ∩ Icc 0 v) ≤ ENNReal.ofReal (v - b) := by
    calc volume (Ω g ∩ Icc 0 v) ≤ volume ({0} ∪ Icc b v) := measure_mono hsub
      _ ≤ volume ({0} : Set ℝ) + volume (Icc b v) := measure_union_le _ _
      _ = ENNReal.ofReal (v - b) := by simp [Real.volume_Icc]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal'] at this
  rw [max_comm]; exact this

/-- labels of `y` with a point `≤ τ` -/
noncomputable def early (Ω : Q → Set ℝ) (U : AddSubgroup Q) (y : Q ⧸ U) (τ : ℝ) : Finset Q :=
  (lab U y).filter fun g => ∃ x ∈ Ω g, x ≤ τ

theorem early_half (C : Clock Ω ν σ a d) (y : Q ⧸ U) {τ : ℝ} (hτ1 : birth Ω d U y ≤ τ) (hτ2 : τ ≤ d)
    (hφ : d - (birth Ω d U y + τ) / 2 < phi Ω d U y) :
    (lab U y).card < 2 * (early Ω U y τ).card := by
  have hd : 0 ≤ d := C.ha.le.trans C.had
  have hphi : phi Ω d U y * (lab U y).card = ∑ g ∈ lab U y, (volume (Ω g ∩ Icc 0 d)).toReal := by
    unfold phi sc
    have h1 := card_lab_mul_index U y
    have hQ := card_pos' (Q := Q)
    rw [← h1]
    have hI := index_pos U
    have hL : ((lab U y).card : ℝ) ≠ 0 := by
      intro h; rw [h, zero_mul] at h1; linarith
    field_simp
  have hLpos : (0 : ℝ) < (lab U y).card := by
    have h1 := card_lab_mul_index U y
    have hI := index_pos U
    have : (0 : ℝ) < (lab U y).card * U.index := by rw [h1]; exact card_pos'
    exact pos_of_mul_pos_left this hI.le
  by_contra hle
  push Not at hle
  set E := early Ω U y τ
  set β := birth Ω d U y
  set L := lab U y
  have hEL : E ⊆ L := filter_subset _ _
  have hE : ∀ g ∈ E, (volume (Ω g ∩ Icc 0 d)).toReal ≤ d - β := by
    intro g hg
    have := vol_le_of_lb (Ω := Ω) g (v := d) (b := β)
      (fun x hx h0 hxd => birth_le_of hd (hEL hg) hx h0 hxd)
    have hβd : β ≤ d := birth_le hd y
    rwa [max_eq_right (by linarith)] at this
  have hN : ∀ g ∈ L \ E, (volume (Ω g ∩ Icc 0 d)).toReal ≤ d - τ := by
    intro g hg
    obtain ⟨hgL, hgE⟩ := mem_sdiff.1 hg
    have := vol_le_of_lb (Ω := Ω) g (v := d) (b := τ) (fun x hx _ _ => by
      by_contra hlt; push Not at hlt
      exact hgE (mem_filter.2 ⟨hgL, x, hx, hlt.le⟩))
    rwa [max_eq_right (by linarith)] at this
  have hsum : ∑ g ∈ L, (volume (Ω g ∩ Icc 0 d)).toReal ≤ E.card * (d - β) + (L.card - E.card) * (d - τ) := by
    rw [← Finset.sum_sdiff hEL]
    have h1 := Finset.sum_le_sum hN
    have h2 := Finset.sum_le_sum hE
    simp only [sum_const, nsmul_eq_mul] at h1 h2
    rw [card_sdiff_of_subset hEL] at h1
    have : ((L.card - E.card : ℕ) : ℝ) = L.card - E.card := by
      rw [Nat.cast_sub (Finset.card_le_card hEL)]
    rw [this] at h1
    linarith
  have hle' : (2 : ℝ) * E.card ≤ L.card := by exact_mod_cast hle
  have hmono : E.card * (d - β) + (L.card - E.card) * (d - τ) ≤ L.card * (d - (β + τ) / 2) := by
    nlinarith
  have : phi Ω d U y * L.card ≤ L.card * (d - (β + τ) / 2) := by linarith
  have : phi Ω d U y ≤ d - (β + τ) / 2 := by nlinarith
  linarith

theorem early_pair (C : Clock Ω ν σ a d) (y : Q ⧸ U) {τ : ℝ} (hτ1 : birth Ω d U y ≤ τ) (hτ2 : τ ≤ d)
    (hφ : d - (birth Ω d U y + τ) / 2 < phi Ω d U y) {c : Q} (hc : (c : Q ⧸ U) = y + y) :
    ∃ e₁ ∈ early Ω U y τ, ∃ e₂ ∈ early Ω U y τ, e₁ + e₂ = c := by
  have hh := early_half C y hτ1 hτ2 hφ
  set E := early Ω U y τ
  have hEL : E ⊆ lab U y := filter_subset _ _
  set R := E.image fun e => c - e
  have hRL : R ⊆ lab U y := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.1 hx
    rw [mem_lab, QuotientAddGroup.mk_sub, hc, mem_lab.1 (hEL he)]; abel
  have hR : R.card = E.card := card_image_of_injective _ (fun a b h => by simpa using h)
  have hint : (E ∩ R).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have := card_union_of_disjoint (disjoint_iff_inter_eq_empty.2 hne)
    have := Finset.card_le_card (union_subset hEL hRL)
    omega
  obtain ⟨x, hx⟩ := hint
  obtain ⟨hxE, hxR⟩ := mem_inter.1 hx
  obtain ⟨e, he, rfl⟩ := mem_image.1 hxR
  exact ⟨c - e, hxE, e, he, by abel⟩

end Shortcut.W8LOW.Low
