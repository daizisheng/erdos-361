-- W8T: verbatim copy of CoreJia/Shortcut/G62/PartG/ScreenSound.lean (only the namespace/module prefix renamed to
-- Shortcut.W8T.PG), so that W8T does not depend on G62 modules of the removal list.
import Erdos361.Layered.Below.PG.CheckSound

/-! # Part G: soundness of the screening (`screen1`) and of `checkZ`. -/

set_option autoImplicit false
noncomputable section
open Finset

namespace Shortcut.W8T.PG.ScreenSound

open Shortcut.W8T.PG Core Chk Bridge CheckSound

variable {n c m : ℕ}

/-- the code of an element: 2 in `K`, 1 in `L \ K`, 0 outside `L` -/
def cd (K L : Finset ℕ) (y : ℕ) : ℕ := if y ∈ K then 2 else if y ∈ L then 1 else 0

def cdj (K L : Finset ℕ) (i j : ℕ) : ℕ := if j = i then 0 else cd K L j

theorem mem_kp {i j a b y : ℕ} : y ∈ kp i j a b ↔ (y = i ∧ a = 2) ∨ (y = j ∧ j ≠ i ∧ b = 2) := by
  unfold kp
  by_cases ha : a = 2 <;> by_cases hb : (j ≠ i ∧ b = 2) <;> simp [ha, hb] <;> tauto

theorem mem_lp {i j a b y : ℕ} : y ∈ Chk.lp i j a b ↔ (y = i ∧ 1 ≤ a) ∨ (y = j ∧ j ≠ i ∧ 1 ≤ b) := by
  unfold Chk.lp
  by_cases ha : 1 ≤ a <;> by_cases hb : (j ≠ i ∧ 1 ≤ b) <;> simp [ha, hb] <;> tauto

theorem cd_two {K L : Finset ℕ} {y : ℕ} : cd K L y = 2 ↔ y ∈ K := by
  unfold cd; split_ifs <;> simp_all

theorem cd_one {K L : Finset ℕ} (hKL : K ⊆ L) {y : ℕ} : 1 ≤ cd K L y ↔ y ∈ L := by
  unfold cd; split_ifs with h1 h2 <;> simp_all
  exact hKL h1

theorem kp_sel {K L : Finset ℕ} {i j y : ℕ} :
    y ∈ kp i j (cd K L i) (cdj K L i j) ↔ (y = i ∨ (y = j ∧ j ≠ i)) ∧ y ∈ K := by
  rw [mem_kp]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, hji, h⟩)
    · exact ⟨Or.inl rfl, cd_two.mp h⟩
    · simp only [cdj, hji, if_false] at h
      exact ⟨Or.inr ⟨rfl, hji⟩, cd_two.mp h⟩
  · rintro ⟨rfl | ⟨rfl, hji⟩, hy⟩
    · exact Or.inl ⟨rfl, cd_two.mpr hy⟩
    · exact Or.inr ⟨rfl, hji, by simp only [cdj, hji, if_false]; exact cd_two.mpr hy⟩

theorem lp_sel {K L : Finset ℕ} (hKL : K ⊆ L) {i j y : ℕ} :
    y ∈ Chk.lp i j (cd K L i) (cdj K L i j) ↔ (y = i ∨ (y = j ∧ j ≠ i)) ∧ y ∈ L := by
  rw [mem_lp]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, hji, h⟩)
    · exact ⟨Or.inl rfl, (cd_one hKL).mp h⟩
    · simp only [cdj, hji, if_false] at h
      exact ⟨Or.inr ⟨rfl, hji⟩, (cd_one hKL).mp h⟩
  · rintro ⟨rfl | ⟨rfl, hji⟩, hy⟩
    · exact Or.inl ⟨rfl, (cd_one hKL).mpr hy⟩
    · exact Or.inr ⟨rfl, hji, by simp only [cdj, hji, if_false]; exact (cd_one hKL).mpr hy⟩

theorem cd_le (K L : Finset ℕ) (y : ℕ) : cd K L y ≤ 2 := by unfold cd; split_ifs <;> omega

theorem mem_codes (K L : Finset ℕ) (i j : ℕ) : (cd K L i, cdj K L i j) ∈ codes i j := by
  have h1 := cd_le K L i
  have h2 := cd_le K L j
  unfold codes cdj
  by_cases hij : i = j
  · subst hij
    simp only [if_true]
    interval_cases (cd K L i) <;> simp
  · simp only [hij, if_false, Ne.symm hij]
    interval_cases (cd K L i) <;> interval_cases (cd K L j) <;> simp



theorem getD_range_map {α : Type} (f : ℕ → α) (d : α) {y : ℕ} (hy : y < n) :
    ((Array.range n).map f).getD y d = f y := by
  simp [Array.getD_eq_getD_getElem?, hy]




theorem pjOK_spec (h : pjOK n c = true) : 0 < n ∧ ∀ z < n, ∀ i < n, pj n c z (pj n c z i) = i := by
  unfold pjOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact ⟨h.1, h.2⟩

theorem pj_lt (hn : 0 < n) (z i : ℕ) : pj n c z i < n := Nat.mod_lt _ hn


theorem sum_map_sub' {α : Type} (l : List α) (f g : α → ℤ) :
    (l.map fun i => f i - g i).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring








theorem rowOK_spec {p : Row} (h : rowOK n p = true) :
    0 < p.1 ∧ (∀ i < n, 0 ≤ p.2.getD i 0) ∧ 2 * ∑ i ∈ range n, p.2.getD i 0 ≤ n * (p.1 : ℤ) := by
  unfold rowOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  unfold sumZ at h3
  have e := list_filter_sum (n := n) (fun _ => true) (fun i => p.2.getD i 0)
  simp only [List.filter_true] at e
  rw [e] at h3
  simpa using h3




end Shortcut.W8T.PG.ScreenSound
