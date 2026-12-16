import Erdos361.Layered.Window.MixedRayCore
import Erdos361.Layered.Window.Ray.KneserTools
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Real.Archimedean

/-! # WIN ray-price lemma: choice of `X, Y` without integration (§2 "有限和写法")

Sort `A` by cost, apply `MixedRay.two_prefixes`, add the origin to both prefixes. -/

set_option autoImplicit false
namespace Shortcut.WIN.Ray
open Finset

theorem select {G : Type*} [DecidableEq G] [Zero G] (A : Finset G) (w : G → ℝ)
    (h0 : (0 : G) ∈ A) (hw0 : w 0 = 0) (hnn : ∀ x ∈ A, 0 ≤ w x) (hlt : ∀ x ∈ A, w x < 1)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : K < 2 * ∑ x ∈ A, (1 - w x)) :
    ∃ X Y : Finset G, X ⊆ A ∧ Y ⊆ A ∧ (0 : G) ∈ X ∧ (0 : G) ∈ Y ∧
      (∀ x ∈ X, ∀ y ∈ Y, w x + w y < 1) ∧ K < (X.card : ℝ) + Y.card := by
  set R := A.card with hR
  let f : Fin R → ℝ := fun i => w (A.equivFin.symm i)
  let σ := Tuple.sort f
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  let elt : ℕ → G := fun i => if hi : i < R then (A.equivFin.symm (σ ⟨i, hi⟩) : G) else 0
  let v : ℕ → ℝ := fun i => w (elt i)
  have hvi : ∀ i (hi : i < R), v i = (f ∘ σ) ⟨i, hi⟩ := by
    intro i hi; simp [v, elt, hi, f]
  have heltA : ∀ i, i < R → elt i ∈ A := by
    intro i hi; simp only [elt, hi, dite_true]; exact Finset.coe_mem _
  have hinj : Set.InjOn elt (Finset.range R : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    simp only [elt, hi, hj, dite_true] at hij
    have := σ.injective (A.equivFin.symm.injective (Subtype.ext hij))
    simpa using this
  have hRpos : 0 < R := Finset.card_pos.mpr ⟨0, h0⟩
  -- the cost sum
  have hsum : ∑ i ∈ range R, v i = ∑ x ∈ A, w x := by
    rw [Finset.sum_range (fun i => v i)]
    have : ∀ i : Fin R, v i = f (σ i) := fun i => hvi i i.isLt
    simp_rw [this]
    rw [Equiv.sum_comp σ f]
    show ∑ i : Fin R, w (A.equivFin.symm i) = _
    rw [Equiv.sum_comp A.equivFin.symm (fun x : A => w x)]
    exact Finset.sum_coe_sort A w
  -- v 0 = 0
  have hv0 : v 0 = 0 := by
    obtain ⟨j, hj⟩ : ∃ j : Fin R, (A.equivFin.symm (σ j) : G) = 0 := by
      refine ⟨σ.symm (A.equivFin ⟨0, h0⟩), ?_⟩
      simp
    have hle := hmono (show (⟨0, hRpos⟩ : Fin R) ≤ j from Nat.zero_le _)
    rw [hvi 0 hRpos]
    have : (f ∘ σ) j = 0 := by simp [f, hj, hw0]
    have hnn0 : 0 ≤ v 0 := hnn _ (heltA 0 hRpos)
    rw [hvi 0 hRpos] at hnn0
    linarith
  set k := ⌊K⌋₊
  have hk1 : K < k + 1 := Nat.lt_floor_add_one K
  have hkK : (k : ℝ) ≤ K := Nat.floor_le hK0
  have he : (k : ℝ) < 2 * ((R : ℝ) - ∑ i ∈ range R, v i) := by
    rw [hsum, Finset.sum_sub_distrib] at *
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hK
    linarith
  obtain ⟨x, y, hx0, hy0, hxR, hyR, hkxy, hxy⟩ := Shortcut.WIN.MixedRay.two_prefixes (v := v) (k := k)
    (r := R) (fun i hi => hnn _ (heltA i hi)) hv0 (fun i hi => hlt _ (heltA i hi))
    (fun i j hij hjR => by
      have hiR : i < R := by omega
      rw [hvi i hiR, hvi j hjR]; exact hmono (show (⟨i, hiR⟩ : Fin R) ≤ ⟨j, hjR⟩ from hij))
    he
  refine ⟨insert 0 ((range x).image elt), insert 0 ((range y).image elt), ?_, ?_,
    mem_insert_self _ _, mem_insert_self _ _, ?_, ?_⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact h0
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hz; exact heltA i (by simp at hi; omega)
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact h0
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hz; exact heltA i (by simp at hi; omega)
  · intro a ha b hb
    rcases mem_insert.mp ha with rfl | ha
    · rw [hw0, zero_add]
      rcases mem_insert.mp hb with rfl | hb
      · rw [hw0]; norm_num
      · obtain ⟨j, hj, rfl⟩ := mem_image.mp hb; exact hlt _ (heltA j (by simp at hj; omega))
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      rcases mem_insert.mp hb with rfl | hb
      · rw [hw0, add_zero]; exact hlt _ (heltA i (by simp at hi; omega))
      · obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
        exact hxy i (by simpa using hi) j (by simpa using hj)
  · have hcx : ((range x).image elt).card = x := by
      rw [card_image_of_injOn (hinj.mono (by simp; omega)), card_range]
    have hcy : ((range y).image elt).card = y := by
      rw [card_image_of_injOn (hinj.mono (by simp; omega)), card_range]
    have h1 := card_le_card (subset_insert 0 ((range x).image elt))
    have h2 := card_le_card (subset_insert 0 ((range y).image elt))
    rw [hcx] at h1; rw [hcy] at h2
    have : k + 1 ≤ (insert 0 ((range x).image elt)).card + (insert 0 ((range y).image elt)).card := by
      omega
    have : ((k + 1 : ℕ) : ℝ) ≤ (((insert 0 ((range x).image elt)).card +
        (insert 0 ((range y).image elt)).card : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith

end Shortcut.WIN.Ray
