import Erdos361.Layered.Low.P8.Node
import Mathlib.Data.List.TakeWhile

/-! # W8LOW: soundness of the pair improvement `pairImprove` of `p8final` -/

set_option autoImplicit false

namespace Shortcut.W8LOW.P8

open Finset

theorem foldl_inv_mem {α β : Type*} (P : β → Prop) (f : β → α → β) (L : List α) (init : β)
    (h0 : P init) (hs : ∀ acc a, a ∈ L → P acc → P (f acc a)) : P (L.foldl f init) := by
  induction L generalizing init with
  | nil => simpa using h0
  | cons a L ih =>
    simp only [List.foldl_cons]
    exact ih _ (hs _ _ (by simp) h0) (fun acc b hb => hs acc b (by simp [hb]))

theorem sum_take_drop_aux (W : List ℚ) (j : ℕ) : ∀ c : ℕ, j + 1 + c ≤ W.length →
    (((W.drop (j + 1)).take c).sum : ℚ) = ∑ s ∈ Ico (j + 1) (j + 1 + c), W.getD s 0 := by
  intro c
  induction c with
  | zero => intro _; simp
  | succ c ih =>
    intro hc
    rw [List.take_add_one, List.sum_append, ih (by omega),
      show j + 1 + (c + 1) = (j + 1 + c) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    congr 1
    rw [List.getElem?_drop]
    have hlt : j + 1 + c < W.length := by omega
    rw [List.getElem?_eq_getElem hlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    simp

theorem sum_drop_take (W : List ℚ) (j i : ℕ) (hi : i ≤ W.length) :
    (((W.drop (j + 1)).take (i - (j + 1))).sum : ℚ) = ∑ s ∈ Ico (j + 1) i, W.getD s 0 := by
  rcases le_or_gt i (j + 1) with h | h
  · rw [Nat.sub_eq_zero_of_le h, List.take_zero, List.sum_nil, Finset.Ico_eq_empty_of_le h, Finset.sum_empty]
  · have := sum_take_drop_aux W j (i - (j + 1)) (by omega)
    rwa [show j + 1 + (i - (j + 1)) = i by omega] at this

/-- **pair improvement is sound**: every candidate bounds the true prefix sum `∑_{s ≤ i} w_s`. -/
theorem pairImprove_sound (C : Coef) (M L : ℕ) (b : ℚ) (v W R p : List ℚ) (i : ℕ) (pi1 : ℚ)
    (w : ℕ → ℝ) (hWlen : i < W.length)
    (hW : ∀ s ≤ i, w s ≤ (W.getD s 0 : ℝ))
    (hp : ∀ j ≤ i, ∑ s ∈ range j, w s ≤ (p.getD j 0 : ℝ))
    (hpair : ∀ j < i, ∀ m t : ℕ, 1 ≤ m → 1 ≤ t → m + t ≤ 8 →
      (m : ℚ) * v.getD j 0 + t * v.getD i 0 ≤ b →
      (m : ℝ) * w j + t * w i ≤ (C.bnd M L m t : ℝ) ∧
      ((C.bnd M L m t : ℚ) < m * R.getD j 0 + t * R.getD i 0 → (m : ℝ) * w j + t * w i ≤ 1))
    (hpi1 : ∑ s ∈ range (i + 1), w s ≤ (pi1 : ℝ)) :
    ∑ s ∈ range (i + 1), w s ≤ (pairImprove C M L b v W R p i pi1 : ℝ) := by
  unfold pairImprove
  -- the invariant of the three nested folds
  have key : ∀ (j : ℕ), j < i → ∀ (m t : ℕ), 1 ≤ m → m ≤ 7 → 1 ≤ t → m + t ≤ 8 →
      (m : ℚ) * v.getD j 0 + t * v.getD i 0 ≤ b →
      ∑ s ∈ range (i + 1), w s ≤ (((p.getD j 0 + ((W.drop (j + 1)).take (i - (j + 1))).sum +
        (( if (m : ℚ) * R.getD j 0 + t * R.getD i 0 > C.bnd M L m t then 1 else C.bnd M L m t) +
          max 0 ((m : ℚ) - t) * W.getD i 0 + max 0 ((t : ℚ) - m) * W.getD j 0) / (max m t : ℕ)) : ℚ) : ℝ) := by
    intro j hj m t hm1 hm7 ht1 ht7 hleg
    obtain ⟨hC, h1⟩ := hpair j hj m t hm1 ht1 ht7 hleg
    have hpj := hp j hj.le
    rw [sum_drop_take W j i hWlen.le]
    -- split the prefix sum
    have hsplit : ∑ s ∈ range (i + 1), w s =
        ∑ s ∈ range j, w s + w j + ∑ s ∈ Ico (j + 1) i, w s + w i := by
      rw [Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico _ (show j ≤ i by omega),
        ← Finset.sum_Ico_consecutive _ (show j ≤ j + 1 by omega) (show j + 1 ≤ i by omega),
        Finset.sum_Ico_succ_top (le_refl j), Finset.Ico_self, Finset.sum_empty, zero_add]
      ring
    have hmid : ∑ s ∈ Ico (j + 1) i, w s ≤ ∑ s ∈ Ico (j + 1) i, (W.getD s 0 : ℝ) :=
      Finset.sum_le_sum fun s hs => hW s (by simp at hs; omega)
    -- the pair
    set Cv : ℚ := if (m : ℚ) * R.getD j 0 + t * R.getD i 0 > C.bnd M L m t then 1 else C.bnd M L m t
    have hCv : (m : ℝ) * w j + t * w i ≤ (Cv : ℝ) := by
      simp only [Cv]
      split_ifs with hgt
      · push_cast; exact h1 hgt
      · exact hC
    have hwi := hW i le_rfl
    have hwj := hW j hj.le
    have hpairsum : w j + w i ≤ (((Cv + max 0 ((m : ℚ) - t) * W.getD i 0 + max 0 ((t : ℚ) - m) * W.getD j 0) /
        (max m t : ℕ) : ℚ) : ℝ) := by
      push_cast
      rcases le_total t m with htm | htm
      · have hmax : (max m t : ℕ) = m := max_eq_left htm
        rw [max_eq_left (show (t : ℝ) ≤ m by exact_mod_cast htm), max_eq_right (by exact_mod_cast (show (0:ℝ) ≤ (m:ℝ) - t by
          have : (t : ℝ) ≤ m := by exact_mod_cast htm
          linarith) : (0:ℝ) ≤ (m:ℝ) - t), max_eq_left (by
          have : (t : ℝ) ≤ m := by exact_mod_cast htm
          linarith : (t:ℝ) - m ≤ 0)]
        rw [le_div_iff₀ (by exact_mod_cast (show 0 < m by omega))]
        have : ((m : ℝ) - t) * w i ≤ ((m : ℝ) - t) * (W.getD i 0 : ℝ) :=
          mul_le_mul_of_nonneg_left hwi (by have h' : (t : ℝ) ≤ m := (by exact_mod_cast htm); linarith)
        nlinarith
      · have hmax : (max m t : ℕ) = t := max_eq_right htm
        rw [max_eq_right (show (m : ℝ) ≤ t by exact_mod_cast htm), max_eq_left (by
          have : (m : ℝ) ≤ t := by exact_mod_cast htm
          linarith : (m:ℝ) - t ≤ 0), max_eq_right (by
          have : (m : ℝ) ≤ t := by exact_mod_cast htm
          linarith : (0:ℝ) ≤ (t:ℝ) - m)]
        rw [le_div_iff₀ (by exact_mod_cast (show 0 < t by omega))]
        have : ((t : ℝ) - m) * w j ≤ ((t : ℝ) - m) * (W.getD j 0 : ℝ) :=
          mul_le_mul_of_nonneg_left hwj (by have h' : (m : ℝ) ≤ t := (by exact_mod_cast htm); linarith)
        nlinarith
    rw [hsplit]
    push_cast at hpairsum ⊢
    linarith
  -- now the folds
  apply foldl_inv_mem (fun acc : ℚ => ∑ s ∈ range (i + 1), w s ≤ (acc : ℝ)) _ _ _ hpi1
  intro acc j hj hacc
  rw [List.mem_range] at hj
  apply foldl_inv_mem (fun acc : ℚ => ∑ s ∈ range (i + 1), w s ≤ (acc : ℝ)) _ _ _ hacc
  intro acc m hm hacc
  rw [List.mem_range'] at hm
  obtain ⟨m', hm', rfl⟩ := hm
  apply foldl_inv_mem (fun acc : ℚ => ∑ s ∈ range (i + 1), w s ≤ (acc : ℝ)) _ _ _ hacc
  intro acc t ht hacc
  have htl := List.mem_takeWhile_imp ht
  have htr := (List.takeWhile_sublist _).subset ht
  rw [List.mem_range'] at htr
  obtain ⟨t', ht', rfl⟩ := htr
  simp only [decide_eq_true_eq] at htl
  dsimp only
  split
  · exact hacc
  · rw [Rat.cast_min]
    refine le_min hacc ?_
    exact key j hj (1 + 1 * m') (1 + 1 * t') (by omega) (by omega) (by omega) (by omega) htl

end Shortcut.W8LOW.P8
