import Erdos361.Layered.Low.P8.Block

/-! # W8LOW: the node invariant of `p8final` (pair indices, fold invariant, `nodeOK_sound`) -/

set_option autoImplicit false

namespace Shortcut.W8LOW.P8

open Finset

theorem mem_pairIdx {N : ℕ} {r : ℤ} {i : ℕ} (hi : i ∈ pairIdx N r) :
    2 * (i : ℤ) ≤ r ∧ r - i < N ∧ i < N := by
  unfold pairIdx at hi
  simp only [List.mem_map, List.mem_range] at hi
  obtain ⟨s, hs, rfl⟩ := hi
  have hlo : (0 : ℤ) ≤ max 0 (r - N + 1) := le_max_left _ _
  have hs' : (s : ℤ) < min (N : ℤ) (r / 2 + 1) - max 0 (r - N + 1) := by
    have := Int.lt_toNat.1 hs; omega
  have e : (((max 0 (r - N + 1) + s).toNat : ℕ) : ℤ) = max 0 (r - N + 1) + s := Int.toNat_of_nonneg (by omega)
  rw [e]
  have h1 : max 0 (r - N + 1) + s < min (N : ℤ) (r / 2 + 1) := by omega
  have h2 : max 0 (r - N + 1) + s < r / 2 + 1 := lt_of_lt_of_le h1 (min_le_right _ _)
  have h3 : max 0 (r - N + 1) + s < N := lt_of_lt_of_le h1 (min_le_left _ _)
  have h4 : r - N + 1 ≤ max 0 (r - N + 1) := le_max_right _ _
  refine ⟨by omega, by omega, ?_⟩
  have : ((max 0 (r - N + 1) + s).toNat : ℤ) < N := by rw [e]; exact h3
  exact_mod_cast this

theorem pairIdx_sorted (N : ℕ) (r : ℤ) : (pairIdx N r).Pairwise (· < ·) := by
  unfold pairIdx
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.pairwise_lt_range)
  intro a b _ _ hab
  have hlo : (0 : ℤ) ≤ max 0 (r - N + 1) := le_max_left _ _
  omega


theorem getD_snoc (l : List ℚ) (a : ℚ) (s : ℕ) :
    (l ++ [a]).getD s 0 = if s < l.length then l.getD s 0 else if s = l.length then a else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.getElem?_append_left h1]
  · subst h2; simp
  · rw [List.getElem?_append_right (by omega)]
    have : s - l.length ≠ 0 := by omega
    simp [this]

section Inv

variable {C : Coef} {M L : ℕ} {H B : ℝ} {u h U : ℝ} {wf Fs : ℝ → ℝ}

/-- the windows have nothing beyond index `⌊u⌋` -/
theorem w_zero (S : Sys C M L H B u h U wf Fs) {s : ℕ} (hs : ⌊u⌋₊ ≤ s) : wf (u - s) = 0 := by
  apply (S.zero _ _).1
  have h1 : (⌊u⌋₊ : ℝ) ≤ s := by exact_mod_cast hs
  have h2 := Nat.lt_floor_add_one u
  linarith

/-- the true total over the node's windows exceeds `B·U` -/
theorem total_gt (S : Sys C M L H B u h U wf Fs) {n : ℕ} (hnU : (n : ℝ) ≤ U) (hUn : U ≤ n + 1) :
    B * U < ∑ s ∈ range n, wf (u - s) := by
  have hm := S.mass
  have hf1 : n ≤ ⌊U⌋₊ := Nat.le_floor hnU
  have hf2 : ⌊U⌋₊ ≤ n + 1 := by
    have := Nat.floor_le_floor (show U ≤ ((n + 1 : ℕ) : ℝ) by push_cast; exact hUn)
    rwa [Nat.floor_natCast] at this
  rcases Nat.eq_or_lt_of_le hf1 with he | hlt
  · rwa [← he] at hm
  · have he : ⌊U⌋₊ = n + 1 := by omega
    rw [he, Finset.sum_range_succ] at hm
    have hz : wf (u - n) = 0 := (S.zero _ (by linarith [S.u_le_U])).1
    rw [hz, add_zero] at hm
    exact hm

/-- the score at window `s` is at least the total minus the earlier windows -/
theorem score_lb (S : Sys C M L H B u h U wf Fs) (n s : ℕ) :
    ∑ r ∈ range n, wf (u - r) - ∑ r ∈ range s, wf (u - r) ≤ Fs (u - s) := by
  rw [S.score s]
  have hnn : ∀ r : ℕ, 0 ≤ wf (u - r) := fun r => S.wf_nn _
  rcases le_total n s with hns | hsn
  · have : ∑ r ∈ range n, wf (u - r) ≤ ∑ r ∈ range s, wf (u - r) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hns) (fun r _ _ => hnn r)
    have : 0 ≤ ∑ r ∈ Ico s ⌊u⌋₊, wf (u - r) := Finset.sum_nonneg fun r _ => hnn r
    linarith
  · rw [← Finset.sum_range_add_sum_Ico _ hsn, add_sub_cancel_left]
    -- `∑_{Ico s n} ≤ ∑_{Ico s ⌊u⌋}`: the extra terms vanish
    calc ∑ r ∈ Ico s n, wf (u - r) = ∑ r ∈ (Ico s n).filter (· < ⌊u⌋₊), wf (u - r) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro r _
          split_ifs with hr
          · rfl
          · exact w_zero S (not_lt.1 hr)
      _ ≤ ∑ r ∈ Ico s ⌊u⌋₊, wf (u - r) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun r _ _ => hnn r)
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_Ico] at hr ⊢
          omega

end Inv

end Shortcut.W8LOW.P8
