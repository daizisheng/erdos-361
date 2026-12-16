import Erdos361.Layered.Low.P8.Pair

/-! # W8LOW: soundness of the block-pair bound (`blockZ`) of `p8final` -/

set_option autoImplicit false

namespace Shortcut.W8LOW.P8

open Finset

/-- indices covered by the pairs `(i, J i)` of a list -/
def remSet (J : ℕ → ℕ) (L : List ℕ) : Finset ℕ := L.toFinset ∪ (L.map J).toFinset

theorem block_sound (n : ℕ) (J : ℕ → ℕ) (w : ℕ → ℝ) (Wv Cc : ℕ → ℝ) :
    ∀ (L : List ℕ), L.Pairwise (· < ·) → (∀ i ∈ L, i ≤ J i ∧ J i < n) →
      (∀ i ∈ L, ∀ i' ∈ L, i < i' → J i' < J i) →
      (∀ s < n, w s ≤ Wv s) →
      (∀ i ∈ L, (i ≠ J i → w i + w (J i) ≤ Cc i) ∧ (i = J i → 2 * w i ≤ Cc i)) →
      ∀ z : ℝ, ∑ s ∈ range n, w s + ∑ s ∈ remSet J L, (Wv s - w s) ≤ z →
      ∑ s ∈ range n, w s ≤ L.foldl (fun z i => z - max 0 (Wv i + Wv (J i) - Cc i) / (if i = J i then 2 else 1)) z := by
  intro L
  induction L with
  | nil => intro _ _ _ _ _ z hz; simpa [remSet] using hz
  | cons i L ih =>
    intro hsort hJ hdec hW hpair z hz
    simp only [List.foldl_cons]
    rw [List.pairwise_cons] at hsort
    have hJi := hJ i (by simp)
    have hW' : ∀ s < n, 0 ≤ Wv s - w s := fun s hs => by linarith [hW s hs]
    -- `i` and `J i` are not covered by the tail
    have hnot : ∀ i' ∈ L, i' ≠ i ∧ i' ≠ J i ∧ J i' ≠ i ∧ J i' ≠ J i := by
      intro i' hi'
      have h1 := hsort.1 i' hi'
      have h2 := hdec i (by simp) i' (by simp [hi']) h1
      have h3 := (hJ i' (by simp [hi'])).1
      omega
    have hi_notin : i ∉ remSet J L := by
      simp only [remSet, Finset.mem_union, List.mem_toFinset, List.mem_map, not_or, not_exists, not_and]
      exact ⟨fun h => (hnot i h).1 rfl, fun i' hi' h => (hnot i' hi').2.2.1 h⟩
    have hj_notin : J i ∉ remSet J L := by
      simp only [remSet, Finset.mem_union, List.mem_toFinset, List.mem_map, not_or, not_exists, not_and]
      exact ⟨fun h => (hnot (J i) h).2.1 rfl, fun i' hi' h => (hnot i' hi').2.2.2 h⟩
    apply ih hsort.2 (fun i' hi' => hJ i' (by simp [hi'])) (fun a ha b hb hab => hdec a (by simp [ha]) b (by simp [hb]) hab)
      hW (fun i' hi' => hpair i' (by simp [hi']))
    obtain ⟨hp1, hp2⟩ := hpair i (by simp)
    have hrem : remSet J (i :: L) = insert i (insert (J i) (remSet J L)) := by
      ext s; simp [remSet]; tauto
    rw [hrem] at hz
    by_cases hij : i = J i
    · have hins : insert i (insert (J i) (remSet J L)) = insert i (remSet J L) := by rw [← hij]; simp
      rw [hins, Finset.sum_insert hi_notin] at hz
      rw [if_pos hij]
      have h2 := hp2 hij
      have hwi := hW i (by omega)
      have : max 0 (Wv i + Wv (J i) - Cc i) / 2 ≤ Wv i - w i := by
        rw [← hij, div_le_iff₀ (by norm_num)]
        apply max_le <;> linarith
      linarith
    · rw [Finset.sum_insert (by simp [hij, hi_notin]), Finset.sum_insert hj_notin] at hz
      rw [if_neg hij, div_one]
      have h1 := hp1 hij
      have hwi := hW i (by omega)
      have hwj := hW (J i) hJi.2
      have : max 0 (Wv i + Wv (J i) - Cc i) ≤ (Wv i - w i) + (Wv (J i) - w (J i)) := by
        apply max_le <;> linarith
      linarith

/-- the start: `∑ w + ∑_{rem} (W - w) ≤ ∑ W` -/
theorem block_start (n : ℕ) (J : ℕ → ℕ) (w Wv : ℕ → ℝ) (L : List ℕ) (hJ : ∀ i ∈ L, i ≤ J i ∧ J i < n)
    (hW : ∀ s < n, w s ≤ Wv s) :
    ∑ s ∈ range n, w s + ∑ s ∈ remSet J L, (Wv s - w s) ≤ ∑ s ∈ range n, Wv s := by
  have hsub : remSet J L ⊆ range n := by
    intro s hs
    simp only [remSet, Finset.mem_union, List.mem_toFinset, List.mem_map] at hs
    rw [Finset.mem_range]
    rcases hs with hs | ⟨i, hi, rfl⟩
    · have := hJ s hs; omega
    · exact (hJ i hi).2
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun s => Wv s - w s) hsub (fun s hs _ => by
    have := hW s (Finset.mem_range.1 hs); show 0 ≤ Wv s - w s; linarith)
  have e : ∑ s ∈ range n, (Wv s - w s) = ∑ s ∈ range n, Wv s - ∑ s ∈ range n, w s := Finset.sum_sub_distrib _ _
  linarith

end Shortcut.W8LOW.P8
