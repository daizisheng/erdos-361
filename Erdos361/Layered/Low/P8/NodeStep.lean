import Erdos361.Layered.Low.P8.NodeInv

/-! # W8LOW: the fold invariant of `nodeStep` -/

set_option autoImplicit false

namespace Shortcut.W8LOW.P8

open Finset

/-- invariant after `i` steps of the window loop -/
def NInv (M : ℕ) (u : ℝ) (wf Fs : ℝ → ℝ) (i : ℕ) (st : St) : Prop :=
  (st.ok = true → False) ∧
  (st.ok = false →
    st.W.length = i ∧ st.R.length = i ∧ st.p.length = i + 1 ∧
    (∀ s < i, wf (u - s) ≤ (st.W.getD s 0 : ℝ)) ∧
    (∀ s < i, ∃ y : ℝ, y ≤ Fs (u - s) ∧ ((st.R.getD s 0 : ℚ) : ℝ) ≤ rankR M (u - s) y) ∧
    (∀ j ≤ i, ∑ s ∈ range j, wf (u - s) ≤ (st.p.getD j 0 : ℝ)))

theorem vlist_getD (n : ℕ) (uu : ℚ) (i : ℕ) (hi : i < n) :
    ((List.range n).map fun i : ℕ => uu - (i : ℚ)).getD i 0 = uu - i := by
  rw [List.getD_eq_getElem?_getD]
  simp [hi]

section Step

variable {C : Coef} {M L : ℕ} {H B : ℝ} {u h U : ℝ} {wf Fs : ℝ → ℝ}

theorem step_inv (S : Sys C M L H B u h U wf Fs) (Hq Bq : ℚ) (hHq : (Hq : ℝ) = H) (hBq : (Bq : ℝ) = B)
    (hH3 : 3 ≤ H) (hB : 0 ≤ B) (Cnn : ∀ k, 0 ≤ C.p k ∧ 0 ≤ C.d k ∧ 0 ≤ C.f k)
    {n depth : ℕ} {l uu : ℚ} (hlU : (l : ℝ) ≤ U) (hUu : U ≤ uu) (hnl : (n : ℚ) ≤ l) (hun : uu ≤ n + 1)
    (i : ℕ) (hi : i < n) (st : St) (hI : NInv M u wf Fs i st) :
    NInv M u wf Fs (i + 1)
      (nodeStep C M L n depth (Hq * uu + 1) (Bq * l) ((List.range n).map fun i : ℕ => uu - (i : ℚ)) st i) := by
  have hnU : (n : ℝ) ≤ U := le_trans (by exact_mod_cast hnl) hlU
  have hUn : U ≤ n + 1 := le_trans hUu (by exact_mod_cast hun)
  have hT : B * l < ∑ s ∈ range n, wf (u - s) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlU hB) (total_gt S hnU hUn)
  obtain ⟨hok, hrest⟩ := hI
  cases hst : st.ok
  swap
  · exact absurd hst hok
  obtain ⟨hWl, hRl, hpl, hW, hR, hp⟩ := hrest hst
  have hyF : (((Bq * l - st.p.getD i 0 : ℚ)) : ℝ) ≤ Fs (u - i) := by
    have h1 := hp i le_rfl
    have h2 := score_lb S n i
    push_cast; rw [hBq]; linarith
  have hi1 : (i : ℝ) + 1 ≤ uu := by
    have : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hi
    linarith
  have hz1v := window_bound' S hUu hH3 Hq hHq Cnn i hi1 _ hyF
  unfold nodeStep
  simp only [hst, vlist_getD n uu i hi, Bool.false_eq_true, if_false]
  generalize hy : Bq * l - st.p.getD i 0 = y at hyF hz1v ⊢
  generalize hz1 : stepZ1 C M (Hq * uu + 1) (uu - i) y = z1 at hz1v ⊢
  have hRt : ((rank M (uu - i) y : ℚ) : ℝ) ≤ rankR M (u - i) (y : ℝ) := by
    rw [rank_cast]; push_cast
    exact rank_le_true S (by linarith [S.u_le_U]) hyF
  generalize hRi : rank M (uu - i) y = Ri at hRt ⊢
  by_cases hR1 : 1 < Ri
  · rw [if_pos hR1]
    refine ⟨fun _ => ?_, fun h => by simp at h⟩
    have h1 := S.rank_le _ _ (by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith) hyF
    have h2 : (1 : ℝ) < Ri := by exact_mod_cast hR1
    linarith
  rw [if_neg hR1]
  have hz : wf (u - i) ≤ ((if i = 0 then z1 else min z1 (st.W.getD (i - 1) 0) : ℚ) : ℝ) := by
    split_ifs with h0
    · exact hz1v
    · push_cast
      refine le_min hz1v ?_
      have h1 := hW (i - 1) (by omega)
      have h2 : wf (u - i) ≤ wf (u - ((i - 1 : ℕ) : ℝ)) :=
        S.mono _ _ (by rw [Nat.cast_sub (by omega)]; push_cast; linarith)
          (by have : (0 : ℝ) ≤ ((i - 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
      linarith
  generalize hzd : (if i = 0 then z1 else min z1 (st.W.getD (i - 1) 0)) = z at hz ⊢
  -- the extended lists
  have hW' : ∀ s ≤ i, wf (u - s) ≤ ((st.W ++ [z]).getD s 0 : ℝ) := by
    intro s hs
    rw [getD_snoc, hWl]
    rcases Nat.lt_or_ge s i with h | h
    · rw [if_pos h]; exact hW s h
    · rw [if_neg (by omega), if_pos (by omega)]
      have : s = i := by omega
      subst this; exact hz
  have hR' : ∀ s ≤ i, ∃ y' : ℝ, y' ≤ Fs (u - s) ∧
      (((st.R ++ [Ri]).getD s 0 : ℚ) : ℝ) ≤ rankR M (u - s) y' := by
    intro s hs
    rw [getD_snoc, hRl]
    rcases Nat.lt_or_ge s i with h | h
    · rw [if_pos h]; exact hR s h
    · rw [if_neg (by omega), if_pos (by omega)]
      have : s = i := by omega
      subst this; exact ⟨y, hyF, hRt⟩
  have hpair : ∀ j < i, ∀ m t : ℕ, 1 ≤ m → 1 ≤ t → m + t ≤ 8 →
      (m : ℚ) * ((List.range n).map fun i : ℕ => uu - (i : ℚ)).getD j 0 +
        t * ((List.range n).map fun i : ℕ => uu - (i : ℚ)).getD i 0 ≤ Hq * uu + 1 →
      (m : ℝ) * wf (u - j) + t * wf (u - i) ≤ (C.bnd M L m t : ℝ) ∧
      ((C.bnd M L m t : ℚ) < m * (st.R ++ [Ri]).getD j 0 + t * (st.R ++ [Ri]).getD i 0 →
        (m : ℝ) * wf (u - j) + t * wf (u - i) ≤ 1) := by
    intro j hj m t hm ht hmt hleg
    rw [vlist_getD n uu j (by omega), vlist_getD n uu i hi] at hleg
    have hleg' : (m : ℝ) * (uu - j) + t * (uu - i) ≤ H * uu + 1 := by
      have : (((m : ℚ) * (uu - j) + t * (uu - i) : ℚ) : ℝ) ≤ ((Hq * uu + 1 : ℚ) : ℝ) := by
        exact_mod_cast hleg
      push_cast at this ⊢; rw [← hHq]; linarith
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hji : (j : ℝ) ≤ i := by exact_mod_cast (by omega : j ≤ i)
    have hL' := legal_pair_clip S hUu m t hj0 hi0 (by linarith) (by linarith) hleg'
    have hju : u - j ≤ u := by linarith
    have hiu : u - i ≤ u := by linarith
    refine ⟨S.pairC m t _ _ hm ht (Or.inl hmt) hju hiu hL', fun hlt => ?_⟩
    obtain ⟨yj, hyj, hRj⟩ := hR' j (by omega)
    obtain ⟨yi, hyi, hRi'⟩ := hR' i le_rfl
    apply S.pair1 m t _ _ yj yi hm ht (Or.inl hmt) hju hiu hL' hyj hyi
    have h1 : ((C.bnd M L m t : ℚ) : ℝ) < (((m : ℚ) * (st.R ++ [Ri]).getD j 0 +
        t * (st.R ++ [Ri]).getD i 0 : ℚ) : ℝ) := by exact_mod_cast hlt
    push_cast at h1
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    nlinarith [mul_le_mul_of_nonneg_left hRj hm0, mul_le_mul_of_nonneg_left hRi' ht0]
  have hpi1 : ∑ s ∈ range (i + 1), wf (u - s) ≤ ((st.p.getD i 0 + z : ℚ) : ℝ) := by
    rw [sum_range_succ]; push_cast; linarith [hp i le_rfl]
  have hpi' : ∑ s ∈ range (i + 1), wf (u - s) ≤
      ((if 5 ≤ depth ∨ n ≤ 8 then pairImprove C M L (Hq * uu + 1)
          ((List.range n).map fun i : ℕ => uu - (i : ℚ)) (st.W ++ [z]) (st.R ++ [Ri]) st.p i
          (st.p.getD i 0 + z) else st.p.getD i 0 + z : ℚ) : ℝ) := by
    split_ifs
    · exact pairImprove_sound C M L _ _ _ _ _ i _ (fun s => wf (u - s)) (by simp [hWl]) hW'
        (fun j hj => hp j hj) hpair hpi1
    · exact hpi1
  generalize hpd : (if 5 ≤ depth ∨ n ≤ 8 then pairImprove C M L (Hq * uu + 1)
          ((List.range n).map fun i : ℕ => uu - (i : ℚ)) (st.W ++ [z]) (st.R ++ [Ri]) st.p i
          (st.p.getD i 0 + z) else st.p.getD i 0 + z) = pi' at hpi' ⊢
  split_ifs with hex
  · refine ⟨fun _ => ?_, fun h => by simp at h⟩
    have hle : ∀ s ∈ Ico (i + 1) n, wf (u - s) ≤ (z : ℝ) := by
      intro s hs
      rw [Finset.mem_Ico] at hs
      have : ((i : ℕ) : ℝ) ≤ s := by exact_mod_cast (by omega : i ≤ s)
      exact le_trans (S.mono _ _ (by linarith) (by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)) hz
    have hsum := Finset.sum_le_sum hle
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
    have hsplit := Finset.sum_range_add_sum_Ico (fun s : ℕ => wf (u - s)) (show i + 1 ≤ n by omega)
    have hex' : (((pi' + ((n - 1 - i : ℕ) : ℚ) * z : ℚ)) : ℝ) ≤ ((Bq * l : ℚ) : ℝ) := by
      exact_mod_cast hex.2
    push_cast at hex'
    rw [show n - 1 - i = n - (i + 1) by omega] at hex'
    rw [hBq] at hex'
    linarith
  · refine ⟨fun h => by simp at h, fun _ => ⟨by simp [hWl], by simp [hRl], by simp [hpl], ?_, ?_, ?_⟩⟩
    · intro s hs; exact hW' s (by omega)
    · intro s hs; exact hR' s (by omega)
    · intro j hj
      rw [getD_snoc, hpl]
      rcases Nat.lt_or_ge j (i + 1) with h | h
      · rw [if_pos h]; exact hp j (by omega)
      · rw [if_neg (by omega), if_pos (by omega)]
        have : j = i + 1 := by omega
        subst this; exact hpi'

end Step

end Shortcut.W8LOW.P8
