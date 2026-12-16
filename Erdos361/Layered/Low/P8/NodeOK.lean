import Erdos361.Layered.Low.P8.NodeStep

/-! # W8LOW: soundness of one bisection node of `p8final` (`nodeOK_sound`) -/

set_option autoImplicit false

namespace Shortcut.W8LOW.P8

open Finset

theorem list_sum_getD (l : List ℚ) : ((l.sum : ℚ) : ℝ) = ∑ s ∈ range l.length, ((l.getD s 0 : ℚ) : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, List.length_cons, Finset.sum_range_succ']
    rw [Rat.cast_add, ih]
    simp [add_comm]

theorem blockZ_cast (L : List ℕ) (J : ℕ → ℕ) (Wq Cq : ℕ → ℚ) (z : ℚ) :
    ((L.foldl (fun z i => z - max 0 (Wq i + Wq (J i) - Cq i) / (if i = J i then 2 else 1)) z : ℚ) : ℝ)
      = L.foldl (fun z i => z - max 0 ((Wq i : ℝ) + Wq (J i) - Cq i) / (if i = J i then 2 else 1)) (z : ℝ) := by
  induction L generalizing z with
  | nil => simp
  | cons i L ih =>
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    split_ifs <;> push_cast <;> ring_nf

theorem mem_mRange {L m : ℕ} (h : m ∈ mRange L) : 2 ≤ m ∧ m ≤ 6 := by
  unfold mRange at h
  split_ifs at h <;> simp at h <;> omega

theorem mem_mRange_used {L m : ℕ} (h : m ∈ mRange L) : pairUsed L m m := by
  unfold mRange at h
  unfold pairUsed
  split_ifs at h with hL <;> simp at h <;> omega

section Block

variable {C : Coef} {M L : ℕ} {H B : ℝ} {u h U : ℝ} {wf Fs : ℝ → ℝ}

/-- the block-pair reduction bounds the true total -/
theorem block_bound (S : Sys C M L H B u h U wf Fs) (Hq : ℚ) (hHq : (Hq : ℝ) = H)
    {n : ℕ} {uu : ℚ} (hUu : U ≤ uu) (hnu : (n : ℝ) ≤ uu) (st : St) (hWl : st.W.length = n)
    (hW : ∀ s < n, wf (u - s) ≤ (st.W.getD s 0 : ℝ))
    (hR : ∀ s < n, ∃ y : ℝ, y ≤ Fs (u - s) ∧ ((st.R.getD s 0 : ℚ) : ℝ) ≤ rankR M (u - s) y)
    (m : ℕ) (hm : m ∈ mRange L) :
    ∑ s ∈ range n, wf (u - s) ≤ (blockZ C M L n (Hq * uu + 1) uu st m : ℝ) := by
  obtain ⟨hm2, hm6⟩ := mem_mRange hm
  have hmq : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  set r : ℤ := ceilQ (2 * uu - (Hq * uu + 1) / m) with hr
  have hrge : 2 * uu - (Hq * uu + 1) / m ≤ (r : ℚ) := Int.le_ceil _
  set J : ℕ → ℕ := fun i => (r - i).toNat with hJ
  set C0 : ℚ := C.bnd M L m m / m with hC0
  set Cq : ℕ → ℚ := fun i => if st.R.getD i 0 + st.R.getD (J i) 0 > C0 then 1 / (m : ℚ) else C0 with hCq
  have hblk : blockZ C M L n (Hq * uu + 1) uu st m =
      (pairIdx n r).foldl (fun z i => z - max 0 (st.W.getD i 0 + st.W.getD (J i) 0 - Cq i) /
        (if i = J i then 2 else 1)) st.W.sum := rfl
  rw [hblk, blockZ_cast]
  have hJn : ∀ i ∈ pairIdx n r, i ≤ J i ∧ J i < n ∧ ((J i : ℕ) : ℤ) = r - i := by
    intro i hi
    obtain ⟨h1, h2, h3⟩ := mem_pairIdx hi
    have e : ((J i : ℕ) : ℤ) = r - i := Int.toNat_of_nonneg (by omega)
    refine ⟨?_, ?_, e⟩ <;> omega
  -- the pair bound for each block pair
  have hpairw : ∀ i ∈ pairIdx n r, wf (u - i) + wf (u - J i) ≤ ((Cq i : ℚ) : ℝ) := by
    intro i hi
    obtain ⟨hiJ, hJlt, e⟩ := hJn i hi
    have hilt : i < n := by omega
    -- legality of `m` copies of each time
    have hsum : ((i : ℕ) : ℚ) + ((J i : ℕ) : ℚ) = (r : ℚ) := by exact_mod_cast (by omega : (i : ℤ) + (J i : ℤ) = r)
    have hlegq : ((2 * m : ℕ) : ℚ) * uu - (m * ((i : ℚ) + (J i : ℚ))) ≤ Hq * uu + 1 := by
      rw [hsum]
      have := (le_div_iff₀ hmq).1 (show 2 * uu - r ≤ (Hq * uu + 1) / m by linarith)
      push_cast; nlinarith
    have hleg' : ((2 * m : ℕ) : ℝ) * uu - (m * ((i : ℝ) + (J i : ℝ))) ≤ H * uu + 1 := by
      rw [← hHq]; exact_mod_cast hlegq
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hJ0 : (0 : ℝ) ≤ (J i : ℕ) := Nat.cast_nonneg _
    have hJn' : ((J i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hJlt
    have hiJ' : (i : ℝ) ≤ (J i : ℕ) := by exact_mod_cast hiJ
    have hL := legal_pair_clip S hUu m m hi0 hJ0 (by linarith) (by linarith) (by push_cast at hleg'; linarith)
    have hiu : u - i ≤ u := by linarith
    have hJu : u - (J i : ℕ) ≤ u := by linarith
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hP := S.pairC m m _ _ (by omega) (by omega) (mem_mRange_used hm) hiu hJu hL
    have hC0r : ((C0 : ℚ) : ℝ) = (C.bnd M L m m : ℝ) / m := by rw [hC0]; push_cast; rfl
    simp only [hCq]
    split_ifs with hgt
    · -- supports too large: the pair carries at most `1`
      obtain ⟨yi, hyi, hRi⟩ := hR i hilt
      obtain ⟨yj, hyj, hRj⟩ := hR (J i) hJlt
      have h1 := S.pair1 m m _ _ yi yj (by omega) (by omega) (mem_mRange_used hm) hiu hJu hL hyi hyj (by
        have h2 : ((C0 : ℚ) : ℝ) < ((st.R.getD i 0 + st.R.getD (J i) 0 : ℚ) : ℝ) := by exact_mod_cast hgt
        rw [hC0r] at h2; push_cast at h2
        rw [div_lt_iff₀ hm0] at h2
        nlinarith)
      push_cast
      rw [le_div_iff₀ hm0]; linarith
    · rw [hC0r, le_div_iff₀ hm0]; linarith
  have hst := block_sound n J (fun s => wf (u - s)) (fun s => ((st.W.getD s 0 : ℚ) : ℝ)) (fun i => ((Cq i : ℚ) : ℝ))
    (pairIdx n r) (pairIdx_sorted n r) (fun i hi => ⟨(hJn i hi).1, (hJn i hi).2.1⟩)
    (fun i hi i' hi' hlt => by
      have := (hJn i hi).2.2; have := (hJn i' hi').2.2; omega)
    hW
    (fun i hi => ⟨fun _ => hpairw i hi, fun he => by
      have := hpairw i hi; rw [← he] at this; linarith⟩)
    (st.W.sum : ℝ) (by
      have := block_start n J (fun s => wf (u - s)) (fun s => ((st.W.getD s 0 : ℚ) : ℝ)) (pairIdx n r)
        (fun i hi => ⟨(hJn i hi).1, (hJn i hi).2.1⟩) hW
      rw [list_sum_getD, hWl]; exact this)
  exact hst

/-- **one node is sound**: if `nodeOK` accepts the node `[l, uu] ⊆ [n, n+1]`, no window system with
`U ∈ [l, uu]` exists. -/
theorem nodeOK_sound (S : Sys C M L H B u h U wf Fs) (Hq Bq : ℚ) (hHq : (Hq : ℝ) = H) (hBq : (Bq : ℝ) = B)
    (hH3 : 3 ≤ H) (hB : 0 ≤ B) (Cnn : ∀ k, 0 ≤ C.p k ∧ 0 ≤ C.d k ∧ 0 ≤ C.f k)
    {n depth : ℕ} {l uu : ℚ} (hlU : (l : ℝ) ≤ U) (hUu : U ≤ uu) (hnl : (n : ℚ) ≤ l) (hun : uu ≤ n + 1)
    (hok : nodeOK C M Hq Bq L n l uu depth = true) : False := by
  have hnU : (n : ℝ) ≤ U := le_trans (by exact_mod_cast hnl) hlU
  have hUn : U ≤ n + 1 := le_trans hUu (by exact_mod_cast hun)
  have hT : B * l < ∑ s ∈ range n, wf (u - s) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hlU hB) (total_gt S hnU hUn)
  have hInv := foldl_range_inv (nodeStep C M L n depth (Hq * uu + 1) (Bq * l)
      ((List.range n).map fun i : ℕ => uu - (i : ℚ))) (NInv M u wf Fs) ⟨[], [], [0], false⟩ n
    ⟨fun h => by simp at h, fun _ => ⟨rfl, rfl, rfl, fun s hs => by omega, fun s hs => by omega,
      fun j hj => by
        have : j = 0 := by omega
        subst this; simp⟩⟩
    (fun i st hi h => step_inv S Hq Bq hHq hBq hH3 hB Cnn hlU hUu hnl hun i hi st h)
  unfold nodeOK at hok
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hok
  generalize (List.range n).foldl (nodeStep C M L n depth (Hq * uu + 1) (Bq * l)
      ((List.range n).map fun i : ℕ => uu - (i : ℚ))) ⟨[], [], [0], false⟩ = st at hInv hok
  obtain ⟨hok1, hrest⟩ := hInv
  cases hst : st.ok
  swap
  · exact hok1 hst
  obtain ⟨hWl, -, -, hW, hR, hp⟩ := hrest hst
  rw [hst] at hok
  rcases hok with (hok | hok) | ⟨m, hm, hok⟩
  · simp at hok
  · have h1 := hp n le_rfl
    have h2 : ((st.p.getD n 0 : ℚ) : ℝ) ≤ ((Bq * l : ℚ) : ℝ) := by exact_mod_cast hok
    push_cast at h2; rw [hBq] at h2
    linarith
  · have h1 := block_bound S Hq hHq hUu (by linarith) st hWl hW hR m hm
    have h2 : ((blockZ C M L n (Hq * uu + 1) uu st m : ℚ) : ℝ) ≤ ((Bq * l : ℚ) : ℝ) := by exact_mod_cast hok
    push_cast at h2; rw [hBq] at h2
    linarith

/-- **bisection is sound** -/
theorem valid_sound (S : Sys C M L H B u h U wf Fs) (Hq Bq : ℚ) (hHq : (Hq : ℝ) = H) (hBq : (Bq : ℝ) = B)
    (hH3 : 3 ≤ H) (hB : 0 ≤ B) (Cnn : ∀ k, 0 ≤ C.p k ∧ 0 ≤ C.d k ∧ 0 ≤ C.f k) (n deep : ℕ) :
    ∀ (fuel : ℕ) (l uu : ℚ) (depth : ℕ), (l : ℝ) ≤ U → U ≤ uu → (n : ℚ) ≤ l → uu ≤ n + 1 →
      valid C M Hq Bq L n deep fuel l uu depth = true → False := by
  intro fuel
  induction fuel with
  | zero => intro l uu depth _ _ _ _ hv; simp [valid] at hv
  | succ fuel ih =>
    intro l uu depth hlU hUu hnl hun hv
    simp only [valid, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
    rcases hv with hv | ⟨⟨_, hv1⟩, hv2⟩
    · exact nodeOK_sound S Hq Bq hHq hBq hH3 hB Cnn hlU hUu hnl hun hv
    · have hluR : (l : ℝ) ≤ uu := le_trans hlU hUu
      have hlu : l ≤ uu := by exact_mod_cast hluR
      rcases le_total U (((l + uu) / 2 : ℚ) : ℝ) with hU | hU
      · exact ih l ((l + uu) / 2) (depth + 1) hlU hU hnl (by linarith) hv1
      · exact ih ((l + uu) / 2) uu (depth + 1) hU hUu (by linarith) hun hv2

end Block

end Shortcut.W8LOW.P8
