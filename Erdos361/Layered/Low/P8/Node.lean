import Erdos361.Layered.Low.P8.Rank

/-! # W8LOW: soundness of one bisection node of `p8final` (part 1: legality, window bounds) -/

set_option autoImplicit false

namespace Shortcut.W8LOW.P8

open Finset

section Node

variable {C : Coef} {M L : ℕ} {H B : ℝ} {u h U : ℝ} {wf Fs : ℝ → ℝ}

/-- legality at the checker point `uu ≥ U` transfers to the true point -/
theorem legal_transfer (S : Sys C M L H B u h U wf Fs) {uu : ℝ} (hUu : U ≤ uu) (k : ℕ) (I : ℝ)
    (hk : (k : ℝ) * uu - I ≤ H * uu + 1) : k ≤ ⌊H⌋₊ ∨ (k : ℝ) * u - I ≤ h * u + 1 := by
  by_cases hkH : k ≤ ⌊H⌋₊
  · exact Or.inl hkH
  · right
    have hk1 : ⌊H⌋₊ + 1 ≤ k := by omega
    have hrel := S.relax k hk1
    have hHk : H < k := by
      have hH0 : 0 ≤ H ∨ H < 0 := le_or_gt 0 H
      rcases hH0 with hH0 | hH0
      · have := Nat.lt_floor_add_one H
        have : ((⌊H⌋₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk1
        push_cast at this
        linarith
      · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
    have h2 : ((k : ℝ) - H) * U ≤ ((k : ℝ) - H) * uu := mul_le_mul_of_nonneg_left hUu (by linarith)
    nlinarith

/-- the single-window legality used by the checker (`k` copies of window `i`) -/
theorem legal_single (S : Sys C M L H B u h U wf Fs) {uu : ℝ} (hUu : U ≤ uu) (k i : ℕ)
    (hk : (k : ℝ) * (uu - i) ≤ H * uu + 1) : k ≤ ⌊H⌋₊ ∨ (k : ℝ) * (u - i) ≤ h * u + 1 := by
  rcases legal_transfer S hUu k (k * i) (by linarith [hk]) with h1 | h1
  · exact Or.inl h1
  · right; linarith

/-- pair legality after dropping copies at nonpositive true times (indices `a1, a2 ∈ [0, uu]`) -/
theorem legal_pair_clip (S : Sys C M L H B u h U wf Fs) {uu : ℝ} (hUu : U ≤ uu) (m t : ℕ) {a1 a2 : ℝ}
    (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h1u : a1 ≤ uu) (h2u : a2 ≤ uu)
    (hk : (m : ℝ) * (uu - a1) + t * (uu - a2) ≤ H * uu + 1) :
    m + t ≤ ⌊H⌋₊ ∨ (m : ℝ) * max 0 (u - a1) + t * max 0 (u - a2) ≤ h * u + 1 := by
  have hh : (⌊H⌋₊ : ℝ) ≤ h := S.floorH_le_h
  have hu1 := S.one_le_u
  have hh0 : 0 ≤ h := le_trans (Nat.cast_nonneg _) hh
  have auto : ∀ k : ℕ, k ≤ ⌊H⌋₊ → ∀ x : ℝ, 0 ≤ x → x ≤ u → (k : ℝ) * x ≤ h * u := by
    intro k hk x hx0 hxu
    have hkh : (k : ℝ) ≤ h := le_trans (by exact_mod_cast hk) hh
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [mul_le_mul_of_nonneg_left hxu hk0, mul_le_mul_of_nonneg_right hkh (by linarith : (0 : ℝ) ≤ u)]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hw1 : 0 ≤ (m : ℝ) * (uu - a1) := mul_nonneg hm0 (by linarith)
  have hw2 : 0 ≤ (t : ℝ) * (uu - a2) := mul_nonneg ht0 (by linarith)
  have hhu : 0 ≤ h * u + 1 := by positivity
  rcases le_or_gt (u - a1) 0 with c1 | c1 <;> rcases le_or_gt (u - a2) 0 with c2 | c2
  · right; rw [max_eq_left c1, max_eq_left c2]; simpa using hhu
  · right
    rw [max_eq_left c1, max_eq_right c2.le, mul_zero, zero_add]
    rcases legal_transfer S hUu t (t * a2) (by linarith) with h3 | h3
    · have := auto t h3 (u - a2) c2.le (by linarith); linarith
    · linarith
  · right
    rw [max_eq_right c1.le, max_eq_left c2, mul_zero, add_zero]
    rcases legal_transfer S hUu m (m * a1) (by linarith) with h3 | h3
    · have := auto m h3 (u - a1) c1.le (by linarith); linarith
    · linarith
  · rw [max_eq_right c1.le, max_eq_right c2.le]
    rcases legal_transfer S hUu (m + t) (m * a1 + t * a2) (by push_cast; linarith) with h3 | h3
    · exact Or.inl h3
    · right; push_cast at h3; linarith


theorem rankR_nonneg (M : ℕ) (x y : ℝ) : 0 ≤ rankR M x y := by
  unfold rankR
  split_ifs <;> first | exact le_rfl | norm_num

/-- the checker's support bound is below the true one (or the true one is moot) -/
theorem rank_le_true (S : Sys C M L H B u h U wf Fs) {t x y : ℝ} (htx : t ≤ x) (hy : y ≤ Fs t) :
    rankR M x y ≤ rankR M t y := by
  by_cases ht : 1 < t
  · exact rankR_anti M ht htx
  · have h0 := (S.zero t (not_lt.1 ht)).2
    rw [h0] at hy
    have : rankR M x y = 0 := by
      unfold rankR
      by_cases h1 : x ≤ 1
      · rw [if_pos h1, if_pos hy]
      · rw [if_neg h1]
        apply le_antisymm _ (le_max_left _ _)
        apply max_le le_rfl
        apply max_le
        · have : 2 * y / x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
          have : 0 ≤ max 0 (1 - 2 / x) / M := div_nonneg (le_max_left _ _) (Nat.cast_nonneg M)
          linarith
        · by_cases h2 : x < 2
          · rw [if_pos h2]; exact div_nonpos_of_nonpos_of_nonneg hy (by linarith)
          · rw [if_neg h2]
    rw [this]; exact rankR_nonneg M t y


theorem rank_cast (M : ℕ) (x y : ℚ) : ((rank M x y : ℚ) : ℝ) = rankR M (x : ℝ) (y : ℝ) := by
  unfold rank rankR
  have e1 : ((x : ℝ) ≤ 1) ↔ x ≤ 1 := by exact_mod_cast Iff.rfl
  have e2 : ((y : ℝ) ≤ 0) ↔ y ≤ 0 := by exact_mod_cast Iff.rfl
  have e3 : ((x : ℝ) < 2) ↔ x < 2 := by exact_mod_cast Iff.rfl
  by_cases h1 : x ≤ 1
  · rw [if_pos h1, if_pos (e1.2 h1)]
    by_cases h2 : y ≤ 0
    · rw [if_pos h2, if_pos (e2.2 h2)]; simp
    · rw [if_neg h2, if_neg (fun h => h2 (e2.1 h))]; simp
  · rw [if_neg h1, if_neg (fun h => h1 (e1.1 h))]
    by_cases h3 : x < 2
    · rw [if_pos h3, if_pos (e3.2 h3)]; push_cast; rfl
    · rw [if_neg h3, if_neg (fun h => h3 (e3.1 h))]; push_cast; rfl

theorem le_foldl_min {α : Type*} (g : α → ℚ) (w : ℝ) (L : List α) (z0 : ℚ) (h0 : w ≤ z0)
    (hg : ∀ a ∈ L, w ≤ g a) : w ≤ ((L.foldl (fun z a => min z (g a)) z0 : ℚ) : ℝ) := by
  induction L generalizing z0 with
  | nil => simpa using h0
  | cons a L ih =>
    simp only [List.foldl_cons]
    apply ih
    · push_cast; exact le_min h0 (hg a (by simp))
    · intro b hb; exact hg b (by simp [hb])

/-- **window bound** of one checker step: `wf (u - i)` is below the `z1` of `nodeStep` -/
theorem window_bound (S : Sys C M L H B u h U wf Fs) {uu : ℚ} (hUu : U ≤ uu) (hH3 : 3 ≤ H)
    (Hq : ℚ) (hHq : (Hq : ℝ) = H)
    (Cnn : ∀ k, 0 ≤ C.p k ∧ 0 ≤ C.d k ∧ 0 ≤ C.f k)
    (i : ℕ) (hi1 : (i : ℝ) + 1 ≤ uu) (yq : ℚ) (hy : (yq : ℝ) ≤ Fs (u - i)) :
    let b : ℚ := Hq * uu + 1
    let x : ℚ := uu - i
    let k := min 60 (floorN (b / x))
    wf (u - i) ≤ ((((List.range' k 2).filter fun j => decide (j ≤ 60)).foldl (fun z (j : ℕ) =>
      let r := min x (b / j)
      let e := (x - r) * C.d k
      let t0 := max (1 / (j : ℚ)) (min (C.p j) (C.d (j + 2) * max 0 (r - 1)))
      let t := if rank M r (yq - e) > C.p j then min t0 (C.f j) else t0
      min z (t + e)) (min (C.p k) (C.d k * (x - 1))) : ℚ) : ℝ) := by
  intro b x k
  have hxpos : (1 : ℝ) ≤ (x : ℝ) := by simp only [x]; push_cast; linarith
  have hxq : (0 : ℚ) < x := by exact_mod_cast (show (0 : ℝ) < (x : ℝ) by linarith)
  have htx : u - i ≤ (x : ℝ) := by
    simp only [x]; push_cast; linarith [S.u_le_U]
  -- `k ≥ 3` and `k x ≤ b`
  have hbx : (Hq : ℚ) ≤ b / x := by
    rw [le_div_iff₀ hxq]
    have : (Hq : ℝ) * (x : ℝ) ≤ (b : ℝ) := by
      simp only [b, x]; push_cast; rw [hHq]
      have : (0 : ℝ) ≤ H * i := mul_nonneg (by linarith) (Nat.cast_nonneg i)
      nlinarith
    exact_mod_cast this
  have h3q : (3 : ℚ) ≤ Hq := by exact_mod_cast (show (3 : ℝ) ≤ (Hq : ℝ) by rw [hHq]; exact hH3)
  have hk3 : 3 ≤ k := by
    have h3 : (3 : ℚ) ≤ b / x := le_trans h3q hbx
    have : 3 ≤ floorN (b / x) := by unfold floorN; exact Nat.le_floor (by exact_mod_cast h3)
    simp only [k]; omega
  have hk60 : k ≤ 60 := min_le_left _ _
  have hkx : (k : ℚ) * x ≤ b := by
    have h1 : (k : ℚ) ≤ b / x := by
      have : (floorN (b / x) : ℚ) ≤ b / x :=
        Nat.floor_le (le_trans (by norm_num : (0 : ℚ) ≤ 3) (le_trans h3q hbx))
      exact le_trans (by exact_mod_cast min_le_right _ _) this
    rwa [le_div_iff₀ hxq] at h1
  have hlegk := legal_single S hUu k i (by
    have : ((k : ℚ) : ℝ) * (x : ℝ) ≤ (b : ℝ) := by exact_mod_cast hkx
    simp only [x, b] at this; push_cast at this; rw [hHq] at this; linarith)
  have hw0 : 0 ≤ wf (u - i) := S.wf_nn _
  have hiu : u - i ≤ u := by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
  apply le_foldl_min
  · -- `z0`
    push_cast
    apply le_min
    · exact S.capP k _ (by omega) hk60 hiu hlegk
    · by_cases ht1 : 1 ≤ u - i
      · have := S.capD k _ hk3 hk60 hiu hlegk ht1
        have hd := (Cnn k).2.1
        have : (C.d k : ℝ) * (u - i - 1) ≤ (C.d k : ℝ) * ((x : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by exact_mod_cast hd)
        linarith
      · rw [(S.zero _ (by linarith)).1]
        exact mul_nonneg (by exact_mod_cast (Cnn k).2.1) (by linarith)
  · intro j hj
    simp only [List.mem_filter, List.mem_range', decide_eq_true_eq] at hj
    obtain ⟨⟨m, hm, hmj⟩, hj60⟩ := hj
    have hj3 : 3 ≤ j := by omega
    have hjq : (0 : ℚ) < j := by exact_mod_cast (show 0 < j by omega)
    set r : ℚ := min x (b / j) with hr
    have hrx : r ≤ x := min_le_left _ _
    have hrb : (j : ℚ) * r ≤ b := by
      have : r ≤ b / j := min_le_right _ _
      rw [le_div_iff₀ hjq] at this; linarith
    set e : ℚ := (x - r) * C.d k with he
    set sR : ℝ := u - i - ((x : ℝ) - (r : ℝ)) with hs
    have hsr : sR ≤ (r : ℝ) := by rw [hs]; linarith
    have hrx' : (r : ℝ) ≤ x := by exact_mod_cast hrx
    have hst : sR ≤ u - i := by rw [hs]; linarith
    have hlegj : j ≤ ⌊H⌋₊ ∨ (j : ℝ) * sR ≤ h * u + 1 := by
      rcases legal_transfer S hUu j (j * (i + ((x : ℝ) - (r : ℝ)))) (by
        have : ((j : ℚ) : ℝ) * (r : ℝ) ≤ (b : ℝ) := by exact_mod_cast hrb
        simp only [b] at this; push_cast at this; rw [hHq] at this
        have hx' : (x : ℝ) = uu - i := by simp only [x]; push_cast; ring
        rw [hx']; nlinarith) with h1 | h1
      · exact Or.inl h1
      · right; rw [hs]; linarith
    have hsl := S.slope k sR (u - i) hk3 hk60 hiu hlegk hst
    have hdk : (0 : ℝ) ≤ C.d k := by exact_mod_cast (Cnn k).2.1
    have hediff : (C.d k : ℝ) * (u - i - sR) = (e : ℝ) := by
      rw [he, hs]; push_cast; ring
    have hper := S.period j sR (by omega) hj60 (by linarith) hlegj
    have hper' : wf sR ≤ ((max (1 / (j : ℚ)) (min (C.p j) (C.d (j + 2) * max 0 (r - 1))) : ℚ) : ℝ) := by
      refine le_trans hper ?_
      push_cast
      apply max_le_max le_rfl
      apply min_le_min le_rfl
      apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast (Cnn (j + 2)).2.1)
      apply max_le_max le_rfl; linarith
    have hwt : wf (u - i) ≤ wf sR + e := by rw [← hediff]; linarith [hsl.1]
    show wf (u - i) ≤ (((if rank M r (yq - e) > C.p j then
        min (max (1 / (j : ℚ)) (min (C.p j) (C.d (j + 2) * max 0 (r - 1)))) (C.f j)
        else max (1 / (j : ℚ)) (min (C.p j) (C.d (j + 2) * max 0 (r - 1)))) + e : ℚ) : ℝ)
    split_ifs with hrk
    · have hyF : ((yq - e : ℚ) : ℝ) ≤ Fs sR := by
        push_cast; linarith [hsl.2, hediff]
      have hrk' : (C.p j : ℝ) < rankR M sR ((yq - e : ℚ) : ℝ) := by
        have h1 : ((C.p j : ℚ) : ℝ) < ((rank M r (yq - e) : ℚ) : ℝ) := by exact_mod_cast hrk
        rw [rank_cast] at h1
        exact lt_of_lt_of_le h1 (rank_le_true S hsr hyF)
      have hF := S.rank_P0 j sR _ (by omega) hj60 (by linarith) hlegj hyF hrk'
      push_cast
      have : wf sR ≤ min ((max (1 / (j : ℚ)) (min (C.p j) (C.d (j + 2) * max 0 (r - 1))) : ℚ) : ℝ)
          (C.f j : ℝ) := le_min hper' hF
      push_cast at this
      linarith
    · push_cast at hper' ⊢
      linarith

/-- `window_bound` in terms of `stepZ1` -/
theorem window_bound' (S : Sys C M L H B u h U wf Fs) {uu : ℚ} (hUu : U ≤ uu) (hH3 : 3 ≤ H)
    (Hq : ℚ) (hHq : (Hq : ℝ) = H)
    (Cnn : ∀ k, 0 ≤ C.p k ∧ 0 ≤ C.d k ∧ 0 ≤ C.f k)
    (i : ℕ) (hi1 : (i : ℝ) + 1 ≤ uu) (yq : ℚ) (hy : (yq : ℝ) ≤ Fs (u - i)) :
    wf (u - i) ≤ (stepZ1 C M (Hq * uu + 1) (uu - i) yq : ℝ) :=
  window_bound S hUu hH3 Hq hHq Cnn i hi1 yq hy

end Node

end Shortcut.W8LOW.P8
