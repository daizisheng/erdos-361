import Erdos361.Layered.Low.P8.NodeOK

/-! # W8LOW: soundness of one parameter row of `p8final` on `first ≤ U ≤ K` (bisection part) -/

set_option autoImplicit false

namespace Shortcut.W8LOW.P8

open Finset

/-- computed nonnegativity of the coefficient tables -/
def coefNN (C : Coef) : Bool :=
  C.P.all (fun x => decide (0 ≤ x)) && C.D.all (fun x => decide (0 ≤ x)) && C.F.all (fun x => decide (0 ≤ x))

theorem getD_nn {l : List ℚ} (h : l.all (fun x => decide (0 ≤ x)) = true) (k : ℕ) : 0 ≤ l.getD k 0 := by
  rw [List.getD_eq_getElem?_getD]
  rcases hk : l[k]? with _ | x
  · simp
  · simp only [Option.getD_some]
    rw [List.all_eq_true] at h
    simpa using h x (List.mem_of_getElem? hk)

theorem coefNN_sound {C : Coef} (h : coefNN C = true) : ∀ k, 0 ≤ C.p k ∧ 0 ≤ C.d k ∧ 0 ≤ C.f k := by
  simp only [coefNN, Bool.and_eq_true] at h
  intro k
  exact ⟨getD_nn h.1.1 k, getD_nn h.1.2 k, getD_nn h.2 k⟩

/-- the row's range bound `K` -/
def rowK (H : ℚ) : ℕ := if 6 ≤ H then 128 else 50

section Go

variable {C : Coef} {M L : ℕ} {H B : ℝ} {u h U : ℝ} {wf Fs : ℝ → ℝ}

/-- **bisection part of a row**: an accepted row admits no window system with `first ≤ U ≤ K`, except possibly
the separately treated segment `U < 2` when `⌊H⌋ = 4` (and `first = 1`). -/
theorem go_mid_sound (Hq Bq : ℚ) (first deep : ℕ) (hgo : go M Hq Bq L first deep = true)
    (hC : mkCoef M L (floorN Hq) = some C) (hnn : coefNN C = true)
    (S : Sys C M L H B u h U wf Fs) (hHq : (Hq : ℝ) = H) (hBq : (Bq : ℝ) = B)
    (hH3 : 3 ≤ H) (hB : 0 ≤ B) (hfirst : (first : ℝ) ≤ U) (hK : U ≤ rowK Hq)
    (hfK : first < rowK Hq) (hend : ¬ (U < 2 ∧ floorN Hq = 4)) : False := by
  have Cnn := coefNN_sound hnn
  unfold go at hgo
  rw [hC] at hgo
  simp only [Bool.and_eq_true, List.all_eq_true] at hgo
  obtain ⟨-, hall⟩ := hgo
  have hU1 : 1 ≤ U := le_trans S.one_le_u S.u_le_U
  set K := rowK Hq with hKdef
  have hK1 : 1 ≤ K := by simp only [hKdef, rowK]; split_ifs <;> norm_num
  -- the segment `[n, n+1]` containing `U`
  set n := min ⌊U⌋₊ (K - 1) with hn
  have hnU : (n : ℝ) ≤ U := le_trans (by exact_mod_cast min_le_left _ _) (Nat.floor_le (by linarith))
  have hUn : U ≤ n + 1 := by
    rcases le_total ⌊U⌋₊ (K - 1) with h1 | h1
    · rw [hn, min_eq_left h1]; exact (Nat.lt_floor_add_one U).le
    · rw [hn, min_eq_right h1]
      have : ((K - 1 : ℕ) : ℝ) + 1 = K := by
        rw [Nat.cast_sub hK1]; push_cast; ring
      rw [this]; exact hK
  have hfn : first ≤ n := by
    have h1 : first ≤ ⌊U⌋₊ := Nat.le_floor hfirst
    omega
  have hnK : n < K := by omega
  have hmem : n ∈ List.range' first (K - first) := by
    rw [List.mem_range'_1]; omega
  have hv := hall n hmem
  rw [if_neg (by
    rintro ⟨h1, h2⟩
    apply hend
    refine ⟨?_, h2⟩
    have : ⌊U⌋₊ ≤ 1 ∨ K - 1 ≤ 1 := by omega
    rcases this with h3 | h3
    · have := Nat.lt_floor_add_one U
      have : (⌊U⌋₊ : ℝ) ≤ 1 := by exact_mod_cast h3
      linarith
    · have : K ≤ 2 := by omega
      simp only [hKdef, rowK] at this; split_ifs at this <;> omega)] at hv
  exact valid_sound S Hq Bq hHq hBq hH3 hB Cnn n deep (deep + 1) n (n + 1) 0
    (by exact_mod_cast hnU) (by exact_mod_cast hUn) le_rfl (by push_cast; exact le_rfl) hv

end Go

end Shortcut.W8LOW.P8
