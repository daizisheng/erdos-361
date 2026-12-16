import Erdos361.Layered.Low.P8.Go

/-! # W8LOW: the `n = 1`, `⌊H⌋ = 4` segment of Proposition 8.158 (`endpointOK`) -/

set_option autoImplicit false

namespace Shortcut.W8LOW.P8

open Finset

/-- an affine function nonpositive at both ends of an interval is nonpositive on it -/
theorem affine_interp {a c U α β : ℝ} (hU1 : a ≤ U) (hU2 : U ≤ c) (ha : α * a + β ≤ 0) (hc : α * c + β ≤ 0) :
    α * U + β ≤ 0 := by
  rcases eq_or_lt_of_le (hU1.trans hU2) with h | h
  · have : U = a := le_antisymm (h ▸ hU2) hU1
    rw [this]; exact ha
  · have e : (c - a) * (α * U + β) = (c - U) * (α * a + β) + (U - a) * (α * c + β) := by ring
    have h1 : (c - U) * (α * a + β) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) ha
    have h2 : (U - a) * (α * c + β) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
    by_contra hpos
    push Not at hpos
    have := mul_pos (sub_pos.2 h) hpos
    linarith

section Endpoint

variable {C : Coef} {M L : ℕ} {H B : ℝ} {u h U : ℝ} {wf Fs : ℝ → ℝ}

theorem endpoint_sound (S : Sys C M L H B u h U wf Fs) (Hq Bq : ℚ) (hHq : (Hq : ℝ) = H) (hBq : (Bq : ℝ) = B)
    (hB : 0 ≤ B) (hB2 : Bq < 1 / 2) (h4 : floorN Hq = 4) (hD4 : C.d 4 ≤ 1 / 2)
    (Cnn : ∀ k, 0 ≤ C.p k ∧ 0 ≤ C.d k ∧ 0 ≤ C.f k) (hU2 : U < 2)
    (hep : endpointOK C Hq Bq L = true) : False := by
  -- `4 ≤ H < 5`
  have hHq4 : (4 : ℚ) ≤ Hq ∧ Hq < 5 := by
    have h0 : (0 : ℚ) ≤ Hq := by
      by_contra hc; push Not at hc
      have : floorN Hq = 0 := Nat.floor_of_nonpos hc.le
      omega
    have := (Nat.floor_eq_iff h0).1 h4
    have h1 := this.1; have h2 := this.2
    push_cast at h1 h2
    exact ⟨h1, by linarith⟩
  have hH4 : (4 : ℝ) ≤ H := by rw [← hHq]; exact_mod_cast hHq4.1
  have hH5 : H < 5 := by rw [← hHq]; exact_mod_cast hHq4.2
  have hfl : ⌊H⌋₊ = 4 := (Nat.floor_eq_iff (by linarith)).2 ⟨by exact_mod_cast hH4, by norm_num; linarith⟩
  have hleg4 : 4 ≤ ⌊H⌋₊ := hfl.ge
  have hu1 := S.one_le_u
  have huU := S.u_le_U
  -- the mass: `B U < w(u)`
  have hfU : ⌊U⌋₊ = 1 := (Nat.floor_eq_iff (by linarith)).2 ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hm := S.mass
  rw [hfU] at hm
  simp only [range_one, sum_singleton, CharP.cast_eq_zero, sub_zero] at hm
  have hD4r : ((C.d 4 : ℚ) : ℝ) ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hD4; push_cast at this; exact this
  have hBr : B < 1 / 2 := by
    have := (Rat.cast_lt (K := ℝ)).2 hB2; push_cast at this; rw [← hBq]; exact this
  set Ua : ℝ := 1 / (1 - 2 * B) with hUa
  rcases le_total U Ua with hUa1 | hUa1
  · -- `w(u) ≤ F(u) ≤ D_4 (u-1) ≤ (U-1)/2 ≤ B U`
    have hc := S.capD 4 u (by norm_num) (by norm_num) le_rfl (Or.inl hleg4) hu1
    have hpos : 0 < 1 - 2 * B := by linarith
    have : U * (1 - 2 * B) ≤ 1 := by
      rw [hUa, le_div_iff₀ hpos] at hUa1; linarith
    have hd0 : 0 ≤ ((C.d 4 : ℚ) : ℝ) := by exact_mod_cast (Cnn 4).2.1
    nlinarith [mul_le_mul_of_nonneg_right hD4r (show 0 ≤ u - 1 by linarith)]
  · simp only [endpointOK, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hep
    obtain ⟨hea, heb⟩ := hep
    by_cases hL : L = 7
    · simp only [hL, ite_true, decide_eq_true_eq] at hea heb
      have ea : ((max (1 / 4) (C.d 6 * (1 / (1 - 2 * Bq) - 1)) : ℚ) : ℝ) ≤ ((Bq * (1 / (1 - 2 * Bq)) : ℚ) : ℝ) := by
        exact_mod_cast hea
      have eb : ((max (1 / 4) (C.d 6 * (2 - 1)) : ℚ) : ℝ) ≤ ((Bq * 2 : ℚ) : ℝ) := by exact_mod_cast heb
      push_cast at ea eb
      rw [hBq, ← hUa] at ea; rw [hBq] at eb
      set D6 : ℝ := ((C.d 6 : ℚ) : ℝ)
      have hD6 : 0 ≤ D6 := Rat.cast_nonneg.2 (Cnn 6).2.1
      have hp := S.period 4 u (by norm_num) (by norm_num) le_rfl (Or.inl hleg4)
      have i1 : (1 / 4 : ℝ) ≤ B * U := by
        have := affine_interp (α := -B) (β := 1 / 4) hUa1 hU2.le
          (by linarith [le_max_left (1 / 4 : ℝ) (D6 * (Ua - 1))]) (by linarith [le_max_left (1 / 4 : ℝ) (D6 * (2 - 1))])
        linarith
      have i2 : D6 * (U - 1) ≤ B * U := by
        have := affine_interp (α := D6 - B) (β := -D6) hUa1 hU2.le
          (by linarith [le_max_right (1 / 4 : ℝ) (D6 * (Ua - 1))]) (by linarith [le_max_right (1 / 4 : ℝ) (D6 * (2 - 1))])
        linarith
      have : wf u ≤ B * U := by
        refine le_trans hp (max_le (by linarith) ?_)
        refine le_trans (min_le_right _ _) ?_
        rw [max_eq_right (by linarith : (0 : ℝ) ≤ u - 1)]
        nlinarith
      linarith
    · simp only [hL, ite_false, decide_eq_true_eq] at hea heb
      obtain ⟨ha1, ha2⟩ := hea
      obtain ⟨hb1, hb2⟩ := heb
      have ea1 := (Rat.cast_le (K := ℝ)).2 ha1
      have ea2 := (Rat.cast_le (K := ℝ)).2 ha2
      have eb1 := (Rat.cast_le (K := ℝ)).2 hb1
      have eb2 := (Rat.cast_le (K := ℝ)).2 hb2
      push_cast at ea1 ea2 eb1 eb2
      rw [hHq, hBq, ← hUa] at ea1 ea2
      rw [hHq] at eb1; rw [hHq, hBq] at eb2
      set D7 : ℝ := ((C.d 7 : ℚ) : ℝ)
      have hD7 : 0 ≤ D7 := Rat.cast_nonneg.2 (Cnn 7).2.1
      set r : ℝ := (H * U + 1) / 5 with hr
      have i0 : r ≤ U := by
        have := affine_interp (α := H / 5 - 1) (β := 1 / 5) hUa1 hU2.le (by linarith) (by linarith)
        rw [hr]; linarith
      have i1 : 1 / 5 + (U - r) / 2 ≤ B * U := by
        have := affine_interp (α := 1 / 2 - H / 10 - B) (β := 1 / 5 - 1 / 10) hUa1 hU2.le
          (by linarith [le_max_left (1 / 5 : ℝ) (D7 * ((H * Ua + 1) / 5 - 1))])
          (by linarith [le_max_left (1 / 5 : ℝ) (D7 * ((H * 2 + 1) / 5 - 1))])
        rw [hr]; linarith
      have i2 : D7 * (r - 1) + (U - r) / 2 ≤ B * U := by
        have := affine_interp (α := D7 * H / 5 + 1 / 2 - H / 10 - B) (β := D7 * (1 / 5 - 1) - 1 / 10) hUa1 hU2.le
          (by linarith [le_max_right (1 / 5 : ℝ) (D7 * ((H * Ua + 1) / 5 - 1))])
          (by linarith [le_max_right (1 / 5 : ℝ) (D7 * ((H * 2 + 1) / 5 - 1))])
        rw [hr]; linarith
      -- the shortened time `s' = u - (U - r)` carries five legal copies
      set s' : ℝ := u - (U - r) with hs'
      have hrel := S.relax 5 (by omega)
      have hleg5 : ((5 : ℕ) : ℝ) * s' ≤ h * u + 1 := by
        push_cast at hrel ⊢; rw [hs', hr]; linarith
      have hp := S.period 5 s' (by norm_num) (by norm_num) (by linarith) (Or.inr hleg5)
      have hsl := (S.slope 4 s' u (by norm_num) (by norm_num) le_rfl (Or.inl hleg4) (by linarith)).1
      have hper : wf s' ≤ max (1 / 5) (D7 * (r - 1)) := by
        refine le_trans hp (max_le (le_max_left _ _) ?_)
        refine le_trans (min_le_right _ _) ?_
        rcases le_total r 1 with hr1 | hr1
        · rw [max_eq_left (by linarith : s' - 1 ≤ 0), mul_zero]
          exact le_trans (by norm_num) (le_max_left (1 / 5 : ℝ) _)
        · refine le_trans ?_ (le_max_right _ _)
          apply mul_le_mul_of_nonneg_left _ hD7
          exact max_le (by linarith) (by linarith)
      have hD4n : ((C.d 4 : ℚ) : ℝ) * (u - s') ≤ (U - r) / 2 := by
        have : u - s' = U - r := by rw [hs']; ring
        rw [this]; nlinarith [mul_le_mul_of_nonneg_right hD4r (show 0 ≤ U - r by linarith)]
      have : wf u ≤ B * U := by
        have hmx : max (1 / 5) (D7 * (r - 1)) + (U - r) / 2 ≤ B * U := by
          rcases le_total (1 / 5 : ℝ) (D7 * (r - 1)) with hh | hh
          · rw [max_eq_right hh]; exact i2
          · rw [max_eq_left hh]; exact i1
        linarith
      linarith

end Endpoint

end Shortcut.W8LOW.P8
