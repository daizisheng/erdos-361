import Erdos361.Paper.Window.Rows

/-!
# §5: the last three rows, two windows

Notation in the comments: `Y = D - a`, `s = L - 2D`, `x = W(D)`, `y = G(Y) = W(Y)`, `P = x + y`.
No use of (Z2) or of the low corners.
-/

set_option autoImplicit false
noncomputable section
namespace Erdos361.Paper.Window

variable {L a : ℝ} {G : ℝ → ℝ} {T : Set ℝ}

/-- (Z1) for three windows of a clock `s`, below the threshold. -/
private theorem three_s (h : Win L a G T) {s : ℝ} (hs : s ∈ T) (h0 : 0 < s) (h2 : s ≤ L / 2)
    {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hsum : u + v + w ≤ L + s) :
    (G u - G (u - s)) + (G v - G (v - s)) + (G w - G (w - s)) ≤ s := by
  have := h.Z1s hs h0 h2 [u, v, w] (by simp [hu, hv, hw])
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  rw [max_eq_left (by linarith)] at this
  linarith

private theorem three (h : Win L a G T) {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hsum : u + v + w ≤ L + a) :
    (G u - G (u - a)) + (G v - G (v - a)) + (G w - G (w - a)) ≤ a :=
  three_s h h.time_a h.a_pos h.a_half hu hv hw hsum

private theorem four (h : Win L a G T) {u v w z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hz : 0 ≤ z) (hsum : u + v + w + z ≤ L + a) :
    (G u - G (u - a)) + (G v - G (v - a)) + (G w - G (w - a)) + (G z - G (z - a)) ≤ a := by
  have := h.Z1 [u, v, w, z] (by simp [hu, hv, hw, hz])
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  rw [max_eq_left (by linarith)] at this
  linarith

/-- (Z4) with `(k, j) = (2, 0)`. -/
private theorem four_two_zero (h : Win L a G T) {D e : ℝ} (he : e ≤ D) (hlt : G e < G D)
    (haD : a ≤ D) (hk : 2 * a ≤ L - D) :
    2 * G D + (G D - G (D - a)) ≤ D - a + max 0 (3 * a - (L - D)) + max 0 (L - D - e - a) := by
  have := h.Z4 he hlt haD 0 1 (by push_cast; linarith)
  norm_num at this
  linarith

/-- Fourth row, two windows. -/
theorem back_two_4 : Row 60 23 20 5 2 := by
  intro a G T h _ he h1 h2
  push_cast at h1 h2
  by_contra hP
  rw [not_le] at hP
  have ha := h.a_pos
  have hlt : G 20 < G 23 := by linarith
  have y0 : G (23 - a - a) = 0 := h.low (by linarith)
  have a0 : G a = 0 := h.low le_rfl
  have h21 := three h (u := 23) (v := 23) (w := 23 - a) (by norm_num) (by norm_num)
    (by linarith) (by linarith)
  rcases le_total a 8 with c1 | c1
  · have := four h (u := 23 - a) (v := 23 - a) (w := 23 - a) (z := 23 - a) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  rcases le_total a (25 / 3) with c2 | c2
  · have := four h (u := 23) (v := 23 - a) (w := 23 - a) (z := 23 - a) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  rcases le_total a (75 / 8) with c3 | c3
  · have z := h.Z4 (by norm_num) hlt (by linarith) 1 1 (by push_cast; linarith)
    norm_num at z
    rcases max_cases 0 (4 * a - 37) with ⟨m, _⟩ | ⟨m, _⟩ <;>
      rcases max_cases 0 (17 - 2 * a) with ⟨m', _⟩ | ⟨m', _⟩ <;> rw [m, m'] at z <;> linarith
  -- `a ≥ 75/8`
  have h30 := three h (u := 23) (v := 23) (w := 23) (by norm_num) (by norm_num) (by norm_num)
    (by linarith)
  have hy : 5 - a / 3 < G (23 - a) := by linarith
  have l1 := h.lip (by linarith : a ≤ 23 - a)
  have ha' : a < 54 / 5 := by linarith
  -- no time in `[12, 15]`
  have e1 : G 15 ≤ G 12 := by
    by_contra hc
    obtain ⟨t, ht, t1, t2⟩ := h.time_ex (by norm_num) (not_le.mp hc)
    have w := three_s h ht (by linarith) (by linarith) (u := 23) (v := 23) (w := 23)
      (by norm_num) (by norm_num) (by norm_num) (by linarith)
    have hb : a ≤ 23 - t := by
      by_contra hb
      rw [h.low (not_le.mp hb).le] at w
      linarith
    have l2 := h.lip hb
    have c := h.center (c := 10) (n := 6) h.time_zero (by norm_num) (by norm_num) hb
    rcases max_cases (10 - a) (23 - t - 10) with ⟨m, _⟩ | ⟨m, _⟩ <;> rw [m] at c <;> linarith
  have e2 := h.center (c := 10) (n := 6) h.time_zero (by norm_num) (by norm_num)
    (by linarith : a ≤ 12)
  rw [max_eq_right (by linarith)] at e2
  have y1 := h.mono (by linarith : 23 - a ≤ 15)
  -- no time in `[15, 17]`
  have e3 : G 17 ≤ G 15 := by
    by_contra hc
    obtain ⟨t, ht, t1, t2⟩ := h.time_ex (by norm_num) (not_le.mp hc)
    have c := h.center (c := (60 - t) / 4) (n := 4) ht (by norm_num) (by push_cast; ring)
      (by linarith : a ≤ 12)
    rcases max_cases ((60 - t) / 4 - a) (12 - (60 - t) / 4) with ⟨m, _⟩ | ⟨m, _⟩ <;>
      rw [m] at c <;> linarith
  have e4 := h.center (c := 20) (n := 3) h.time_zero (by norm_num) (by norm_num)
    (by norm_num : (17 : ℝ) ≤ 23)
  norm_num at e4
  linarith

/-- Fifth row, two windows (paper §B.4, Row 5: the certificates of `pw-r5-n2`, `lp-r5-n2-2` and
`two-r5-mid-eq`).  A row (Z4) of a certificate is `Win.Z4` with `(k, j) = (2, 0)`. -/
theorem back_two_5 : Row 140 59 56 14 2 := by
  intro a G T h _ he h1 h2
  push_cast at h1 h2
  by_contra hP
  rw [not_le] at hP
  have ha := h.a_pos
  have hlt : G 56 < G 59 := by linarith
  -- `F(t) = 0` for `t ≤ a`
  have y0 : G (59 - a - a) = 0 := h.low (by linarith)
  have a0 : G a = 0 := h.low le_rfl
  rcases le_total a 22 with c1 | c1
  · -- `lp-r5-n2-1`, `[59/3, 22]`: `4[21] + [04]`
    have h21 := three h (u := 59) (v := 59) (w := 59 - a) (by norm_num) (by norm_num)
      (by linarith) (by linarith)
    have h04 := four h (u := 59 - a) (v := 59 - a) (w := 59 - a) (z := 59 - a) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith only [hP, h21, h04, y0, c1]
  rcases le_total a 24 with c2 | c2
  · -- `22 ≤ a ≤ 24`, `c = (h + a)/3 = (81 + a)/3`, `g = F(c)`:
    -- (Z1) for `(D, c, c, c)`, `P - y + 3g ≤ a`
    have hc := four h (u := 59) (v := (81 + a) / 3) (w := (81 + a) / 3) (z := (81 + a) / 3)
      (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith)
    rw [h.low (by linarith : (81 + a) / 3 - a ≤ a)] at hc
    rcases le_or_gt (G (59 - a)) (G ((81 + a) / 3)) with c4 | c4
    · -- `two-r5-mid-eq`, the case `y ≤ g`: (Z1) for `(D, c, c, c)`, the case inequality,
      -- `[21]`, and (Z4) with `(k, j) = (2, 0)`, `3P - y ≤ 84 - 2a`
      have h21 := three h (u := 59) (v := 59) (w := 59 - a) (by norm_num) (by norm_num)
        (by linarith) (by linarith)
      have z := four_two_zero h (by norm_num) hlt (by linarith) (by linarith)
      rw [max_eq_left (by linarith), max_eq_right (by linarith)] at z
      linarith only [hP, hc, c4, h21, z, y0]
    · -- `lp-r5-n2-2`, the case `y > g`
      -- row (1): (Z1) for `(D, Y, s + 2a)`, `s = 22`
      have r1 := three h (u := 59) (v := 59 - a) (w := 22 + a + a) (by norm_num) (by linarith)
        (by linarith) (by linarith)
      rw [add_sub_cancel_right] at r1
      -- row (2): reflection at `2Y = 118 - 2a`
      have r2 := h.refl (22 + a + a)
      rw [show 140 - (22 + a + a) = 2 * (59 - a) by ring] at r2
      -- row (4): (Z3) with `(u, v, ζ) = (c, Y, Y)`
      have r4 := h.Z3 (by linarith : (81 + a) / 3 ≤ 59 - a) c4 (by linarith : a ≤ 59 - a)
      rw [← two_mul] at r4
      -- row (5): (Z1) for `(D, D, s + a)`
      have r5 := three h (u := 59) (v := 59) (w := 22 + a) (by norm_num) (by norm_num)
        (by linarith) (by linarith)
      rw [add_sub_cancel_right, h.low (by linarith : (22 : ℝ) ≤ a)] at r5
      -- rows (6), (7): Lipschitz on `[c + a, D]` and on `[c, Y]`
      have r6 := h.lip (by linarith : (81 + a) / 3 + a ≤ 59)
      have r7 := h.lip (by linarith : (81 + a) / 3 ≤ 59 - a)
      linarith only [hP, r1, r2, hc, r4, r5, r6, r7, y0, c1]
  -- `a ≥ 24`: (Z4) with `(k, j) = (2, 0)`
  have z := four_two_zero h (by norm_num) hlt (by linarith) (by linarith)
  rcases le_total a 25 with c3 | c3
  · -- `lp-r5-n2-3`, `[24, 25]`: `4 (Z4) + [04]`
    rw [max_eq_left (by linarith), max_eq_right (by linarith)] at z
    have h04 := four h (u := 59 - a) (v := 59 - a) (w := 59 - a) (z := 59 - a) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith only [hP, z, h04, y0, c2]
  rcases le_total a 27 with c4 | c4
  · -- `lp-r5-n2-4`, `[25, 27]`: `4 (Z4) + [04]`
    rw [max_eq_left (by linarith), max_eq_left (by linarith)] at z
    have h04 := four h (u := 59 - a) (v := 59 - a) (w := 59 - a) (z := 59 - a) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith only [hP, z, h04, y0, c3]
  -- `lp-r5-n2-5`, `[27, 59/2]`: (Z4) and Lipschitz on `[a, Y]`
  rw [max_eq_right (by linarith), max_eq_left (by linarith)] at z
  have l := h.lip (by linarith : a ≤ 59 - a)
  linarith only [hP, z, l, a0]

/-- Sixth row, two windows (paper §B.4, Row 6: the certificates `lp-r6-n2-1` and `pw-r6-n2`).
A row (Z4) of a certificate is `Win.Z4` with `(k, j) = (2, 0)`. -/
theorem back_two_6 : Row 84 37 36 9 2 := by
  intro a G T h _ he h1 h2
  push_cast at h1 h2
  by_contra hP
  rw [not_le] at hP
  have ha := h.a_pos
  have hlt : G 36 < G 37 := by linarith
  -- `F(t) = 0` for `t ≤ a`
  have y0 : G (37 - a - a) = 0 := h.low (by linarith)
  have a0 : G a = 0 := h.low le_rfl
  rcases le_total (27 / 2) a with c1 | c1
  · -- (Z4) with `(k, j) = (2, 0)`; `h - e = 11 < a`
    have z := four_two_zero h (by norm_num) hlt (by linarith) (by linarith)
    rw [max_eq_left (by linarith : 84 - 37 - 36 - a ≤ 0)] at z
    rcases le_total a (47 / 3) with c2 | c2
    · -- `lp-r6-n2-2`, `[27/2, 47/3]`: `4 (Z4) + [04]`
      rw [max_eq_left (by linarith)] at z
      have h04 := four h (u := 37 - a) (v := 37 - a) (w := 37 - a) (z := 37 - a) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      linarith only [hP, z, h04, y0, c1]
    · -- `lp-r6-n2-3`, `[47/3, 37/2]`: (Z4) and Lipschitz on `[a, Y]`
      rw [max_eq_right (by linarith)] at z
      have l := h.lip (by linarith : a ≤ 37 - a)
      linarith only [hP, z, l, a0]
  -- `lp-r6-n2-1`, `[37/3, 27/2]`, `s = 10`
  -- row (1): (Z1) for `(D, Y, s + 2a)`
  have r1 := three h (u := 37) (v := 37 - a) (w := 10 + a + a) (by norm_num) (by linarith)
    (by linarith) (by linarith)
  rw [add_sub_cancel_right] at r1
  -- row (2): (Z1) for `(D, D, s + a)`
  have r2 := three h (u := 37) (v := 37) (w := 10 + a) (by norm_num) (by norm_num)
    (by linarith) (by linarith)
  rw [add_sub_cancel_right, h.low (by linarith : (10 : ℝ) ≤ a)] at r2
  -- row (3): `[03]`
  have r3 := three h (u := 37 - a) (v := 37 - a) (w := 37 - a) (by linarith) (by linarith)
    (by linarith) (by linarith)
  -- row (4): Lipschitz on `[s + 2a, D]`
  have r4 := h.lip (by linarith : 10 + a + a ≤ 37)
  linarith only [hP, r1, r2, r3, r4, y0, c1]

end Erdos361.Paper.Window
end
