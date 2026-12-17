import Erdos361.Paper.Window.Rows

/-!
# §5, the first three rows, two windows

Notation in comments: `P = G D`, `y = G (D-a)`, `x = P - y`, `G_j = G (j a)`, `H_j = G (D + j a)`,
`P_j = G (2 D - j a)`.  Since `2 a ≤ D ≤ 3 a`, the two windows of `D` are `x` and `y`.
No use is made of (Z2).
-/

set_option autoImplicit false
noncomputable section
namespace Erdos361.Paper.Window

section Tools
variable {L a : ℝ} {G : ℝ → ℝ} {T : Set ℝ}

/-- Superadditivity of `W`, with free names for the six arguments. -/
private theorem ws (h : Win L a G T) {x y z x' y' z' : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : z = x + y) (hx' : x' = x - a) (hy' : y' = y - a) (hz' : z' = z - a) (hle : z ≤ L + a) :
    (G x - G x') + (G y - G y') ≤ G z - G z' := by
  subst hz hx' hy' hz'
  exact h.win_a hx hy hle

/-- Slices `[u,v] + [k a, w]`. -/
private theorem sl (h : Win L a G T) {u v w p q r : ℝ} (hlt : G u < G v) (k : ℕ) (hr : r = k * a)
    (hw : r ≤ w) (hp : p = v + w) (hq : q = u + r) : G v - G u + (G w - G r) ≤ G p - G q := by
  subst hr hp hq
  exact h.Z3k (le_of_not_ge fun hh => absurd (h.mono hh) (not_le.mpr hlt)) hlt k hw

/-- Slices `[r a, u] + [s a, v]`. -/
private theorem an (h : Win L a G T) (r s : ℕ) {u v p q r' s' : ℝ} (hr : r' = r * a)
    (hs : s' = s * a) (hu : r' ≤ u) (hv : s' ≤ v) (hp : p = u + v) (hq : q = r' + s') :
    G u - G r' + (G v - G s') ≤ G p - G q := by
  subst hr hs hp hq
  exact h.slice ⟨_, h.time_mul r, le_rfl, hu⟩ ⟨_, h.time_mul s, le_rfl, hv⟩

/-- Reflection, with a free name for the reflected argument. -/
private theorem rf (h : Win L a G T) {s t : ℝ} (hst : s + t = L) : G s = G t + L / 2 - t := by
  have := h.refl t
  rw [show L - t = s by linarith] at this
  linarith

/-- The bracket `[n m]` of (Z1). -/
private theorem br (h : Win L a G T) {D Y M : ℝ} (n m : ℕ) (hY : Y = D - a) (h2 : 2 * a ≤ D)
    (h3 : D ≤ 3 * a) (hM : a ≤ M) (hs : n * D + m * Y - L ≤ M) :
    n * (G D - G Y) + m * G Y ≤ M := by
  subst hY
  have ha := h.a_pos
  have := h.Z1 (List.replicate n D ++ List.replicate m (D - a)) (by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht <;> rw [List.eq_of_mem_replicate ht] <;> linarith)
  simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
    nsmul_eq_mul] at this
  rw [h.low (by linarith : D - a - a ≤ a), sub_zero] at this
  exact this.trans (max_le hM hs)

/-- The common beginning: the table for `N = 2`. -/
private theorem begin2 (h : Win L a G T) {D B : ℝ} (h2 : 2 * a ≤ D) (h3 : D ≤ 3 * a)
    (c0 : 3 * D ≤ L) (c1 : 4 * D - L ≤ 4 * B) (c3 : 5 * (6 * D - L) ≤ 77 * B)
    (ha : a ≤ 9 * B / 4) : G D ≤ B := by
  rcases le_total a (2 * B) with q | q
  · have := br h (D := D) 2 2 rfl h2 h3 le_rfl (by push_cast; linarith)
    push_cast at this; linarith
  have i1 := br h (D := D) 3 1 rfl h2 h3 le_rfl (by push_cast; linarith)
  push_cast at i1
  rcases le_total a (11 * B / 5) with q' | q'
  · have := br h (D := D) 1 4 rfl h2 h3 le_rfl (by push_cast; linarith)
    push_cast at this; linarith
  · have := br h (D := D) 0 6 rfl h2 h3 le_rfl (by push_cast; linarith)
    push_cast at this; linarith

/-- (Z5) in column 1 for `j = 1, …, 5`: `P + 6 y ≤ D - a`. -/
private theorem col (h : Win L a G T) {D Y : ℝ} (hY : Y = D - a) (h2 : 2 * a ≤ D)
    (h3 : D ≤ 3 * a) (h5 : 5 * a ≤ L - D) (h6 : L - D ≤ 6 * a) : G D + 6 * G Y ≤ D - a := by
  have ha := h.a_pos
  have z : G (D - 2 * a) = 0 := h.low (by linarith)
  have z1 : G a = 0 := h.low le_rfl
  have E1 := ws h (x := Y) (y := 2 * a) (z := D + a) (x' := D - 2 * a) (y' := a) (z' := D)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have E2 := ws h (x := Y) (y := 3 * a) (z := D + 2 * a) (x' := D - 2 * a) (y' := 2 * a)
    (z' := D + a) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have E3 := ws h (x := Y) (y := 4 * a) (z := D + 3 * a) (x' := D - 2 * a) (y' := 3 * a)
    (z' := D + 2 * a) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have E4 := ws h (x := Y) (y := 5 * a) (z := D + 4 * a) (x' := D - 2 * a) (y' := 4 * a)
    (z' := D + 3 * a) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have E5 := ws h (x := Y) (y := 6 * a) (z := D + 5 * a) (x' := D - 2 * a) (y' := 5 * a)
    (z' := D + 4 * a) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have r1 := rf h (s := L - (D + 5 * a)) (t := D + 5 * a) (by ring)
  rw [h.low (by linarith : L - (D + 5 * a) ≤ a)] at r1
  have r2 := rf h (s := L - 6 * a) (t := 6 * a) (by ring)
  have m := h.mono (by linarith : Y ≤ L - 6 * a)
  linarith

/-- (Z6): `P₂ ≥ 2 y + A` ((win-scale) on `[a, Y]`), `P₁ - P₂ ≥ P` (the merge `(D, Y)`),
`P₀ - P₁ ≥ 2 x` (the merge `(D, D)`), for `P₀ = G (2 D)`, `P₁ = G (D + Y)`, `P₂ = G (2 Y)`. -/
private theorem Z6 (h : Win L a G T) {D Y : ℝ} (hY : Y = D - a) (h2 : 2 * a ≤ D)
    (h3 : D ≤ 3 * a) (hL : 2 * D ≤ L + a) :
    2 * G Y + G (2 * a) ≤ G (2 * Y) ∧ G D ≤ G (D + Y) - G (2 * Y) ∧
      2 * (G D - G Y) ≤ G (2 * D) - G (D + Y) := by
  have ha := h.a_pos
  have z : G (D - 2 * a) = 0 := h.low (by linarith)
  have z1 : G a = 0 := h.low le_rfl
  refine ⟨?_, ?_, ?_⟩
  · have := h.dilate (by linarith : a ≤ Y) 2 0
    rw [show ((2 : ℕ) : ℝ) * Y + ((0 : ℕ) : ℝ) * a = 2 * Y by push_cast; ring,
      show ((2 : ℕ) : ℝ) * a + ((0 : ℕ) : ℝ) * a = 2 * a by push_cast; ring] at this
    push_cast at this
    linarith
  · have := ws h (x := D) (y := Y) (z := D + Y) (x' := Y) (y' := D - 2 * a) (z' := 2 * Y)
      (by linarith) (by linarith) rfl hY (by linarith) (by linarith) (by linarith)
    linarith
  · have := ws h (x := D) (y := D) (z := 2 * D) (x' := Y) (y' := Y) (z' := D + Y)
      (by linarith) (by linarith) (by ring) hY hY (by linarith) hL
    linarith

/-- If `3 a ≥ L - 2 D` (and `2 D - 4 a ≤ a`), then `2 P ≤ 2 D - L / 2`.  The rows of the
certificates `lp-r2-n2-5` and `r123-r3-n2-top`: the merges `(D, D)` and `(3a, 2D - 4a)`,
(win-scale) on `[a, D - a]`, reflection at `2 D`, monotonicity on `[L - 2 D, 3 a]`. -/
private theorem far (h : Win L a G T) {D : ℝ} (h2 : 2 * a ≤ D) (h5 : 2 * D ≤ 5 * a)
    (hL : 2 * D ≤ L + a) (hh : L - 2 * D ≤ 3 * a) :
    2 * G D ≤ 2 * D - L / 2 := by
  have ha := h.a_pos
  -- `F(t) = 0` for `t ≤ a`
  have z1 : G (2 * D - 4 * a) = 0 := h.low (by linarith)
  have z2 : G (2 * D - 5 * a) = 0 := h.low (by linarith)
  have z3 : G a = 0 := h.low le_rfl
  -- (1) the merge `(D, D)`
  have r1 := ws h (x := D) (y := D) (z := 2 * D) (x' := D - a) (y' := D - a) (z' := 2 * D - a)
    (by linarith) (by linarith) (by ring) rfl rfl (by ring) hL
  -- (2) the merge `(3a, 2D - 4a)`
  have r2 := ws h (x := 3 * a) (y := 2 * D - 4 * a) (z := 2 * D - a) (x' := 2 * a)
    (y' := 2 * D - 5 * a) (z' := 2 * D - 2 * a) (by linarith) (by linarith) (by ring) (by ring)
    (by ring) (by ring) (by linarith)
  -- (3) (win-scale) with `n = 2`, `m = 0` on `[a, D - a]`
  have r3 := h.dilate (by linarith : a ≤ D - a) 2 0
  rw [show ((2 : ℕ) : ℝ) * (D - a) + ((0 : ℕ) : ℝ) * a = 2 * D - 2 * a by push_cast; ring,
    show ((2 : ℕ) : ℝ) * a + ((0 : ℕ) : ℝ) * a = 2 * a by push_cast; ring] at r3
  push_cast at r3
  -- (4) reflection at `2 D`
  have r4 := rf h (s := L - 2 * D) (t := 2 * D) (by ring)
  -- (5) monotonicity on `[L - 2 D, 3 a]`
  have r5 := h.mono hh
  linarith only [r1, r2, r3, r4, r5, z1, z2, z3]

/-- The slice `[s,Y] + [2a,D]`, `s = L - 2 D - 2 a`: `3 P - y - A - b ≤ 2 D - L / 2`. -/
private theorem mid (h : Win L a G T) {D Y s : ℝ} (hY : Y = D - a) (hs : s = L - 2 * D - 2 * a)
    (h2 : 2 * a ≤ D) (h3 : D ≤ 3 * a) (hL : 2 * D ≤ L + a) (hlt : G s < G Y) :
    3 * G D - G Y - G (2 * a) - G s ≤ 2 * D - L / 2 := by
  obtain ⟨-, -, i4⟩ := Z6 h hY h2 h3 hL
  have i := sl h hlt 2 (w := D) (r := 2 * a) (p := D + Y) (q := L - 2 * D) (by norm_num) h2
    (by ring) (by rw [hs]; ring)
  have r := rf h (s := L - 2 * D) (t := 2 * D) (by ring)
  linarith

end Tools

/-- First row, two windows (paper §B.3, Row 1: the certificates of `pw-r1-n2` and
`lp-r1-n2-3`, `lp-r1-n2-4`, `lp-r1-n2-5`). -/
theorem front_two_1 : Row 280 79 70 14 2 := by
  intro a G T h _ _ h2 h3
  push_cast at h2 h3
  replace h3 : 79 ≤ 3 * a := by linarith
  -- initial range, `a ≤ 2B = 28`: `[22]` gives `2P ≤ a`
  rcases le_total a 28 with q0 | q0
  · have i1 := br h (D := 79) 2 2 rfl h2 h3 le_rfl (by push_cast; linarith)
    push_cast at i1
    linarith only [i1, q0]
  -- `lp-r1-n2-1`, `[28, 154/5]`: `3[31] + [06]`
  rcases le_total a (154 / 5) with q1 | q1
  · have i1 := br h (D := 79) 3 1 rfl h2 h3 le_rfl (by push_cast; linarith)
    have i2 := br h (D := 79) 0 6 rfl h2 h3 le_rfl (by push_cast; linarith)
    push_cast at i1 i2
    linarith only [i1, i2, q1]
  -- `lp-r1-n2-2`, `[154/5, 98/3]`: `4[23] + [40]`, `[40]` with `max(a, 36) = 36`
  rcases le_total a (98 / 3) with q2 | q2
  · have i1 := br h (D := 79) 2 3 rfl h2 h3 le_rfl (by push_cast; linarith)
    have i2 := br h (D := 79) (M := 36) 4 0 rfl h2 h3 (by linarith) (by push_cast; linarith)
    push_cast at i1 i2
    linarith only [i1, i2, q2]
  -- `lp-r1-n2-3`, `[98/3, 273/8]`: `35[40] + 28[15] + 4[07]`, `[07]` with `max = 273 - 7a`
  rcases le_total a (273 / 8) with q3 | q3
  · have i1 := br h (D := 79) (M := 36) 4 0 rfl h2 h3 (by linarith) (by push_cast; linarith)
    have i2 := br h (D := 79) 1 5 rfl h2 h3 le_rfl (by push_cast; linarith)
    have i3 := br h (D := 79) (M := 273 - 7 * a) 0 7 rfl h2 h3 (by linarith)
      (by push_cast; linarith)
    push_cast at i1 i2 i3
    linarith only [i1, i2, i3]
  -- `lp-r1-n2-4`, `[273/8, 36]`: `13[40] + 4[07] + 4 (win-five)`
  rcases le_total a 36 with q4 | q4
  · have i1 := br h (D := 79) (M := 36) 4 0 rfl h2 h3 q4 (by push_cast; linarith)
    have i2 := br h (D := 79) 0 7 rfl h2 h3 le_rfl (by push_cast; linarith)
    have i3 := col h (D := 79) rfl h2 h3 (by linarith) (by linarith)
    push_cast at i1 i2
    linarith only [i1, i2, i3]
  -- `lp-r1-n2-5`, `[36, 79/2]`: `8[40] + 5 (win-five) + 2 Lipschitz on [a, 79 - a]`
  have i1 := br h (D := 79) 4 0 rfl h2 h3 le_rfl (by push_cast; linarith)
  have i2 := col h (D := 79) rfl h2 h3 (by linarith) (by linarith)
  have i3 := h.lip (by linarith : a ≤ 79 - a)
  rw [h.low le_rfl] at i3
  push_cast at i1
  linarith only [i1, i2, i3, q4]

/-- Second row, two windows (paper §B.3, Row 2: the certificates of `pw-r2-n2` and
`lp-r2-n2-3`, `lp-r2-n2-4`, `lp-r2-n2-5`). -/
theorem front_two_2 : Row 3080 921 880 165 2 := by
  intro a G T h hl _ h2 h3
  push_cast at h2 h3
  replace h3 : 921 ≤ 3 * a := by linarith
  -- initial ranges: `[22]` up to `2B`, then `lp-r2-n2-1` (`3[31] + 2[14]`) on `[2B, 11B/5]`
  -- and `lp-r2-n2-2` (`3[31] + [06]`) on `[11B/5, 9B/4]`
  rcases le_total a (1485 / 4) with q | q
  · exact begin2 h h2 h3 (by norm_num) (by norm_num) (by norm_num)
      (by linarith)
  -- `lp-r2-n2-5`, `[(L - 2D)/3, D/2] = [1238/3, 921/2]`: (Z6), `2P ≤ 302`
  rcases le_total (1238 / 3) a with qf | qf
  · have := far h (D := 921) h2 (by linarith) (by linarith) (by linarith)
    linarith only [this]
  by_contra hB
  push Not at hB
  have z1 : G a = 0 := h.low le_rfl
  have z : G (921 - 2 * a) = 0 := h.low (by linarith)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 921 - a := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 1238 - 2 * a := ⟨_, rfl⟩
  -- the text: `2b ≤ 3B - a` for `b = F(s)`, and `[31]`, so `b < y`
  have b1 : G s ≤ 440 - a := by
    have := h.center (n := 7) (c := 440) h.time_zero (by norm_num) (by norm_num)
      (by linarith : a ≤ s)
    rw [z1, max_eq_left (by linarith)] at this
    linarith
  have b2 : G s ≤ 1238 - 3 * a := by
    have := h.lip (by linarith : a ≤ s)
    linarith
  have b3 : 2 * G s ≤ 495 - a := by
    have c := hl 9 (by norm_num)
    norm_num at c
    rcases le_total s 495 with q | q
    · have := h.mono q
      rcases le_total a 385 with q' | q' <;> linarith
    · have := h.lip q
      linarith
  have i31 := br h (D := 921) 3 1 hY h2 h3 le_rfl (by push_cast; linarith)
  push_cast at i31
  have hsY : G s < G Y := by linarith only [hB, i31, b3]
  -- rows (1)–(5): the merges `(921, 921)`, `(1842, 921)`, `(1842, 921 - a)`, reflections at
  -- `2763` (with `F(317) = 0`) and `2763 - 2a`
  obtain ⟨-, -, w0⟩ := Z6 h (D := 921) hY h2 h3 (by linarith)
  have v0 := ws h (x := 2 * 921) (y := 921) (z := 2763) (x' := 921 + Y) (y' := Y)
    (z' := 2763 - a) (by linarith) (by linarith) (by norm_num) (by linarith) hY rfl (by linarith)
  have v1 := ws h (x := 2 * 921) (y := Y) (z := 2763 - a) (x' := 921 + Y) (y' := 921 - 2 * a)
    (z' := 2763 - 2 * a) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have r0 := rf h (s := 317) (t := 2763) (by norm_num)
  rw [h.low (by linarith : (317 : ℝ) ≤ a)] at r0
  have r1 := rf h (s := 317 + 2 * a) (t := 2763 - 2 * a) (by ring)
  -- row (6): (win-slice) on `[a, Y]`, `[a, 3a - 604]`
  have i := an h 1 1 (u := Y) (v := 3 * a - 604) (p := 317 + 2 * a) (q := 2 * a) (r' := a)
    (s' := a) (by simp) (by simp) (by linarith) (by linarith) (by linarith) (by ring)
  -- row (7): (win-star)
  have m := mid h (D := 921) (s := s) hY (by linarith) h2 h3 (by linarith) hsY
  -- (win-five)
  have c := col h (D := 921) hY h2 h3 (by linarith) (by linarith)
  rcases le_total a (1525 / 4) with q1 | q1
  · -- `lp-r2-n2-3`, `[1485/4, 1525/4]`; row (8): monotonicity on `[s, 3a - 604]`
    have r8 := h.mono (by linarith : s ≤ 3 * a - 604)
    linarith only [hB, w0, v0, v1, r0, r1, i, m, r8, c, hY, z, z1, q1]
  · -- `lp-r2-n2-4`, `[1525/4, 1238/3]`; rows (9), (10): centre `440` and Lipschitz on
    -- `[a, s]`; row (11): monotonicity on `[Y, 3a - 604]`
    have r11 := h.mono (by linarith : Y ≤ 3 * a - 604)
    linarith only [hB, w0, v0, v1, r0, r1, i, m, c, b1, b2, r11, hY, z, z1]

/-- Third row, two windows. -/
theorem front_two_3 : Row 220 67 66 12 2 := by
  intro a G T h _ he h2 h3
  push_cast at h2 h3
  replace h3 : 67 ≤ 3 * a := by linarith
  rcases le_total a 27 with q | q
  · exact begin2 h h2 h3 (by norm_num) (by norm_num) (by norm_num)
      (by linarith)
  by_contra hB
  push Not at hB
  have hfar : 3 * a ≤ 86 := by
    by_contra hh
    have := far h (D := 67) h2 (by linarith) (by linarith) (by linarith)
    linarith
  have z1 : G a = 0 := h.low le_rfl
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 67 - a := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = 86 - 2 * a := ⟨_, rfl⟩
  have i31 := br h (D := 67) 3 1 hY h2 h3 le_rfl (by push_cast; linarith)
  push_cast at i31
  have b1 : G s ≤ 220 / 7 - a := by
    have := h.center (n := 7) (c := 220 / 7) h.time_zero (by norm_num) (by norm_num)
      (by linarith : a ≤ s)
    rw [z1, max_eq_left (by linarith)] at this
    linarith
  have m := mid h (D := 67) (s := s) hY (by linarith) h2 h3 (by linarith) (by linarith)
  have z : G (67 - 2 * a) = 0 := h.low (by linarith)
  obtain ⟨p2, p1, w0⟩ := Z6 h (D := 67) hY h2 h3 (by linarith)
  -- `R = P₂ - 2 y ≥ h - 2 u`
  have R := h.dilate (by linarith : 33 ≤ Y) 2 0
  norm_num at R
  -- the last four windows of `3 D`
  have y2 := ws h (x := Y) (y := Y) (z := 2 * Y) (x' := 67 - 2 * a) (y' := 67 - 2 * a)
    (z' := 134 - 3 * a) (by linarith) (by linarith) (by ring) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have v0 := ws h (x := 2 * 67) (y := 67) (z := 201) (x' := 67 + Y) (y' := Y)
    (z' := 201 - a) (by linarith) (by linarith) (by norm_num) (by linarith) hY rfl (by linarith)
  have v1 := ws h (x := 2 * 67) (y := Y) (z := 201 - a) (x' := 67 + Y) (y' := 67 - 2 * a)
    (z' := 201 - 2 * a) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have v2 := ws h (x := 67 + Y) (y := Y) (z := 201 - 2 * a) (x' := 2 * Y) (y' := 67 - 2 * a)
    (z' := 201 - 3 * a) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have v3 := ws h (x := 2 * Y) (y := Y) (z := 201 - 3 * a) (x' := 134 - 3 * a)
    (y' := 67 - 2 * a) (z' := 201 - 4 * a) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have w1 := ws h (x := 67) (y := Y) (z := 67 + Y) (x' := Y) (y' := 67 - 2 * a) (z' := 2 * Y)
    (by linarith) (by linarith) rfl hY (by linarith) (by linarith) (by linarith)
  have r0 := rf h (s := 19) (t := 201) (by norm_num)
  rw [h.low (by linarith : (19 : ℝ) ≤ a)] at r0
  have r1 := rf h (s := 19 + 3 * a) (t := 201 - 3 * a) (by ring)
  have m1 := h.mono (by linarith : 100 ≤ 19 + 3 * a)
  have f1 : 6 * G 67 - 3 * G Y + G 100 ≤ 3 * a := by linarith
  have d := h.dilate (by linarith : a ≤ s) 2 1
  rw [show ((2 : ℕ) : ℝ) * a + (1 : ℕ) * a = 3 * a by push_cast; ring] at d
  have m2 := h.mono (by push_cast; linarith : ((2 : ℕ) : ℝ) * s + (1 : ℕ) * a ≤ 201 - 4 * a)
  push_cast at d m2
  have f2 : 6 * G 67 + G (3 * a) + 2 * G s ≤ 91 := by linarith
  have g3 := h.mono (by linarith : 2 * Y ≤ 3 * a)
  have f3 : 12 * G 67 - 139 ≤ G (2 * a) := by linarith
  -- two bounds for `G 100`
  have n1 := an h 1 2 (u := 33) (v := 67) (p := 100) (q := 3 * a) (r' := a) (s' := 2 * a)
    (by simp) (by norm_num) (by linarith) h2 (by norm_num) (by ring)
  have n2 := sl h (lt_of_le_of_lt he hB) 1 (w := 33) (r := a) (p := 100) (q := 66 + a) (by simp)
    (by linarith) (by norm_num) rfl
  have n3 := h.lip (by linarith : 66 + a ≤ 67 + a)
  -- (Z5)
  have E1 := ws h (x := Y) (y := 2 * a) (z := 67 + a) (x' := 67 - 2 * a) (y' := a) (z' := 67)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have E2 := ws h (x := Y) (y := 3 * a) (z := 67 + 2 * a) (x' := 67 - 2 * a) (y' := 2 * a)
    (z' := 67 + a) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have E3 := ws h (x := Y) (y := 4 * a) (z := 67 + 3 * a) (x' := 67 - 2 * a) (y' := 3 * a)
    (z' := 67 + 2 * a) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have E4 := ws h (x := 67) (y := 4 * a) (z := 67 + 4 * a) (x' := Y) (y' := 3 * a)
    (z' := 67 + 3 * a) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have E5 := ws h (x := 67) (y := 5 * a) (z := 67 + 5 * a) (x' := Y) (y' := 4 * a)
    (z' := 67 + 4 * a) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have f4 : 15 * G 67 - 5 * G Y - (G (2 * Y) - 2 * G Y) + G (3 * a) ≤ 6 * a + 1 := by linarith
  obtain ⟨J, hJ⟩ : ∃ J, J = G (67 + 2 * a) - G 67 - 2 * G Y - G (3 * a) := ⟨_, rfl⟩
  have J0 : 0 ≤ J := by linarith
  have J1 : G s - G (2 * a) - 2 * G Y + 2 * a - 43 ≤ J := by
    have i := an h 1 2 (u := s) (v := 67) (p := 153 - 2 * a) (q := 3 * a) (r' := a)
      (s' := 2 * a) (by simp) (by norm_num) (by linarith) h2 (by linarith) (by ring)
    have r := rf h (s := 153 - 2 * a) (t := 67 + 2 * a) (by ring)
    linarith
  have f5 : 4 * G 67 + G Y + 2 * G (2 * Y) + J ≤ 177 - 4 * a + G (3 * a) := by
    have r5 := rf h (s := 153 - 5 * a) (t := 67 + 5 * a) (by ring)
    rw [h.low (by linarith : 153 - 5 * a ≤ a)] at r5
    have g4 := rf h (s := 220 - 4 * a) (t := 4 * a) (by ring)
    have g5 := rf h (s := 220 - 5 * a) (t := 5 * a) (by ring)
    have m4 := h.mono (by linarith : 67 + Y ≤ 220 - 4 * a)
    have m5 := h.mono (by linarith : 2 * Y ≤ 220 - 5 * a)
    linarith
  have f6 : 19 * G 67 + G (2 * a) ≤ 178 + 2 * a := by linarith
  have f7 : 16 * G 67 + 3 * G Y + J ≤ 316 - 4 * a := by linarith
  have f8 : 19 * G 67 - 2 * G (2 * a) ≤ 383 - 6 * a := by linarith
  linarith

end Erdos361.Paper.Window
end
