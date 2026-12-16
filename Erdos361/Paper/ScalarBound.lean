import Erdos361.Paper.ScalarModel
import Erdos361.W0.Closed

/-!
# The staircase bound for a clocked family (E361_Unified §5, window lemma)

`Clocked.bound`: if `X` is a clocked completed family then `prefixMass X d ≤ envelope d` for all
`0 < d ≤ 1/2`.  The corner values come from the certified profiles of `W0/CertifiedCorners`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open Erdos361.W0Contract Erdos361.W0Foundations

namespace Erdos361.Paper.Scalar

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {X : Q → Set ℝ} {ν : Q} {a : ℝ}

/-- The normalised window of length `a`. -/
def win (X : Q → Set ℝ) (a t : ℝ) : ℝ := (prefixMass X t - prefixMass X (t - a)) / a

/-- Cancellation of the sliding integrals. -/
theorem strip_integral {G : ℝ → ℝ} (hg : Continuous G) (h0 : ∀ t ≤ 0, G t = 0) {a : ℝ}
    (ha : 0 ≤ a) (d : ℝ) : (∫ t in 0..d, (G t - G (t - a))) = ∫ t in d - a..d, G t := by
  have hn : (∫ t in -a..0, G t) = 0 := by
    have he : (∫ t in -a..0, G t) = ∫ _t in -a..0, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith : -a ≤ 0)] at ht
      exact h0 t ht.2
    simpa using he
  have hs : IntervalIntegrable (fun t => G (t - a)) volume 0 d :=
    (hg.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 d
  have hi (x y : ℝ) : IntervalIntegrable G volume x y := hg.intervalIntegrable x y
  have hleft := intervalIntegral.integral_add_adjacent_intervals (hi (-a) 0) (hi 0 (d - a))
  have hright := intervalIntegral.integral_add_adjacent_intervals (hi 0 (d - a)) (hi (d - a) d)
  rw [intervalIntegral.integral_sub (hi 0 d) hs, intervalIntegral.integral_comp_sub_right]
  simp only [zero_sub] at *
  linarith

namespace Clocked
variable (hX : Clocked X ν a)
include hX

theorem mass_min : prefixMass X a = 0 := by
  have h := hX.toComp.slice_empty hX.pos.le fun g t ht hm =>
    (not_le_of_gt ht.2) (hX.least g t hm ht.1)
  rwa [mass_nonpos X le_rfl, sub_zero] at h

theorem mass_low {t : ℝ} (ht : t ≤ a) : prefixMass X t = 0 :=
  le_antisymm ((prefixMass_mono _ ht).trans_eq hX.mass_min) (prefixMass_nonneg _ _)

theorem root_slice (r : ℕ) {x y : ℝ} (h1 : x ≤ r * a) (h2 : r * a ≤ y) :
    ∃ g t, t ∈ X g ∧ x ≤ t ∧ t ≤ y := by
  obtain ⟨σ, hσ⟩ := hX.root
  exact ⟨r • σ, r * a, hX.toComp.multiple_mem hσ r, h1, h2⟩

theorem anchored (r s : ℕ) {x y : ℝ} (hx : r * a ≤ x) (hy : s * a ≤ y) :
    (prefixMass X x - prefixMass X (r * a)) + (prefixMass X y - prefixMass X (s * a)) ≤
      prefixMass X (x + y) - prefixMass X ((r + s) * a) := by
  have hh := hX.toComp.slice_sum (hX.root_slice r le_rfl hx) (hX.root_slice s le_rfl hy)
  simpa only [add_mul] using hh

theorem anchor_multiple (n : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    prefixMass X y - prefixMass X x ≤ prefixMass X (y + n * a) - prefixMass X (x + n * a) := by
  obtain ⟨σ, hσ⟩ := hX.root
  exact hX.toComp.slice_anchor (hX.toComp.multiple_mem hσ n) hxy

theorem profile : W0CertificateProfile.Profile a (prefixMass X) where
  a_pos := hX.pos
  a_half := hX.half
  nonneg := prefixMass_nonneg _
  upper _ ht := hX.toComp.mass_le_half ht
  nonpos _ ht := mass_nonpos X ht
  minimum := hX.mass_min
  mono _ _ h := sub_nonpos.2 (prefixMass_mono _ h)
  lip _ _ h := by linarith [prefixMass_lipschitz X h]
  reflection _ h0 h1 := hX.toComp.reflection h0 h1
  window_sum n hn x y hx hy hxy := by
    have hp : 0 ≤ (n : ℝ) * a := mul_nonneg (Nat.cast_nonneg _) hX.pos.le
    linarith [hX.window n hn x y hx hy (by linarith)]
  window_mono n x y hxy := by
    have hh := hX.anchor_multiple n (x := x - n * a) (y := y - n * a) (by linarith)
    simp only [sub_add_cancel] at hh
    linarith
  prefix_sum x y hx hy := by
    have hh := hX.anchored 1 1 (x := x) (y := y) (by simpa using hx) (by simpa using hy)
    norm_num [hX.mass_min] at hh
    linarith
  prefix_iterated n x hx := by
    have hh := hX.toComp.slice_iterated
      (hX.root_slice 1 (x := a) (y := x) (by simp) (by simpa using hx)) n
    rw [hX.mass_min, sub_zero] at hh
    linarith
  anchored_sum r s x y hx hy := by linarith [hX.anchored r s hx hy]
  dilate_slice n s x y hxy := by
    have hm := mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg (α := ℝ) n)
    by_cases hA : ∃ g t, t ∈ X g ∧ x ≤ t ∧ t ≤ y
    · linarith [hX.toComp.slice_iterated hA n, hX.anchor_multiple s hm]
    · have he := hX.toComp.slice_empty hxy fun g t ht h => hA ⟨g, t, h, ht.1.le, ht.2.le⟩
      have h1 := prefixMass_mono X (show (n : ℝ) * x + s * a ≤ n * y + s * a by linarith)
      rw [← mul_sub, he, mul_zero]
      linarith
  satellite_sum r n x y z hxy hpos hrz := by
    have hR := hX.root_slice r le_rfl hrz
    have hn := hX.toComp.slice_iterated hR n
    obtain ⟨σ, hσ⟩ := hX.root
    have hB : ∃ g t, t ∈ X g ∧ n * (r * a) ≤ t ∧ t ≤ n * z :=
      ⟨_, _, hX.toComp.multiple_mem (hX.toComp.multiple_mem hσ r) n, le_rfl,
        mul_le_mul_of_nonneg_left hrz (Nat.cast_nonneg n)⟩
    linarith [hX.toComp.slice_sum (hX.toComp.positive_slice_nonempty hxy hpos) hB]

/-! ### Windows -/

theorem win_nonneg (t : ℝ) : 0 ≤ win X a t :=
  div_nonneg (sub_nonneg.2 (prefixMass_mono _ (by linarith [hX.pos]))) hX.pos.le

theorem win_le_one (t : ℝ) : win X a t ≤ 1 := by
  have hh := prefixMass_lipschitz X (d₁ := t - a) (d₂ := t) (by linarith [hX.pos])
  unfold win
  rw [div_le_one hX.pos]
  linarith

theorem win_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1 + a) :
    win X a x + win X a y ≤ win X a (x + y) := by
  have := hX.window 1 one_pos x y hx hy (by simpa using hxy)
  simp only [Nat.cast_one, one_mul] at this
  unfold win
  rw [← add_div]
  exact div_le_div_of_nonneg_right this hX.pos.le

theorem win_iterated {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (hnt : n * t ≤ 1 + a) :
    n * win X a t ≤ win X a (n * t) := by
  induction n with
  | zero => simpa using hX.win_nonneg 0
  | succ n ih =>
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hnt ⊢
    linarith [ih (by linarith), hX.win_add (mul_nonneg (Nat.cast_nonneg n) ht) ht hnt]

theorem win_le_inv {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (hn : 0 < n) (hnt : n * t ≤ 1 + a) :
    win X a t ≤ 1 / (n : ℝ) := by
  have hi := (hX.win_iterated ht n hnt).trans (hX.win_le_one _)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hnr]
  linarith

theorem win_le_rational {t d : ℝ} (ht : 0 < t) (htd : t ≤ d) (hd : d < 1) :
    win X a t ≤ t / (1 - d) := by
  let n : ℕ := ⌊1 / t⌋₊
  have htf : 1 ≤ 1 / t := (le_div_iff₀ ht).mpr (by linarith)
  have hn : 0 < n := (Nat.le_floor_iff (by positivity)).mpr (by simpa using htf)
  have hnt : (n : ℝ) * t ≤ 1 := (le_div_iff₀ ht).mp (Nat.floor_le (by positivity))
  have hh := (div_lt_iff₀ ht).mp (Nat.lt_floor_add_one (1 / t))
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  refine (hX.win_le_inv ht.le n hn (by linarith [hX.pos])).trans ?_
  rw [div_le_div_iff₀ hnr (by linarith : 0 < 1 - d)]
  change 1 < ((n : ℝ) + 1) * t at hh
  nlinarith

theorem telescope (d : ℝ) (m : ℕ) : prefixMass X d =
    a * (∑ j ∈ Finset.range m, win X a (d - j * a)) + prefixMass X (d - m * a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hw : a * win X a (d - m * a) =
        prefixMass X (d - m * a) - prefixMass X (d - (m + 1) * a) := by
      unfold win
      rw [mul_div_cancel₀ _ hX.pos.ne']
      congr 2
      ring
    rw [Finset.sum_range_succ, mul_add, hw]
    push_cast
    linarith

omit [Fintype Q] [AddCommGroup Q] hX in
private theorem strip_sum (a d : ℝ) (m : ℕ) :
    (∑ j ∈ Finset.range m, (d - j * a)) = m * d - a * m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

omit [Fintype Q] [AddCommGroup Q] hX in
private theorem strip_bound {a d m : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hm : 2 ≤ m)
    (ham : a * m ≤ d) : a * (m * d - a * m * (m - 1) / 2) ≤ 3 * d ^ 2 / 4 := by
  have hb : 0 ≤ a * m := mul_nonneg ha (by linarith)
  have hsq : (a * m) ^ 2 ≤ d ^ 2 := (sq_le_sq₀ hb hd).mpr ham
  have hp : 0 ≤ a ^ 2 * m * (m - 2) :=
    mul_nonneg (mul_nonneg (sq_nonneg a) (by linarith)) (by linarith)
  nlinarith only [sq_nonneg (d - a * m), hp, hsq]

theorem small_mass {d : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) (had : a ≤ d / 2) :
    prefixMass X d ≤ 3 * d ^ 2 / (4 * (1 - d)) := by
  have ha := hX.pos
  let m : ℕ := ⌊d / a⌋₊
  have hm : 2 ≤ m := (Nat.le_floor_iff (by positivity)).mpr (by
    rw [le_div_iff₀ ha]; norm_num; linarith)
  have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmle : (m : ℝ) * a ≤ d := (le_div_iff₀ ha).mp (Nat.floor_le (by positivity))
  have hmlt : d < ((m : ℝ) + 1) * a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
  have hrem : prefixMass X (d - m * a) = 0 := hX.mass_low (by linarith)
  have hsum : (∑ j ∈ Finset.range m, win X a (d - j * a)) ≤
      (∑ j ∈ Finset.range m, (d - j * a)) / (1 - d) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjm : (j : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_iff.mpr (Finset.mem_range.mp hj)
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hp := mul_le_mul_of_nonneg_right hjm ha.le
    exact hX.win_le_rational (by nlinarith) (by nlinarith) (by linarith)
  rw [hX.telescope d m, hrem, add_zero]
  calc a * (∑ j ∈ Finset.range m, win X a (d - j * a))
      ≤ a * ((∑ j ∈ Finset.range m, (d - j * a)) / (1 - d)) :=
        mul_le_mul_of_nonneg_left hsum ha.le
    _ = a * ((m : ℝ) * d - a * m * (m - 1) / 2) / (1 - d) := by rw [strip_sum]; ring
    _ ≤ (3 * d ^ 2 / 4) / (1 - d) := div_le_div_of_nonneg_right
      (strip_bound ha.le hd.le hmr (by linarith)) (by linarith)
    _ = 3 * d ^ 2 / (4 * (1 - d)) := by rw [div_div]

/-! ### The estimate for small minima -/

theorem win_continuous : Continuous (win X a) :=
  ((hX.toComp.continuous).sub
    (hX.toComp.continuous.comp (continuous_id.sub continuous_const))).div_const a

theorem win_integral (d : ℝ) :
    a * (∫ t in 0..d, win X a t) = ∫ t in d - a..d, prefixMass X t := by
  rw [← strip_integral hX.toComp.continuous (fun _ => mass_nonpos X) hX.pos.le d]
  unfold win
  rw [intervalIntegral.integral_div, mul_div_cancel₀ _ hX.pos.ne']

theorem win_integral_one : (∫ t in 0..1, win X a t) = (1 - a) / 2 := by
  have ha := hX.pos
  have he : (∫ t in (1 - a)..1, prefixMass X t) = ∫ t in (1 - a)..1, t - (1 / 2 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith : 1 - a ≤ 1)] at ht
    have hr := hX.toComp.reflection (t := t) (by linarith [ht.1, hX.half]) ht.2
    rw [hX.mass_low (by linarith [ht.1])] at hr
    simp only
    linarith
  have hi := hX.win_integral 1
  rw [he, intervalIntegral.integral_sub (f := fun t : ℝ => t) (continuous_id.intervalIntegrable _ _)
    (intervalIntegrable_const (c := (1 / 2 : ℝ))), integral_id,
    intervalIntegral.integral_const] at hi
  simp only [one_pow, smul_eq_mul] at hi
  nlinarith

theorem small_minimum {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1 / 2) (k : ℕ) (hk : 0 < k)
    (hkd : k * d ≤ 1) :
    prefixMass X d ≤ (1 - a) * d ^ 2 / 2 + ((2 * (k : ℝ) - 1) * a) / (2 * (k : ℝ) ^ 2) := by
  have ha := hX.pos
  have hI := W0QuadraticGrowth.integral_le_quadratic hX.win_continuous
    (fun _ _ hx hy hxy => hX.win_add hx hy (by linarith)) hd (by linarith)
  rw [hX.win_integral_one] at hI
  have hT := W0TerminalMass.terminal_integral_lower hX.toComp.continuous (fun _ _ h => prefixMass_mono X h)
    (fun _ _ h => prefixMass_lipschitz X h) ha.le d
  rw [← hX.win_integral d] at hT
  have hz := hX.win_le_inv hd.le k hk (by linarith)
  have hz0 := hX.win_nonneg d
  have he : prefixMass X d - prefixMass X (d - a) = a * win X a d := by
    unfold win
    rw [mul_div_cancel₀ _ ha.ne']
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hu : 1 / (k : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hkr
  have hP : win X a d - win X a d ^ 2 / 2 ≤ 1 / (k : ℝ) - (1 / (k : ℝ)) ^ 2 / 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hz) (show 0 ≤ 2 - 1 / (k : ℝ) - win X a d by linarith)]
  have hc : a * (1 / (k : ℝ) - (1 / (k : ℝ)) ^ 2 / 2) =
      ((2 * (k : ℝ) - 1) * a) / (2 * (k : ℝ) ^ 2) := by
    field_simp
  have hP' := mul_le_mul_of_nonneg_left hP ha.le
  rw [hc] at hP'
  rw [he] at hT
  have hT' : a * (prefixMass X d - (∫ t in 0..d, win X a t)) ≤
      a * (a * (win X a d - win X a d ^ 2 / 2)) := by
    have : prefixMass X (d - a) = prefixMass X d - a * win X a d := by linarith
    rw [this] at hT
    nlinarith
  have := le_of_mul_le_mul_left hT' ha
  linarith

/-! ### The single band -/

theorem single_strip {b : ℝ} (hb : 0 ≤ b) (hba : b ≤ 2 * a) (n : ℕ) (hn : 0 < n)
    (hnb : n * b ≤ 1 + a) : prefixMass X b ≤ a / (n : ℝ) := by
  have hm := (hX.win_iterated hb n hnb).trans (hX.win_le_one (n * b))
  unfold win at hm
  rw [hX.mass_low (by linarith : b - a ≤ a), sub_zero, ← mul_div_assoc, div_le_one hX.pos] at hm
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hnreal]
  linarith

theorem single_band {d : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) (hda : d ≤ 2 * a) :
    prefixMass X d ≤ envelope d := by
  have ha := hX.pos
  by_cases had : a ≤ d
  swap
  · rw [hX.mass_low (le_of_not_ge had)]
    exact envelope_nonneg d
  let r : ℕ := ⌈1 / d⌉₊
  have hrlo : 1 / d ≤ (r : ℝ) := Nat.le_ceil _
  have hrhi : (r : ℝ) < 1 / d + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : (2 : ℝ) ≤ 1 / d := (le_div_iff₀ hd).mpr (by linarith)
  have hr : 2 ≤ r := by exact_mod_cast h2.trans hrlo
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hrm : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hrp : (0 : ℝ) < (r : ℝ) + 1 := by linarith
  have hlo : 1 / (r : ℝ) ≤ d := by
    rw [div_le_iff₀ hr0]
    linarith [(div_le_iff₀ hd).mp hrlo]
  have hhi : d ≤ 1 / ((r : ℝ) - 1) := by
    rw [le_div_iff₀ hrm]
    linarith [(lt_div_iff₀ hd).mp (show (r : ℝ) - 1 < 1 / d by linarith)]
  refine le_trans ?_ (W0SingleBand.single_band_envelope r hr hd.le hlo hhi)
  by_cases hac : a ≤ 1 / ((r : ℝ) + 1)
  · have he : a / (r : ℝ) ≤ 1 / ((r : ℝ) * (r + 1)) := by
      rw [mul_comm, ← div_div]
      exact div_le_div_of_nonneg_right hac hr0.le
    by_cases hdcut : d ≤ (1 + a) / (r : ℝ)
    · refine (hX.single_strip hd.le hda r (by omega) ?_).trans (he.trans (le_max_left _ _))
      linarith [(le_div_iff₀ hr0).mp hdcut]
    · have hb : (1 + a) / (r : ℝ) ≤ d := le_of_not_ge hdcut
      have hp := hX.single_strip (by positivity) (hb.trans hda) r (by omega)
        (by field_simp; exact le_rfl)
      have hl := prefixMass_lipschitz X hb
      refine le_trans ?_ (le_max_right _ _)
      have he' : a / (r : ℝ) + (d - (1 + a) / (r : ℝ)) = d - 1 / (r : ℝ) := by ring
      linarith
  · have hh := hX.toComp.interval_mass_bound r hr had
    rw [hX.mass_min, sub_zero] at hh
    refine hh.trans (max_le_max ?_ le_rfl)
    have he : 1 / (r : ℝ) - 1 / ((r : ℝ) + 1) = 1 / ((r : ℝ) * (r + 1)) := by field_simp; ring
    rw [← he]
    linarith

theorem small_cutoff {d : ℝ} (hd : 0 < d) (hdhi : d ≤ 1 / 20) : prefixMass X d ≤ envelope d := by
  by_cases had : a ≤ d / 2
  swap
  · exact hX.single_band hd (by linarith) (by linarith)
  refine (hX.small_mass hd (by linarith) had).trans
    (le_trans ?_ (W0SmallCutoff.rational_envelope_lower hd))
  rw [div_le_div_iff₀ (by linarith : 0 < 4 * (1 - d)) (by positivity : 0 < (1 + d) * (1 + 2 * d))]
  have hc : 3 * ((1 + d) * (1 + 2 * d)) ≤ 4 * (1 - d) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg d)]

/-! ### The corners -/

theorem corner {D B lo : ℝ} (k : ℕ) (h0 : 0 < D) (h2 : D ≤ 1 / 2) (hk : 0 < k) (hkD : k * D ≤ 1)
    (hS : envelope D = B)
    (hsm : ∀ x, 0 < x → x ≤ lo →
      (1 - x) * D ^ 2 / 2 + ((2 * (k : ℝ) - 1) * x) / (2 * (k : ℝ) ^ 2) ≤ B)
    (hc : ∀ G : ℝ → ℝ, W0CertificateProfile.Profile a G → lo < a → a < D / 2 → G D ≤ B) :
    prefixMass X D ≤ B := by
  by_cases hs : a ≤ lo
  · exact (hX.small_minimum h0 h2 k hk hkD).trans (hsm a hX.pos hs)
  by_cases hl : D / 2 ≤ a
  · rw [← hS]
    exact hX.single_band h0 h2 (by linarith)
  exact hc _ hX.profile (lt_of_not_ge hs) (lt_of_not_ge hl)

open Erdos361.W0AllCorners Erdos361.W0CertifiedCorners in
/-- The window lemma: the staircase bound for every clocked completed family. -/
theorem bound {d : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) : prefixMass X d ≤ envelope d := by
  by_cases hsmall : d ≤ 1 / 20
  · exact hX.small_cutoff hd hsmall
  refine W0Propagation.propagate (prefixMass X) (fun _ _ h => prefixMass_mono X h)
    (fun _ _ h => prefixMass_lipschitz X h)
    (hX.corner 19 (lo := 32129/1588019) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      envelope_11_210 (fun x h0 h => by norm_num; nlinarith only [h0, h])
      fun G p h1 h2 => profile_corner_11_210 p h1 (h2.trans_eq (by norm_num)))
    (hX.corner 18 (lo := 25839/1227779) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      envelope_21_380 (fun x h0 h => by norm_num; nlinarith only [h0, h])
      fun G p h1 h2 => profile_corner_21_380 p h1 (h2.trans_eq (by norm_num)))
    (hX.corner 17 (lo := 20519/936053) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      envelope_10_171 (fun x h0 h => by norm_num; nlinarith only [h0, h])
      fun G p h1 h2 => profile_corner_10_171 p h1 (h2.trans_eq (by norm_num)))
    (hX.corner 16 (lo := 16064/702575) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      envelope_19_306 (fun x h0 h => by norm_num; nlinarith only [h0, h])
      fun G p h1 h2 => profile_corner_19_306 p h1 (h2.trans_eq (by norm_num)))
    (hX.corner 15 (lo := 12375/518159) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      envelope_9_136 (fun x h0 h => by norm_num; nlinarith only [h0, h])
      fun G p h1 h2 => profile_corner_9_136 p h1 (h2.trans_eq (by norm_num)))
    (hX.corner 14 (lo := 9359/374639) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      envelope_17_240 (fun x h0 h => by norm_num; nlinarith only [h0, h])
      fun G p h1 h2 => profile_corner_17_240 p h1 (h2.trans_eq (by norm_num)))
    (hX.corner 13 (lo := 6929/264809) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      envelope_8_105 (fun x h0 h => by norm_num; nlinarith only [h0, h])
      fun G p h1 h2 => profile_corner_8_105 p h1 (h2.trans_eq (by norm_num)))
    (hX.corner 12 (lo := 5004/182363) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      envelope_15_182 (fun x h0 h => by norm_num; nlinarith only [h0, h])
      fun G p h1 h2 => profile_corner_15_182 p h1 (h2.trans_eq (by norm_num)))
    (hX.corner 11 (lo := 3509/121835) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      envelope_7_78 (fun x h0 h => by norm_num; nlinarith only [h0, h])
      fun G p h1 h2 => profile_corner_7_78 p h1 (h2.trans_eq (by norm_num)))
    (hX.corner 10 (lo := 2375/78539) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      envelope_13_132 (fun x h0 h => by norm_num; nlinarith only [h0, h])
      fun G p h1 h2 => profile_corner_13_132 p h1 (h2.trans_eq (by norm_num)))
    (hX.corner 9 (lo := 1539/48509) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      envelope_6_55 (fun x h0 h => by norm_num; nlinarith only [h0, h])
      fun G p h1 h2 => profile_corner_6_55 p h1 (h2.trans_eq (by norm_num)))
    (hX.corner 8 (lo := 944/28439) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      envelope_11_90 (fun x h0 h => by norm_num; nlinarith only [h0, h])
      fun G p h1 h2 => profile_corner_11_90 p h1 (h2.trans_eq (by norm_num)))
    (hX.corner 7 (lo := 539/15623) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      envelope_5_36 (fun x h0 h => by norm_num; nlinarith only [h0, h])
      fun G p h1 h2 => profile_corner_5_36 p h1 (h2.trans_eq (by norm_num)))
    (hX.corner 6 (lo := 279/7895) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      envelope_9_56 (fun x h0 h => by norm_num; nlinarith only [h0, h])
      fun G p h1 h2 => profile_corner_9_56 p h1 (h2.trans_eq (by norm_num)))
    (hX.corner 5 (lo := 125/3569) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      envelope_4_21 (fun x h0 h => by norm_num; nlinarith only [h0, h])
      fun G p h1 h2 => profile_corner_4_21 p h1 (h2.trans_eq (by norm_num)))
    (hX.corner 4 (lo := 44/1379) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      envelope_7_30 (fun x h0 h => by norm_num; nlinarith only [h0, h])
      fun G p h1 h2 => profile_corner_7_30 p h1 (h2.trans_eq (by norm_num)))
    (hX.corner 3 (lo := 351/8191) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      envelope_79_280 (fun x h0 h => by norm_num; nlinarith only [h0, h])
      fun G p h1 h2 => profile_corner_79_280 p h1 (h2.trans_eq (by norm_num)))
    (hX.corner 3 (lo := 1513431/39797831) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      envelope_921_3080 (fun x h0 h => by norm_num; nlinarith only [h0, h])
      fun G p h1 h2 => profile_corner_921_3080 p h1 (h2.trans_eq (by norm_num)))
    (hX.corner 3 (lo := 7119/201599) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      envelope_67_220 (fun x h0 h => by norm_num; nlinarith only [h0, h])
      fun G p h1 h2 => profile_corner_67_220 p h1 (h2.trans_eq (by norm_num)))
    (hX.corner 2 (lo := 71/2171) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      envelope_23_60 (fun x h0 h => by norm_num; nlinarith only [h0, h])
      fun G p h1 h2 => profile_corner_23_60 p h1 (h2.trans_eq (by norm_num)))
    (hX.corner 2 (lo := 439/11219) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      envelope_59_140 (fun x h0 h => by norm_num; nlinarith only [h0, h])
      fun G p h1 h2 => profile_corner_59_140 p h1 (h2.trans_eq (by norm_num)))
    (hX.corner 2 (lo := 143/3923) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      envelope_37_84 (fun x h0 h => by norm_num; nlinarith only [h0, h])
      fun G p h1 h2 => profile_corner_37_84 p h1 (h2.trans_eq (by norm_num)))
    d (le_of_lt (lt_of_not_ge hsmall)) hd2

end Clocked

end Erdos361.Paper.Scalar
end
