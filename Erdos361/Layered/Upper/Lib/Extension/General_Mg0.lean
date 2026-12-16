import Erdos361.Layered.Upper.Lib.Extension.Rows
import Erdos361.Layered.Upper.Lib.Extension.Data.B17_0
import Erdos361.Layered.Upper.Lib.Extension.ArithAll_Mg1
import Erdos361.Layered.Upper.Lib.Extension.ArithAll_Mg0

/-! merged module `Leanify.Extension.General_Mg0` (cj_cluster): `Leanify.Extension.Grid`, `Leanify.Extension.Data.A5_0`, `Leanify.Extension.Data.A5`, `Leanify.Extension.Data.A7_0`, `Leanify.Extension.Data.A7`, `Leanify.Extension.Data.A11_0`, `Leanify.Extension.Data.A11`, `Leanify.Extension.Data.A13_0`, `Leanify.Extension.Data.A13`, `Leanify.Extension.Data.B5_0`, `Leanify.Extension.Data.B5`, `Leanify.Extension.Data.B7_0`, `Leanify.Extension.Data.B7`, `Leanify.Extension.Data.B11_0`, `Leanify.Extension.Data.B11`, `Leanify.Extension.Data.B13_0`, `Leanify.Extension.Data.B13`, `Leanify.Extension.Data.B17_1`, `Leanify.Extension.Data.B17`, `Leanify.Extension.ArithAll` -/

section
-- from `Leanify.Extension.Grid`
set_option autoImplicit false
noncomputable section
open Finset

namespace Leanify.Extension

/-- `gidx m a = ⌈a m / 30⌉`. -/
def gidx (m a : ℕ) : ℕ := (a * m + 29) / 30

theorem gidx_le_iff (m a K : ℕ) : gidx m a ≤ K ↔ a * m ≤ K * 30 := by
  unfold gidx; omega

theorem gidx_mul_ge (m a : ℕ) : a * m ≤ gidx m a * 30 := by
  unfold gidx; omega

theorem gidx_zero (m : ℕ) : gidx m 0 = 0 := by unfold gidx; simp

theorem gidx_thirty (m : ℕ) : gidx m 30 = m := by unfold gidx; omega

theorem gidx_mono (m : ℕ) {a b : ℕ} (h : a ≤ b) : gidx m a ≤ gidx m b := by
  have := Nat.mul_le_mul_right m h
  unfold gidx; omega

theorem gidx_add_le (m a b : ℕ) : gidx m (a + b) ≤ gidx m a + gidx m b := by
  have e : (a + b) * m = a * m + b * m := by ring
  unfold gidx; rw [e]; omega

theorem le_grid_iff {m : ℕ} (hm : 0 < m) (a K : ℕ) : a ≤ K * 30 / m ↔ gidx m a ≤ K := by
  rw [Nat.le_div_iff_mul_le hm, gidx_le_iff]

theorem top_two {m a b : ℕ} (h : 30 ≤ a + b) : m ≤ gidx m a + gidx m b := by
  have h1 := gidx_mul_ge m a
  have h2 := gidx_mul_ge m b
  have h3 := Nat.mul_le_mul_right m h
  have e : (a + b) * m = a * m + b * m := by ring
  rw [e] at h3
  omega

theorem top_three {m a b c : ℕ} (h : 30 ≤ a + b + c) :
    m ≤ gidx m a + gidx m b + gidx m c := by
  have h1 := gidx_mul_ge m a
  have h2 := gidx_mul_ge m b
  have h4 := gidx_mul_ge m c
  have h3 := Nat.mul_le_mul_right m h
  have e : (a + b + c) * m = a * m + b * m + c * m := by ring
  rw [e] at h3
  omega

theorem top_k {m a k s : ℕ} (h : 30 ≤ a + k * s) : m ≤ gidx m a + k * gidx m s := by
  have h1 := gidx_mul_ge m a
  have h2 := Nat.mul_le_mul_left k (gidx_mul_ge m s)
  have h3 := Nat.mul_le_mul_right m h
  have e : (a + k * s) * m = a * m + k * (s * m) := by ring
  have e2 : k * (gidx m s * 30) = (k * gidx m s) * 30 := by ring
  rw [e] at h3
  rw [e2] at h2
  omega

theorem sum_range_mul (f : ℕ → ℝ) (A B : ℕ) :
    ∑ k ∈ range (A * B), f k = ∑ a ∈ range A, ∑ s ∈ range B, f (a * B + s) := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [show (A + 1) * B = A * B + B by ring, sum_range_add, ih, sum_range_succ]

theorem sum_const_inner (g : ℕ → ℝ) (A B : ℕ) :
    ∑ a ∈ range A, ∑ _s ∈ range B, g a = (B : ℝ) * ∑ a ∈ range A, g a := by
  rw [mul_sum]; simp

/-- Upper Riemann sum (objective transfer): `30 Σ_{i<m} L_{i+1} ≤ m Σ_{a<30} L(c a)`. -/
theorem riemann_up {L : ℕ → ℝ} (hL : Antitone L) {m : ℕ} (hm : 0 < m) :
    30 * ∑ i ∈ range m, L (i + 1) ≤ (m : ℝ) * ∑ a ∈ range 30, L (gidx m a) := by
  have lhs : (30 : ℝ) * ∑ i ∈ range m, L (i + 1) = ∑ k ∈ range (m * 30), L (k / 30 + 1) := by
    rw [sum_range_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h : ∀ t ∈ range 30, L ((i * 30 + t) / 30 + 1) = L (i + 1) := fun t ht => by
      rw [mem_range] at ht; rw [show (i * 30 + t) / 30 = i by omega]
    rw [sum_congr rfl h, sum_const, card_range, nsmul_eq_mul]; norm_num
  have rhs : (m : ℝ) * ∑ a ∈ range 30, L (gidx m a) =
      ∑ k ∈ range (30 * m), L (gidx m (k / m)) := by
    rw [sum_range_mul, ← sum_const_inner]
    refine sum_congr rfl fun a _ => sum_congr rfl fun s hs => ?_
    rw [mem_range] at hs
    rw [show (a * m + s) / m = a by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hs, zero_add]]
  rw [lhs, rhs, mul_comm m 30]
  refine sum_le_sum fun k _ => hL ?_
  rw [gidx_le_iff]
  have : k / m * m ≤ k := Nat.div_mul_le_self k m
  omega

variable {p : ℕ} {lo hi T Hh d : ℝ} {L V : ℕ → ℝ} {I R : ℕ}

/-- The grid sample of a fine row system satisfies the coarse rows (any piece). -/
theorem coarse_of_fine (hr : ExtRows p lo hi T Hh d L V I R) (hm : 18 ≤ p - 1) :
    ExtRows 31 lo hi T Hh d (fun a => L (gidx (p - 1) a)) (fun a => V (gidx (p - 1) a))
      (I * 30 / (p - 1)) (R * 30 / (p - 1)) := by
  set m := p - 1 with hmdef
  have hm0 : 0 < m := by omega
  have hI := hr.hI
  have hRm := hr.hRm
  have hRI := hr.hRI
  have Lanti : Antitone L := antitone_nat_of_succ_le hr.Lmon
  have Vanti : Antitone V := antitone_nat_of_succ_le hr.Vmon
  have gI : ∀ a, a ≤ I * 30 / m → gidx m a ≤ I := fun a ha => (le_grid_iff hm0 a I).mp ha
  have gR : ∀ a, a ≤ R * 30 / m → gidx m a ≤ R := fun a ha => (le_grid_iff hm0 a R).mp ha
  have gmin : ∀ a b, gidx m (min (a + b) 30) ≤ min (gidx m a + gidx m b) m := by
    intro a b
    exact le_min ((gidx_mono m (min_le_left _ _)).trans (gidx_add_le m a b))
      ((gidx_mono m (min_le_right _ _)).trans (le_of_eq (gidx_thirty m)))
  have hp1 : p - 1 = m := rfl
  exact
    { w1 := hr.w1
      w2 := hr.w2
      hI := by
        show I * 30 / m ≤ 31 - 1
        exact Nat.div_le_of_le_mul (by nlinarith)
      hRm := by
        show R * 30 / m < 31 - 1
        exact (Nat.div_lt_iff_lt_mul hm0).mpr (by nlinarith)
      hRI := Nat.div_le_div_right (Nat.mul_le_mul_right 30 hRI)
      L_nonneg := fun a => hr.L_nonneg _
      V_nonneg := fun a => hr.V_nonneg _
      L_zero := by
        intro a ha
        apply hr.L_zero
        by_contra hn
        push Not at hn
        have := (le_grid_iff hm0 a I).mpr hn
        omega
      V_zero := by
        intro a ha
        apply hr.V_zero
        by_contra hn
        push Not at hn
        have := (le_grid_iff hm0 a R).mpr hn
        omega
      Lmon := fun a => Lanti (gidx_mono m (Nat.le_succ a))
      Vmon := fun a => Vanti (gidx_mono m (Nat.le_succ a))
      contain := fun a => hr.contain _
      dense := by
        show T ≤ L (gidx m 0)
        rw [gidx_zero]; exact hr.dense
      boxL := fun a => hr.boxL _
      boxV := fun a => hr.boxV _
      bm := by
        intro a b
        show L (gidx m a) + L (gidx m b) ≤ d + L (gidx m (min (a + b) (31 - 1)))
        have h := hr.bm (gidx m a) (gidx m b)
        rw [hp1] at h
        have := Lanti (gmin a b)
        linarith
      safeBM := by
        intro a b
        show V (gidx m a) + L (gidx m b) ≤ d + V (gidx m (min (a + b) (31 - 1)))
        have h := hr.safeBM (gidx m a) (gidx m b)
        rw [hp1] at h
        have := Vanti (gmin a b)
        linarith
      pair := by
        intro a b ha hb htop
        have h := hr.pair (gidx m a) (gidx m b) (gR a ha) (gI b hb)
          (by rw [hp1]; exact top_two (by simpa using htop))
        simpa [gidx_zero] using h
      word2 := by
        intro a b c ha hb hc htop
        have h := hr.word2 (gidx m a) (gidx m b) (gidx m c) (gR a ha) (gI b hb) (gI c hc)
          (by rw [hp1]; exact top_three (by simpa using htop))
        simpa [gidx_zero] using h
      wordk := by
        intro a k s ha hs hk3 hk7 htop
        have h := hr.wordk (gidx m a) k (gidx m s) (gR a ha) (gI s hs) hk3 hk7
          (by rw [hp1]; exact top_k (by simpa using htop))
        simpa [gidx_zero] using h
      half := by
        intro a s ha htop
        exact hr.half (gidx m a) (gidx m s) (gR a ha)
          (by rw [hp1]; exact top_k (k := 2) (by simpa using htop))
      cut := by
        intro a k s ha hk3 hk5 htop
        exact hr.cut (gidx m a) k (gidx m s) (gR a ha) hk3 hk5
          (by rw [hp1]; exact top_k (by simpa using htop)) }

/-- **Tail.** A grid certificate at `(30, 18)` gives the fine statement for every `p ≥ 19`. -/
theorem arith_of_coarse {lo hi : ℝ} {Tf Hf : ℝ → ℝ}
    (hC : ∀ (d : ℝ) (L V : ℕ → ℝ) (I R : ℕ), ExtRows 31 lo hi (Tf d) (Hf d) d L V I R →
      ∑ a ∈ range 30, (L a + V a) + ((30 : ℕ) / ((18 : ℕ) : ℝ)) * (L 0 + V 0 - Tf d) ≤
        (30 : ℕ) * Tf d)
    {p : ℕ} (hp : 19 ≤ p) (d : ℝ) (L V : ℕ → ℝ) (I R : ℕ)
    (hr : ExtRows p lo hi (Tf d) (Hf d) d L V I R) :
    ∑ i ∈ range p, (L i + V i) ≤ p * Tf d := by
  have hm : 18 ≤ p - 1 := by omega
  set m := p - 1 with hmdef
  have hm0 : 0 < m := by omega
  have hc := hC d _ _ _ _ (coarse_of_fine hr hm)
  simp only [gidx_zero] at hc
  have Lanti : Antitone L := antitone_nat_of_succ_le hr.Lmon
  have Vanti : Antitone V := antitone_nat_of_succ_le hr.Vmon
  have uL := riemann_up Lanti hm0
  have uV := riemann_up Vanti hm0
  have hS : ∑ i ∈ range p, (L i + V i) =
      L 0 + V 0 + (∑ i ∈ range m, L (i + 1) + ∑ i ∈ range m, V (i + 1)) := by
    rw [show p = m + 1 by omega, sum_range_succ', sum_add_distrib]; ring
  rw [hS]
  rw [sum_add_distrib] at hc
  have hX : Tf d ≤ L 0 + V 0 := by linarith [hr.dense, hr.V_nonneg 0]
  have hmR : (18 : ℝ) ≤ m := by exact_mod_cast hm
  have hpR : (p : ℝ) = m + 1 := by rw [show p = m + 1 by omega]; push_cast; ring
  rw [hpR]
  set A := ∑ a ∈ range 30, L (gidx m a)
  set B := ∑ a ∈ range 30, V (gidx m a)
  set X := L 0 + V 0
  set T := Tf d
  have hc' : A + B ≤ 30 * T - (30 / 18) * (X - T) := by
    push_cast at hc
    linarith
  have hmA : (m : ℝ) * (A + B) ≤ m * (30 * T - (30 / 18) * (X - T)) :=
    mul_le_mul_of_nonneg_left hc' (by linarith)
  have hfin := mul_nonneg (sub_nonneg.mpr hX) (show (0 : ℝ) ≤ m / 18 - 1 by linarith)
  nlinarith

end Leanify.Extension
end
end

section
-- from `Leanify.Extension.Data.A5_0`
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

namespace Leanify.Extension

theorem extA5_0_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 5 d L V 0 0) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 0 < 5 by norm_num), sum_support hr.V_zero (show 0 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  norm_num at t0 t1
  linarith

theorem extA5_I0 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 5 d L V 0 R) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 0 := hr.hRI
  have hRm : R < 4 := hr.hRm
  interval_cases R
  exacts [extA5_0_0 hr]

theorem extA5_1_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 5 d L V 1 0) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 1 < 5 by norm_num), sum_support hr.V_zero (show 0 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 1
  norm_num at t0 t1
  linarith

theorem extA5_1_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 5 d L V 1 1) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 1 < 5 by norm_num), sum_support hr.V_zero (show 1 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.contain 1
  have t3 := hr.wordk 1 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3
  linarith

theorem extA5_I1 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 5 d L V 1 R) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 1 := hr.hRI
  have hRm : R < 4 := hr.hRm
  interval_cases R
  exacts [extA5_1_0 hr, extA5_1_1 hr]

theorem extA5_2_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 5 d L V 2 0) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 5 by norm_num), sum_support hr.V_zero (show 0 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.L_nonneg 2
  have t2 := hr.bm 1 1
  have t3 := hr.safeBM 0 1
  have t4 := hr.word2 0 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extA5_2_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 5 d L V 2 1) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 5 by norm_num), sum_support hr.V_zero (show 1 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.L_nonneg 2
  have t2 := hr.word2 0 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.word2 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3
  linarith

theorem extA5_2_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 5 d L V 2 2) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 5 by norm_num), sum_support hr.V_zero (show 2 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.contain 1
  have t2 := hr.word2 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.word2 2 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 2 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extA5_I2 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 5 d L V 2 R) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 2 := hr.hRI
  have hRm : R < 4 := hr.hRm
  interval_cases R
  exacts [extA5_2_0 hr, extA5_2_1 hr, extA5_2_2 hr]

theorem extA5_3_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 5 d L V 3 0) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 5 by norm_num), sum_support hr.V_zero (show 0 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.word2 0 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t1 := hr.half 0 2 (by norm_num) (by norm_num)
  norm_num at t0 t1
  linarith

theorem extA5_3_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 5 d L V 3 1) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 5 by norm_num), sum_support hr.V_zero (show 1 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.L_nonneg 3
  have t3 := hr.word2 0 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 0 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 1 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extA5_3_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 5 d L V 3 2) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 5 by norm_num), sum_support hr.V_zero (show 2 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.pair 1 3 (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.pair 2 2 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.half 2 1 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3
  linarith

theorem extA5_3_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 5 d L V 3 3) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 5 by norm_num), sum_support hr.V_zero (show 3 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.dense
  have t2 := hr.pair 1 3 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 2 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extA5_I3 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 5 d L V 3 R) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 3 := hr.hRI
  have hRm : R < 4 := hr.hRm
  interval_cases R
  exacts [extA5_3_0 hr, extA5_3_1 hr, extA5_3_2 hr, extA5_3_3 hr]

theorem extA5_4_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 5 d L V 4 0) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 5 by norm_num), sum_support hr.V_zero (show 0 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 2
  have t2 := hr.V_nonneg 0
  have t3 := hr.pair 0 4 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 0 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.half 0 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extA5_4_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 5 d L V 4 1) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 5 by norm_num), sum_support hr.V_zero (show 1 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.pair 0 4 (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.half 0 2 (by norm_num) (by norm_num)
  have t3 := hr.pair 1 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3
  linarith

theorem extA5_4_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 5 d L V 4 2) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 5 by norm_num), sum_support hr.V_zero (show 2 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.dense
  have t1 := hr.pair 0 4 (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.pair 1 3 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 2 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.half 2 1 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extA5_4_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 5 d L V 4 3) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 5 by norm_num), sum_support hr.V_zero (show 3 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.dense
  have t1 := hr.pair 0 4 (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.pair 1 3 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 2 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extA5_I4 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 5 d L V 4 R) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 4 := hr.hRI
  have hRm : R < 4 := hr.hRm
  interval_cases R
  exacts [extA5_4_0 hr, extA5_4_1 hr, extA5_4_2 hr, extA5_4_3 hr]

end Leanify.Extension
end

section
-- from `Leanify.Extension.Data.A5`
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

namespace Leanify.Extension

theorem extArithA_5 : ExtArithA 5 := by
  intro d L V I R hr
  have hI : I ≤ 4 := by have := hr.hI; omega
  interval_cases I
  exacts [extA5_I0 hr, extA5_I1 hr, extA5_I2 hr, extA5_I3 hr, extA5_I4 hr]

end Leanify.Extension
end

section
-- from `Leanify.Extension.Data.A7_0`
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

namespace Leanify.Extension

theorem extA7_0_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 7 d L V 0 0) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 0 < 7 by norm_num), sum_support hr.V_zero (show 0 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  norm_num at t0 t1
  linarith

theorem extA7_I0 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 7 d L V 0 R) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 0 := hr.hRI
  have hRm : R < 6 := hr.hRm
  interval_cases R
  exacts [extA7_0_0 hr]

theorem extA7_1_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 7 d L V 1 0) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 1 < 7 by norm_num), sum_support hr.V_zero (show 0 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 1
  norm_num at t0 t1
  linarith

theorem extA7_1_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 7 d L V 1 1) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 1 < 7 by norm_num), sum_support hr.V_zero (show 1 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.safeBM 1 1
  norm_num at t0 t1 t2
  linarith

theorem extA7_I1 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 7 d L V 1 R) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 1 := hr.hRI
  have hRm : R < 6 := hr.hRm
  interval_cases R
  exacts [extA7_1_0 hr, extA7_1_1 hr]

theorem extA7_2_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 7 d L V 2 0) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 7 by norm_num), sum_support hr.V_zero (show 0 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 1
  have t2 := hr.safeBM 0 1
  have t3 := hr.wordk 0 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3
  linarith

theorem extA7_2_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 7 d L V 2 1) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 7 by norm_num), sum_support hr.V_zero (show 1 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  have t2 := hr.wordk 0 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3
  linarith

theorem extA7_2_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 7 d L V 2 2) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 7 by norm_num), sum_support hr.V_zero (show 2 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 1
  have t1 := hr.bm 1 1
  have t2 := hr.safeBM 0 1
  have t3 := hr.word2 2 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3
  linarith

theorem extA7_I2 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 7 d L V 2 R) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 2 := hr.hRI
  have hRm : R < 6 := hr.hRm
  interval_cases R
  exacts [extA7_2_0 hr, extA7_2_1 hr, extA7_2_2 hr]

theorem extA7_3_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 7 d L V 3 0) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 7 by norm_num), sum_support hr.V_zero (show 0 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.bm 1 1
  have t1 := hr.word2 0 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.wordk 0 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2
  linarith

theorem extA7_3_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 7 d L V 3 1) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 7 by norm_num), sum_support hr.V_zero (show 1 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.L_nonneg 3
  have t2 := hr.word2 0 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.wordk 0 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.safeBM 1 1
  have t5 := hr.word2 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extA7_3_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 7 d L V 3 2) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 7 by norm_num), sum_support hr.V_zero (show 2 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.L_nonneg 3
  have t2 := hr.word2 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.word2 2 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3
  linarith

theorem extA7_3_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 7 d L V 3 3) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 7 by norm_num), sum_support hr.V_zero (show 3 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.contain 2
  have t2 := hr.word2 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.word2 3 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3
  linarith

theorem extA7_I3 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 7 d L V 3 R) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 3 := hr.hRI
  have hRm : R < 6 := hr.hRm
  interval_cases R
  exacts [extA7_3_0 hr, extA7_3_1 hr, extA7_3_2 hr, extA7_3_3 hr]

theorem extA7_4_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 7 d L V 4 0) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 7 by norm_num), sum_support hr.V_zero (show 0 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL5 := hr.L_zero 5 (by norm_num)
  have t0 := hr.bm 1 1
  have t1 := hr.bm 1 4
  have t2 := hr.word2 0 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.word2 0 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.wordk 0 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.cut 0 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extA7_4_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 7 d L V 4 1) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 7 by norm_num), sum_support hr.V_zero (show 1 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.safeBM 0 2
  have t3 := hr.word2 0 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 0 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 1 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extA7_4_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 7 d L V 4 2) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 7 by norm_num), sum_support hr.V_zero (show 2 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.word2 0 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.word2 1 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 2 4 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 2 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 2 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extA7_4_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 7 d L V 4 3) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 7 by norm_num), sum_support hr.V_zero (show 3 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.L_nonneg 4
  have t4 := hr.word2 1 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 2 4 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 2 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 3 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extA7_4_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 7 d L V 4 4) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 7 by norm_num), sum_support hr.V_zero (show 4 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.contain 1
  have t2 := hr.dense
  have t3 := hr.pair 2 4 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 3 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 2 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 4 1 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extA7_I4 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 7 d L V 4 R) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 4 := hr.hRI
  have hRm : R < 6 := hr.hRm
  interval_cases R
  exacts [extA7_4_0 hr, extA7_4_1 hr, extA7_4_2 hr, extA7_4_3 hr, extA7_4_4 hr]

theorem extA7_5_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 7 d L V 5 0) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 7 by norm_num), sum_support hr.V_zero (show 0 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL6 := hr.L_zero 6 (by norm_num)
  have t0 := hr.bm 2 4
  have t1 := hr.word2 0 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.half 0 3 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2
  linarith

theorem extA7_5_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 7 d L V 5 1) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 7 by norm_num), sum_support hr.V_zero (show 1 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.word2 0 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.half 0 3 (by norm_num) (by norm_num)
  have t3 := hr.pair 1 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3
  linarith

theorem extA7_5_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 7 d L V 5 2) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 7 by norm_num), sum_support hr.V_zero (show 2 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.word2 0 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 1 5 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 2 4 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.half 2 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extA7_5_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 7 d L V 5 3) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 7 by norm_num), sum_support hr.V_zero (show 3 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.pair 1 5 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 4 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.half 2 2 (by norm_num) (by norm_num)
  have t5 := hr.pair 3 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extA7_5_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 7 d L V 5 4) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 7 by norm_num), sum_support hr.V_zero (show 4 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.dense
  have t2 := hr.pair 1 5 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 4 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 3 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 2 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 4 1 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extA7_5_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 7 d L V 5 5) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 7 by norm_num), sum_support hr.V_zero (show 5 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.dense
  have t2 := hr.pair 1 5 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 4 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 3 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 2 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extA7_I5 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 7 d L V 5 R) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 5 := hr.hRI
  have hRm : R < 6 := hr.hRm
  interval_cases R
  exacts [extA7_5_0 hr, extA7_5_1 hr, extA7_5_2 hr, extA7_5_3 hr, extA7_5_4 hr, extA7_5_5 hr]

theorem extA7_6_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 7 d L V 6 0) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 7 by norm_num), sum_support hr.V_zero (show 0 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 3
  have t2 := hr.Lmon 4
  have t3 := hr.V_nonneg 0
  have t4 := hr.pair 0 6 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 0 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 0 3 (by norm_num) (by norm_num)
  have t7 := hr.cut 0 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extA7_6_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 7 d L V 6 1) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 7 by norm_num), sum_support hr.V_zero (show 1 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 3
  have t2 := hr.pair 0 6 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.half 0 3 (by norm_num) (by norm_num)
  have t4 := hr.cut 0 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 1 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extA7_6_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 7 d L V 6 2) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 7 by norm_num), sum_support hr.V_zero (show 2 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.pair 0 6 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.half 0 3 (by norm_num) (by norm_num)
  have t4 := hr.pair 1 5 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 2 4 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 2 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extA7_6_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 7 d L V 6 3) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 7 by norm_num), sum_support hr.V_zero (show 3 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.pair 0 6 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 1 5 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 2 4 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.half 2 2 (by norm_num) (by norm_num)
  have t6 := hr.pair 3 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extA7_6_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 7 d L V 6 4) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 7 by norm_num), sum_support hr.V_zero (show 4 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.dense
  have t1 := hr.pair 0 6 (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.pair 1 5 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 4 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 3 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 2 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 4 1 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extA7_6_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 7 d L V 6 5) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 7 by norm_num), sum_support hr.V_zero (show 5 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.dense
  have t1 := hr.pair 0 6 (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.pair 1 5 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 4 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 3 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 2 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extA7_I6 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 7 d L V 6 R) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 6 := hr.hRI
  have hRm : R < 6 := hr.hRm
  interval_cases R
  exacts [extA7_6_0 hr, extA7_6_1 hr, extA7_6_2 hr, extA7_6_3 hr, extA7_6_4 hr, extA7_6_5 hr]

end Leanify.Extension
end

section
-- from `Leanify.Extension.Data.A7`
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

namespace Leanify.Extension

theorem extArithA_7 : ExtArithA 7 := by
  intro d L V I R hr
  have hI : I ≤ 6 := by have := hr.hI; omega
  interval_cases I
  exacts [extA7_I0 hr, extA7_I1 hr, extA7_I2 hr, extA7_I3 hr, extA7_I4 hr, extA7_I5 hr, extA7_I6 hr]

end Leanify.Extension
end

section
-- from `Leanify.Extension.Data.A11_0`
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

namespace Leanify.Extension

theorem extA11_0_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 0 0) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 0 < 11 by norm_num), sum_support hr.V_zero (show 0 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  norm_num at t0 t1
  linarith

theorem extA11_I0 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 11 d L V 0 R) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 0 := hr.hRI
  have hRm : R < 10 := hr.hRm
  interval_cases R
  exacts [extA11_0_0 hr]

theorem extA11_1_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 1 0) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 1 < 11 by norm_num), sum_support hr.V_zero (show 0 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 1
  norm_num at t0 t1
  linarith

theorem extA11_1_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 1 1) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 1 < 11 by norm_num), sum_support hr.V_zero (show 1 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL2 := hr.L_zero 2 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  have t2 := hr.contain 1
  have t3 := hr.bm 1 1
  norm_num at t0 t1 t2 t3
  linarith

theorem extA11_I1 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 11 d L V 1 R) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 1 := hr.hRI
  have hRm : R < 10 := hr.hRm
  interval_cases R
  exacts [extA11_1_0 hr, extA11_1_1 hr]

theorem extA11_2_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 2 0) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 11 by norm_num), sum_support hr.V_zero (show 0 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL4 := hr.L_zero 4 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 2
  have t2 := hr.safeBM 0 1
  norm_num at t0 t1 t2
  linarith

theorem extA11_2_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 2 1) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 11 by norm_num), sum_support hr.V_zero (show 1 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 2
  have t2 := hr.safeBM 1 1
  norm_num at t0 t1 t2
  linarith

theorem extA11_2_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 2 2) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 11 by norm_num), sum_support hr.V_zero (show 2 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.contain 2
  have t2 := hr.safeBM 0 1
  have t3 := hr.safeBM 1 2
  norm_num at t0 t1 t2 t3
  linarith

theorem extA11_I2 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 11 d L V 2 R) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 2 := hr.hRI
  have hRm : R < 10 := hr.hRm
  interval_cases R
  exacts [extA11_2_0 hr, extA11_2_1 hr, extA11_2_2 hr]

theorem extA11_3_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 3 0) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 11 by norm_num), sum_support hr.V_zero (show 0 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL4 := hr.L_zero 4 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 3
  have t2 := hr.bm 2 2
  have t3 := hr.safeBM 0 1
  have t4 := hr.wordk 0 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extA11_3_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 3 1) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 11 by norm_num), sum_support hr.V_zero (show 1 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL4 := hr.L_zero 4 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 1
  have t2 := hr.bm 2 2
  have t3 := hr.safeBM 0 2
  have t4 := hr.safeBM 1 1
  have t5 := hr.wordk 1 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extA11_3_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 3 2) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 11 by norm_num), sum_support hr.V_zero (show 2 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 3
  have t2 := hr.safeBM 1 2
  have t3 := hr.safeBM 2 1
  norm_num at t0 t1 t2 t3
  linarith

theorem extA11_3_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 3 3) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 11 by norm_num), sum_support hr.V_zero (show 3 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.boxV 0
  have t2 := hr.contain 2
  have t3 := hr.contain 3
  have t4 := hr.bm 1 2
  have t5 := hr.wordk 1 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.wordk 2 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extA11_I3 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 11 d L V 3 R) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 3 := hr.hRI
  have hRm : R < 10 := hr.hRm
  interval_cases R
  exacts [extA11_3_0 hr, extA11_3_1 hr, extA11_3_2 hr, extA11_3_3 hr]

theorem extA11_4_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 4 0) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 11 by norm_num), sum_support hr.V_zero (show 0 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL5 := hr.L_zero 5 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 4
  have t2 := hr.safeBM 0 1
  have t3 := hr.wordk 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.wordk 0 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.wordk 0 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extA11_4_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 4 1) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 11 by norm_num), sum_support hr.V_zero (show 1 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 1
  have t2 := hr.safeBM 0 2
  have t3 := hr.wordk 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.wordk 0 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 1
  have t6 := hr.wordk 1 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extA11_4_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 4 2) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 11 by norm_num), sum_support hr.V_zero (show 2 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.L_nonneg 4
  have t1 := hr.bm 1 1
  have t2 := hr.safeBM 0 3
  have t3 := hr.safeBM 1 2
  have t4 := hr.word2 2 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.wordk 2 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extA11_4_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 4 3) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 11 by norm_num), sum_support hr.V_zero (show 3 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  have t2 := hr.L_nonneg 4
  have t3 := hr.bm 1 2
  have t4 := hr.safeBM 1 3
  have t5 := hr.safeBM 2 2
  have t6 := hr.word2 2 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 3 1
  have t8 := hr.word2 3 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem extA11_4_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 4 4) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 11 by norm_num), sum_support hr.V_zero (show 4 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.contain 1
  have t2 := hr.contain 2
  have t3 := hr.word2 3 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.wordk 4 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.wordk 4 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extA11_I4 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 11 d L V 4 R) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 4 := hr.hRI
  have hRm : R < 10 := hr.hRm
  interval_cases R
  exacts [extA11_4_0 hr, extA11_4_1 hr, extA11_4_2 hr, extA11_4_3 hr, extA11_4_4 hr]

theorem extA11_5_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 5 0) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 11 by norm_num), sum_support hr.V_zero (show 0 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL6 := hr.L_zero 6 (by norm_num)
  have t0 := hr.bm 1 4
  have t1 := hr.bm 3 3
  have t2 := hr.word2 0 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.cut 0 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3
  linarith

theorem extA11_5_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 5 1) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 11 by norm_num), sum_support hr.V_zero (show 1 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.L_nonneg 5
  have t2 := hr.bm 1 4
  have t3 := hr.bm 2 2
  have t4 := hr.safeBM 0 2
  have t5 := hr.word2 0 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 1 1
  have t7 := hr.word2 1 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.cut 1 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem extA11_5_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 5 2) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 11 by norm_num), sum_support hr.V_zero (show 2 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.L_nonneg 5
  have t2 := hr.safeBM 0 1
  have t3 := hr.safeBM 0 2
  have t4 := hr.safeBM 0 3
  have t5 := hr.word2 0 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 1 1
  have t7 := hr.safeBM 1 2
  have t8 := hr.word2 2 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 2 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extA11_5_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 5 3) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 11 by norm_num), sum_support hr.V_zero (show 3 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.L_nonneg 5
  have t2 := hr.bm 2 2
  have t3 := hr.safeBM 0 4
  have t4 := hr.safeBM 1 3
  have t5 := hr.word2 1 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 2 2
  have t7 := hr.word2 2 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 2 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 3 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extA11_5_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 5 4) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 11 by norm_num), sum_support hr.V_zero (show 4 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.contain 2
  have t2 := hr.word2 1 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.safeBM 3 2
  have t4 := hr.wordk 3 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 4 1
  have t6 := hr.word2 4 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.wordk 4 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extA11_5_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 5 5) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 11 by norm_num), sum_support hr.V_zero (show 5 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.contain 3
  have t5 := hr.contain 4
  have t6 := hr.word2 2 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 3 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 4 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 4 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 5 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.cut 5 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extA11_I5 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 11 d L V 5 R) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 5 := hr.hRI
  have hRm : R < 10 := hr.hRm
  interval_cases R
  exacts [extA11_5_0 hr, extA11_5_1 hr, extA11_5_2 hr, extA11_5_3 hr, extA11_5_4 hr, extA11_5_5 hr]

theorem extA11_6_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 6 0) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 11 by norm_num), sum_support hr.V_zero (show 0 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL7 := hr.L_zero 7 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.V_nonneg 0
  have t2 := hr.bm 1 3
  have t3 := hr.bm 3 3
  have t4 := hr.bm 3 4
  have t5 := hr.word2 0 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 0 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.cut 0 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.cut 0 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem extA11_6_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 6 1) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 11 by norm_num), sum_support hr.V_zero (show 1 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL7 := hr.L_zero 7 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.bm 1 2
  have t2 := hr.bm 2 5
  have t3 := hr.safeBM 0 2
  have t4 := hr.word2 0 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 0 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.wordk 0 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 1 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 1 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.wordk 1 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extA11_6_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 6 2) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 11 by norm_num), sum_support hr.V_zero (show 2 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.safeBM 0 3
  have t2 := hr.word2 0 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.safeBM 1 2
  have t4 := hr.word2 1 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 2 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 2 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extA11_6_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 6 3) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 11 by norm_num), sum_support hr.V_zero (show 3 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.safeBM 0 4
  have t3 := hr.word2 0 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.safeBM 1 3
  have t5 := hr.word2 1 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 2 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 3 1
  have t8 := hr.word2 3 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem extA11_6_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 6 4) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 11 by norm_num), sum_support hr.V_zero (show 4 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.L_nonneg 6
  have t3 := hr.safeBM 1 4
  have t4 := hr.word2 1 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 1 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 2 3
  have t7 := hr.word2 2 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 3 1 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 3 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 3 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extA11_6_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 6 5) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 11 by norm_num), sum_support hr.V_zero (show 5 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.L_nonneg 6
  have t4 := hr.word2 2 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 3 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extA11_6_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 6 6) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 11 by norm_num), sum_support hr.V_zero (show 6 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.contain 3
  have t5 := hr.word2 1 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 4 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 4 3 (by norm_num) (by norm_num)
  have t9 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 6 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extA11_I6 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 11 d L V 6 R) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 6 := hr.hRI
  have hRm : R < 10 := hr.hRm
  interval_cases R
  exacts [extA11_6_0 hr, extA11_6_1 hr, extA11_6_2 hr, extA11_6_3 hr, extA11_6_4 hr, extA11_6_5 hr, extA11_6_6 hr]

theorem extA11_7_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 7 0) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 11 by norm_num), sum_support hr.V_zero (show 0 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL8 := hr.L_zero 8 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.V_nonneg 0
  have t2 := hr.bm 1 7
  have t3 := hr.bm 2 6
  have t4 := hr.bm 3 5
  have t5 := hr.bm 4 4
  have t6 := hr.word2 0 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 0 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 0 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.cut 0 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extA11_7_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 7 1) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 11 by norm_num), sum_support hr.V_zero (show 1 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL8 := hr.L_zero 8 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.bm 2 6
  have t2 := hr.bm 4 4
  have t3 := hr.word2 0 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 0 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 1 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 1 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extA11_7_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 7 2) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 11 by norm_num), sum_support hr.V_zero (show 2 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.word2 0 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.word2 1 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 2 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extA11_7_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 7 3) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 11 by norm_num), sum_support hr.V_zero (show 3 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.dense
  have t3 := hr.safeBM 0 4
  have t4 := hr.word2 0 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 1 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 2 2
  have t7 := hr.word2 2 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem extA11_7_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 7 4) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 11 by norm_num), sum_support hr.V_zero (show 4 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.contain 1
  have t4 := hr.L_nonneg 7
  have t5 := hr.word2 1 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 1 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 2 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 2 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 4 3 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extA11_7_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 7 5) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 11 by norm_num), sum_support hr.V_zero (show 5 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.word2 2 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 2 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 4 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.cut 4 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extA11_7_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 7 6) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 11 by norm_num), sum_support hr.V_zero (show 6 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 4 3 (by norm_num) (by norm_num)
  have t7 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 6 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extA11_7_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 7 7) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 11 by norm_num), sum_support hr.V_zero (show 7 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.dense
  have t5 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 6 2 (by norm_num) (by norm_num)
  have t10 := hr.pair 7 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA11_I7 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 11 d L V 7 R) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 7 := hr.hRI
  have hRm : R < 10 := hr.hRm
  interval_cases R
  exacts [extA11_7_0 hr, extA11_7_1 hr, extA11_7_2 hr, extA11_7_3 hr, extA11_7_4 hr, extA11_7_5 hr, extA11_7_6 hr, extA11_7_7 hr]

theorem extA11_8_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 8 0) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 11 by norm_num), sum_support hr.V_zero (show 0 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL9 := hr.L_zero 9 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.V_nonneg 0
  have t2 := hr.bm 1 8
  have t3 := hr.bm 2 7
  have t4 := hr.bm 3 6
  have t5 := hr.bm 4 5
  have t6 := hr.word2 0 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 0 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 0 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 0 5 (by norm_num) (by norm_num)
  have t10 := hr.cut 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA11_8_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 8 1) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 11 by norm_num), sum_support hr.V_zero (show 1 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL9 := hr.L_zero 9 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.bm 2 7
  have t3 := hr.bm 3 6
  have t4 := hr.bm 4 5
  have t5 := hr.word2 0 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 0 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 0 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 0 5 (by norm_num) (by norm_num)
  have t9 := hr.word2 1 1 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 1 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA11_8_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 8 2) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 11 by norm_num), sum_support hr.V_zero (show 2 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL9 := hr.L_zero 9 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.dense
  have t3 := hr.bm 2 7
  have t4 := hr.word2 0 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 0 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 0 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 1 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 1 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 2 4 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA11_8_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 8 3) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 11 by norm_num), sum_support hr.V_zero (show 3 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.dense
  have t3 := hr.safeBM 0 4
  have t4 := hr.word2 0 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 1 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 2 4 (by norm_num) (by norm_num)
  have t8 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem extA11_8_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 8 4) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 11 by norm_num), sum_support hr.V_zero (show 4 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.word2 1 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 4 3 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extA11_8_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 8 5) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 11 by norm_num), sum_support hr.V_zero (show 5 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Vmon 0
  have t2 := hr.Lmon 1
  have t3 := hr.contain 0
  have t4 := hr.word2 1 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 2 4 (by norm_num) (by norm_num)
  have t7 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 4 3 (by norm_num) (by norm_num)
  have t10 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 5 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extA11_8_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 8 6) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 11 by norm_num), sum_support hr.V_zero (show 6 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.dense
  have t4 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 4 3 (by norm_num) (by norm_num)
  have t8 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 6 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA11_8_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 8 7) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 11 by norm_num), sum_support hr.V_zero (show 7 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.dense
  have t4 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 6 2 (by norm_num) (by norm_num)
  have t10 := hr.pair 7 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA11_8_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 8 8) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 11 by norm_num), sum_support hr.V_zero (show 8 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.contain 1
  have t2 := hr.dense
  have t3 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 7 3 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 8 2 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 8 1 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA11_I8 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 11 d L V 8 R) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 8 := hr.hRI
  have hRm : R < 10 := hr.hRm
  interval_cases R
  exacts [extA11_8_0 hr, extA11_8_1 hr, extA11_8_2 hr, extA11_8_3 hr, extA11_8_4 hr, extA11_8_5 hr, extA11_8_6 hr, extA11_8_7 hr, extA11_8_8 hr]

theorem extA11_9_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 9 0) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 11 by norm_num), sum_support hr.V_zero (show 0 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have t0 := hr.Lmon 5
  have t1 := hr.bm 2 8
  have t2 := hr.bm 3 7
  have t3 := hr.bm 4 6
  have t4 := hr.word2 0 1 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.half 0 5 (by norm_num) (by norm_num)
  have t6 := hr.cut 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extA11_9_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 9 1) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 11 by norm_num), sum_support hr.V_zero (show 1 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.bm 2 8
  have t2 := hr.bm 3 7
  have t3 := hr.word2 0 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.half 0 5 (by norm_num) (by norm_num)
  have t5 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extA11_9_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 9 2) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 11 by norm_num), sum_support hr.V_zero (show 2 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 5
  have t3 := hr.word2 0 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.half 0 5 (by norm_num) (by norm_num)
  have t5 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 2 4 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extA11_9_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 9 3) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 11 by norm_num), sum_support hr.V_zero (show 3 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.word2 0 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.half 0 5 (by norm_num) (by norm_num)
  have t5 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extA11_9_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 9 4) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 11 by norm_num), sum_support hr.V_zero (show 4 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.dense
  have t4 := hr.word2 0 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 2 4 (by norm_num) (by norm_num)
  have t8 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 4 3 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA11_9_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 9 5) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 11 by norm_num), sum_support hr.V_zero (show 5 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.dense
  have t4 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 2 4 (by norm_num) (by norm_num)
  have t7 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 4 3 (by norm_num) (by norm_num)
  have t10 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA11_9_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 9 6) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 11 by norm_num), sum_support hr.V_zero (show 6 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.dense
  have t3 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 4 3 (by norm_num) (by norm_num)
  have t8 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 6 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA11_9_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 9 7) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 11 by norm_num), sum_support hr.V_zero (show 7 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.dense
  have t3 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 6 2 (by norm_num) (by norm_num)
  have t10 := hr.pair 7 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA11_9_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 9 8) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 11 by norm_num), sum_support hr.V_zero (show 8 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.dense
  have t2 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 7 3 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 8 2 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 8 1 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA11_9_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 9 9) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 11 by norm_num), sum_support hr.V_zero (show 9 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.dense
  have t2 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 7 3 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 8 2 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 9 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA11_I9 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 11 d L V 9 R) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 9 := hr.hRI
  have hRm : R < 10 := hr.hRm
  interval_cases R
  exacts [extA11_9_0 hr, extA11_9_1 hr, extA11_9_2 hr, extA11_9_3 hr, extA11_9_4 hr, extA11_9_5 hr, extA11_9_6 hr, extA11_9_7 hr, extA11_9_8 hr, extA11_9_9 hr]

theorem extA11_10_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 10 0) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 11 by norm_num), sum_support hr.V_zero (show 0 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 5
  have t4 := hr.Lmon 6
  have t5 := hr.Lmon 7
  have t6 := hr.Lmon 8
  have t7 := hr.V_nonneg 0
  have t8 := hr.pair 0 10 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 0 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 0 5 (by norm_num) (by norm_num)
  have t11 := hr.cut 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extA11_10_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 10 1) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 11 by norm_num), sum_support hr.V_zero (show 1 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 5
  have t3 := hr.Lmon 6
  have t4 := hr.Lmon 7
  have t5 := hr.V_nonneg 0
  have t6 := hr.pair 0 10 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 0 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 0 5 (by norm_num) (by norm_num)
  have t9 := hr.cut 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.cut 1 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extA11_10_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 10 2) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 11 by norm_num), sum_support hr.V_zero (show 2 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 5
  have t3 := hr.Lmon 6
  have t4 := hr.pair 0 10 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.half 0 5 (by norm_num) (by norm_num)
  have t6 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.cut 1 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 2 4 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extA11_10_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 10 3) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 11 by norm_num), sum_support hr.V_zero (show 3 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 5
  have t4 := hr.pair 0 10 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.half 0 5 (by norm_num) (by norm_num)
  have t6 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 2 4 (by norm_num) (by norm_num)
  have t9 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extA11_10_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 10 4) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 11 by norm_num), sum_support hr.V_zero (show 4 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.dense
  have t3 := hr.pair 0 10 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.half 0 5 (by norm_num) (by norm_num)
  have t5 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 2 4 (by norm_num) (by norm_num)
  have t8 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 4 3 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA11_10_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 10 5) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 11 by norm_num), sum_support hr.V_zero (show 5 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.dense
  have t3 := hr.pair 0 10 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 2 4 (by norm_num) (by norm_num)
  have t7 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 4 3 (by norm_num) (by norm_num)
  have t10 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA11_10_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 10 6) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 11 by norm_num), sum_support hr.V_zero (show 6 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.pair 0 10 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 4 3 (by norm_num) (by norm_num)
  have t8 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 6 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA11_10_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 10 7) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 11 by norm_num), sum_support hr.V_zero (show 7 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.pair 0 10 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 6 2 (by norm_num) (by norm_num)
  have t10 := hr.pair 7 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA11_10_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 10 8) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 11 by norm_num), sum_support hr.V_zero (show 8 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.dense
  have t1 := hr.pair 0 10 (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 7 3 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 8 2 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 8 1 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA11_10_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 11 d L V 10 9) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 11 by norm_num), sum_support hr.V_zero (show 9 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.dense
  have t1 := hr.pair 0 10 (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 7 3 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 8 2 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 9 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA11_I10 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 11 d L V 10 R) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 10 := hr.hRI
  have hRm : R < 10 := hr.hRm
  interval_cases R
  exacts [extA11_10_0 hr, extA11_10_1 hr, extA11_10_2 hr, extA11_10_3 hr, extA11_10_4 hr, extA11_10_5 hr, extA11_10_6 hr, extA11_10_7 hr, extA11_10_8 hr, extA11_10_9 hr]

end Leanify.Extension
end

section
-- from `Leanify.Extension.Data.A11`
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

namespace Leanify.Extension

theorem extArithA_11 : ExtArithA 11 := by
  intro d L V I R hr
  have hI : I ≤ 10 := by have := hr.hI; omega
  interval_cases I
  exacts [extA11_I0 hr, extA11_I1 hr, extA11_I2 hr, extA11_I3 hr, extA11_I4 hr, extA11_I5 hr, extA11_I6 hr, extA11_I7 hr, extA11_I8 hr, extA11_I9 hr, extA11_I10 hr]

end Leanify.Extension
end

section
-- from `Leanify.Extension.Data.A13_0`
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

namespace Leanify.Extension

theorem extA13_0_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 0 0) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 0 < 13 by norm_num), sum_support hr.V_zero (show 0 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  norm_num at t0 t1
  linarith

theorem extA13_I0 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 13 d L V 0 R) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 0 := hr.hRI
  have hRm : R < 12 := hr.hRm
  interval_cases R
  exacts [extA13_0_0 hr]

theorem extA13_1_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 1 0) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 1 < 13 by norm_num), sum_support hr.V_zero (show 0 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 1
  norm_num at t0 t1
  linarith

theorem extA13_1_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 1 1) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 1 < 13 by norm_num), sum_support hr.V_zero (show 1 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL2 := hr.L_zero 2 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  have t2 := hr.contain 1
  have t3 := hr.bm 1 1
  norm_num at t0 t1 t2 t3
  linarith

theorem extA13_I1 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 13 d L V 1 R) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 1 := hr.hRI
  have hRm : R < 12 := hr.hRm
  interval_cases R
  exacts [extA13_1_0 hr, extA13_1_1 hr]

theorem extA13_2_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 2 0) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 13 by norm_num), sum_support hr.V_zero (show 0 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL4 := hr.L_zero 4 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 2
  have t2 := hr.safeBM 0 1
  norm_num at t0 t1 t2
  linarith

theorem extA13_2_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 2 1) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 13 by norm_num), sum_support hr.V_zero (show 1 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 2
  have t2 := hr.safeBM 1 1
  norm_num at t0 t1 t2
  linarith

theorem extA13_2_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 2 2) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 13 by norm_num), sum_support hr.V_zero (show 2 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.contain 2
  have t2 := hr.safeBM 0 1
  have t3 := hr.safeBM 1 2
  norm_num at t0 t1 t2 t3
  linarith

theorem extA13_I2 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 13 d L V 2 R) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 2 := hr.hRI
  have hRm : R < 12 := hr.hRm
  interval_cases R
  exacts [extA13_2_0 hr, extA13_2_1 hr, extA13_2_2 hr]

theorem extA13_3_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 3 0) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 13 by norm_num), sum_support hr.V_zero (show 0 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL4 := hr.L_zero 4 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 3
  have t2 := hr.bm 2 2
  have t3 := hr.safeBM 0 1
  have t4 := hr.wordk 0 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extA13_3_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 3 1) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 13 by norm_num), sum_support hr.V_zero (show 1 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL4 := hr.L_zero 4 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 2
  have t2 := hr.safeBM 0 2
  have t3 := hr.wordk 0 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extA13_3_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 3 2) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 13 by norm_num), sum_support hr.V_zero (show 2 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 3
  have t2 := hr.safeBM 1 2
  have t3 := hr.safeBM 2 1
  norm_num at t0 t1 t2 t3
  linarith

theorem extA13_3_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 3 3) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 13 by norm_num), sum_support hr.V_zero (show 3 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.contain 2
  have t3 := hr.contain 3
  have t4 := hr.safeBM 1 1
  have t5 := hr.safeBM 2 2
  have t6 := hr.wordk 3 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extA13_I3 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 13 d L V 3 R) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 3 := hr.hRI
  have hRm : R < 12 := hr.hRm
  interval_cases R
  exacts [extA13_3_0 hr, extA13_3_1 hr, extA13_3_2 hr, extA13_3_3 hr]

theorem extA13_4_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 4 0) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 13 by norm_num), sum_support hr.V_zero (show 0 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL5 := hr.L_zero 5 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 4
  have t2 := hr.bm 2 3
  have t3 := hr.safeBM 0 1
  have t4 := hr.wordk 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extA13_4_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 4 1) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 13 by norm_num), sum_support hr.V_zero (show 1 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 2
  have t2 := hr.safeBM 0 2
  have t3 := hr.wordk 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.wordk 0 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extA13_4_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 4 2) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 13 by norm_num), sum_support hr.V_zero (show 2 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 3
  have t2 := hr.wordk 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.wordk 0 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.safeBM 1 2
  have t5 := hr.safeBM 2 1
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extA13_4_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 4 3) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 13 by norm_num), sum_support hr.V_zero (show 3 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.L_nonneg 4
  have t1 := hr.wordk 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.safeBM 1 3
  have t3 := hr.safeBM 2 2
  have t4 := hr.safeBM 3 1
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extA13_4_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 4 4) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 13 by norm_num), sum_support hr.V_zero (show 4 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.contain 2
  have t2 := hr.contain 3
  have t3 := hr.contain 4
  have t4 := hr.bm 2 2
  have t5 := hr.wordk 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 1 1
  have t7 := hr.wordk 3 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 4 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.cut 4 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extA13_I4 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 13 d L V 4 R) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 4 := hr.hRI
  have hRm : R < 12 := hr.hRm
  interval_cases R
  exacts [extA13_4_0 hr, extA13_4_1 hr, extA13_4_2 hr, extA13_4_3 hr, extA13_4_4 hr]

theorem extA13_5_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 5 0) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 13 by norm_num), sum_support hr.V_zero (show 0 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL6 := hr.L_zero 6 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.Lmon 4
  have t1 := hr.boxL 0
  have t2 := hr.bm 1 5
  have t3 := hr.bm 2 2
  have t4 := hr.safeBM 0 1
  have t5 := hr.wordk 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.wordk 0 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extA13_5_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 5 1) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 13 by norm_num), sum_support hr.V_zero (show 1 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL6 := hr.L_zero 6 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.Lmon 4
  have t1 := hr.bm 2 2
  have t2 := hr.bm 3 3
  have t3 := hr.wordk 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.wordk 0 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extA13_5_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 5 2) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 13 by norm_num), sum_support hr.V_zero (show 2 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.bm 1 3
  have t1 := hr.safeBM 0 3
  have t2 := hr.wordk 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.safeBM 1 2
  have t4 := hr.safeBM 2 1
  have t5 := hr.word2 2 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extA13_5_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 5 3) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 13 by norm_num), sum_support hr.V_zero (show 3 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.L_nonneg 5
  have t3 := hr.bm 2 2
  have t4 := hr.wordk 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 1
  have t6 := hr.safeBM 1 3
  have t7 := hr.word2 2 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 3 1
  have t9 := hr.word2 3 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.cut 3 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA13_5_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 5 4) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 13 by norm_num), sum_support hr.V_zero (show 4 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.L_nonneg 5
  have t2 := hr.bm 1 3
  have t3 := hr.bm 1 4
  have t4 := hr.wordk 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 1
  have t6 := hr.safeBM 1 4
  have t7 := hr.word2 2 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 3 2
  have t9 := hr.safeBM 4 1
  have t10 := hr.word2 4 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA13_5_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 5 5) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 13 by norm_num), sum_support hr.V_zero (show 5 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.contain 1
  have t2 := hr.contain 2
  have t3 := hr.bm 1 3
  have t4 := hr.bm 1 4
  have t5 := hr.word2 3 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 4 2
  have t7 := hr.word2 5 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extA13_I5 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 13 d L V 5 R) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 5 := hr.hRI
  have hRm : R < 12 := hr.hRm
  interval_cases R
  exacts [extA13_5_0 hr, extA13_5_1 hr, extA13_5_2 hr, extA13_5_3 hr, extA13_5_4 hr, extA13_5_5 hr]

theorem extA13_6_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 6 0) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 13 by norm_num), sum_support hr.V_zero (show 0 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.bm 1 5
  have t1 := hr.bm 2 2
  have t2 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.cut 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.cut 0 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extA13_6_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 6 1) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 13 by norm_num), sum_support hr.V_zero (show 1 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.L_nonneg 6
  have t2 := hr.bm 2 2
  have t3 := hr.bm 3 3
  have t4 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.wordk 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extA13_6_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 6 2) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 13 by norm_num), sum_support hr.V_zero (show 2 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.L_nonneg 6
  have t3 := hr.bm 3 3
  have t4 := hr.safeBM 0 3
  have t5 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 2 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.cut 2 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem extA13_6_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 6 3) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 13 by norm_num), sum_support hr.V_zero (show 3 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.L_nonneg 6
  have t3 := hr.safeBM 0 4
  have t4 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.wordk 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 2 2
  have t8 := hr.word2 3 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem extA13_6_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 6 4) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 13 by norm_num), sum_support hr.V_zero (show 4 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.L_nonneg 6
  have t2 := hr.bm 1 1
  have t3 := hr.safeBM 0 5
  have t4 := hr.safeBM 1 4
  have t5 := hr.word2 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 2 3
  have t7 := hr.word2 2 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 3 2
  have t9 := hr.word2 3 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 3 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 4 1
  have t12 := hr.word2 4 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_6_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 6 5) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 13 by norm_num), sum_support hr.V_zero (show 5 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.contain 2
  have t2 := hr.L_nonneg 6
  have t3 := hr.safeBM 1 4
  have t4 := hr.word2 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 2 2
  have t6 := hr.word2 3 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 3 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 4 2
  have t9 := hr.safeBM 5 1
  have t10 := hr.word2 5 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA13_6_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 6 6) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 13 by norm_num), sum_support hr.V_zero (show 6 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.contain 3
  have t5 := hr.contain 4
  have t6 := hr.contain 6
  have t7 := hr.word2 2 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 4 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 5 1 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 6 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 6 3 (by norm_num) (by norm_num)
  have t13 := hr.cut 6 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extA13_I6 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 13 d L V 6 R) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 6 := hr.hRI
  have hRm : R < 12 := hr.hRm
  interval_cases R
  exacts [extA13_6_0 hr, extA13_6_1 hr, extA13_6_2 hr, extA13_6_3 hr, extA13_6_4 hr, extA13_6_5 hr, extA13_6_6 hr]

theorem extA13_7_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 7 0) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 13 by norm_num), sum_support hr.V_zero (show 0 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.V_nonneg 0
  have t2 := hr.L_nonneg 7
  have t3 := hr.bm 1 1
  have t4 := hr.bm 1 4
  have t5 := hr.bm 2 2
  have t6 := hr.word2 0 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.cut 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.cut 0 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extA13_7_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 7 1) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 13 by norm_num), sum_support hr.V_zero (show 1 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.L_nonneg 7
  have t2 := hr.bm 2 2
  have t3 := hr.bm 2 3
  have t4 := hr.word2 0 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.cut 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.cut 0 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 1 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extA13_7_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 7 2) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 13 by norm_num), sum_support hr.V_zero (show 2 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.L_nonneg 7
  have t3 := hr.safeBM 0 3
  have t4 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 2
  have t6 := hr.word2 1 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 2 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 2 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 2 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.cut 2 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extA13_7_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 7 3) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 13 by norm_num), sum_support hr.V_zero (show 3 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.dense
  have t3 := hr.safeBM 0 4
  have t4 := hr.word2 0 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 1 3
  have t7 := hr.word2 1 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 2 2
  have t9 := hr.safeBM 3 1
  have t10 := hr.word2 3 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 3 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extA13_7_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 7 4) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 13 by norm_num), sum_support hr.V_zero (show 4 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.safeBM 1 4
  have t3 := hr.word2 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 2 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 2 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 3 2
  have t7 := hr.word2 4 1 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 4 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem extA13_7_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 7 5) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 13 by norm_num), sum_support hr.V_zero (show 5 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.L_nonneg 7
  have t3 := hr.safeBM 1 5
  have t4 := hr.word2 1 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 2 4
  have t6 := hr.word2 2 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 2 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 2 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 3 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 3 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 4 2
  have t12 := hr.word2 4 1 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extA13_7_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 7 6) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 13 by norm_num), sum_support hr.V_zero (show 6 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.contain 3
  have t5 := hr.L_nonneg 7
  have t6 := hr.word2 2 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 4 1 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 4 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 6 3 (by norm_num) (by norm_num)
  have t12 := hr.cut 6 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_7_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 7 7) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 13 by norm_num), sum_support hr.V_zero (show 7 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.contain 3
  have t5 := hr.contain 4
  have t6 := hr.L_nonneg 7
  have t7 := hr.word2 4 1 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 4 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 6 3 (by norm_num) (by norm_num)
  have t12 := hr.cut 6 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extA13_I7 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 13 d L V 7 R) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 7 := hr.hRI
  have hRm : R < 12 := hr.hRm
  interval_cases R
  exacts [extA13_7_0 hr, extA13_7_1 hr, extA13_7_2 hr, extA13_7_3 hr, extA13_7_4 hr, extA13_7_5 hr, extA13_7_6 hr, extA13_7_7 hr]

theorem extA13_8_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 8 0) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 13 by norm_num), sum_support hr.V_zero (show 0 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL9 := hr.L_zero 9 (by norm_num)
  have zL10 := hr.L_zero 10 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.V_nonneg 0
  have t2 := hr.bm 1 8
  have t3 := hr.bm 2 2
  have t4 := hr.bm 2 8
  have t5 := hr.word2 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 0 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.cut 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.cut 0 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extA13_8_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 8 1) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 13 by norm_num), sum_support hr.V_zero (show 1 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL9 := hr.L_zero 9 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.V_nonneg 1
  have t3 := hr.bm 2 2
  have t4 := hr.bm 2 7
  have t5 := hr.bm 3 6
  have t6 := hr.word2 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 0 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.cut 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 1 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extA13_8_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 8 2) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 13 by norm_num), sum_support hr.V_zero (show 2 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.word2 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 1 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 1 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 2 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 2 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extA13_8_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 8 3) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 13 by norm_num), sum_support hr.V_zero (show 3 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.safeBM 0 4
  have t3 := hr.word2 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 0 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 1 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 2 2
  have t8 := hr.word2 2 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 3 1
  have t10 := hr.word2 3 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 3 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 3 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_8_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 8 4) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 13 by norm_num), sum_support hr.V_zero (show 4 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.dense
  have t3 := hr.safeBM 0 5
  have t4 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 4
  have t6 := hr.word2 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 2 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 3 2
  have t9 := hr.word2 3 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA13_8_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 8 5) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 13 by norm_num), sum_support hr.V_zero (show 5 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.contain 1
  have t4 := hr.L_nonneg 8
  have t5 := hr.word2 1 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 2 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 2 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 2 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 3 3
  have t10 := hr.word2 3 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 3 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extA13_8_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 8 6) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 13 by norm_num), sum_support hr.V_zero (show 6 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.word2 3 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 6 3 (by norm_num) (by norm_num)
  have t9 := hr.cut 6 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extA13_8_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 8 7) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 13 by norm_num), sum_support hr.V_zero (show 7 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.contain 1
  have t4 := hr.contain 2
  have t5 := hr.contain 3
  have t6 := hr.word2 2 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 4 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 6 3 (by norm_num) (by norm_num)
  have t12 := hr.cut 6 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extA13_8_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 8 8) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 13 by norm_num), sum_support hr.V_zero (show 8 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.contain 3
  have t5 := hr.dense
  have t6 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 6 3 (by norm_num) (by norm_num)
  have t10 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 8 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_I8 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 13 d L V 8 R) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 8 := hr.hRI
  have hRm : R < 12 := hr.hRm
  interval_cases R
  exacts [extA13_8_0 hr, extA13_8_1 hr, extA13_8_2 hr, extA13_8_3 hr, extA13_8_4 hr, extA13_8_5 hr, extA13_8_6 hr, extA13_8_7 hr, extA13_8_8 hr]

theorem extA13_9_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 9 0) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 13 by norm_num), sum_support hr.V_zero (show 0 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.V_nonneg 0
  have t2 := hr.bm 1 9
  have t3 := hr.bm 2 8
  have t4 := hr.bm 3 7
  have t5 := hr.bm 5 5
  have t6 := hr.word2 0 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 0 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 0 6 (by norm_num) (by norm_num)
  have t10 := hr.cut 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA13_9_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 9 1) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 13 by norm_num), sum_support hr.V_zero (show 1 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 6
  have t2 := hr.bm 2 8
  have t3 := hr.bm 5 5
  have t4 := hr.word2 0 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 0 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 0 6 (by norm_num) (by norm_num)
  have t7 := hr.cut 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 1 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 1 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 1 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA13_9_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 9 2) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 13 by norm_num), sum_support hr.V_zero (show 2 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.bm 1 9
  have t3 := hr.bm 2 8
  have t4 := hr.bm 3 7
  have t5 := hr.word2 0 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 1 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 1 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 1 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 2 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 2 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 2 5 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_9_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 9 3) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 13 by norm_num), sum_support hr.V_zero (show 3 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.dense
  have t3 := hr.word2 0 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 1 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 2 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extA13_9_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 9 4) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 13 by norm_num), sum_support hr.V_zero (show 4 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.dense
  have t3 := hr.safeBM 0 5
  have t4 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 4
  have t6 := hr.word2 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 2 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 4 4 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA13_9_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 9 5) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 13 by norm_num), sum_support hr.V_zero (show 5 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.contain 0
  have t4 := hr.contain 1
  have t5 := hr.word2 1 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 2 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 2 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 4 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 4 4 (by norm_num) (by norm_num)
  have t13 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extA13_9_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 9 6) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 13 by norm_num), sum_support hr.V_zero (show 6 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.contain 1
  have t4 := hr.contain 2
  have t5 := hr.word2 2 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 2 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 4 4 (by norm_num) (by norm_num)
  have t10 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 6 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.half 6 3 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extA13_9_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 9 7) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 13 by norm_num), sum_support hr.V_zero (show 7 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.contain 1
  have t4 := hr.contain 2
  have t5 := hr.word2 2 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 4 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 4 4 (by norm_num) (by norm_num)
  have t10 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 6 3 (by norm_num) (by norm_num)
  have t13 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extA13_9_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 9 8) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 13 by norm_num), sum_support hr.V_zero (show 8 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.dense
  have t5 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 6 3 (by norm_num) (by norm_num)
  have t10 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 8 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_9_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 9 9) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 13 by norm_num), sum_support hr.V_zero (show 9 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.dense
  have t5 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 8 2 (by norm_num) (by norm_num)
  have t12 := hr.pair 9 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_I9 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 13 d L V 9 R) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 9 := hr.hRI
  have hRm : R < 12 := hr.hRm
  interval_cases R
  exacts [extA13_9_0 hr, extA13_9_1 hr, extA13_9_2 hr, extA13_9_3 hr, extA13_9_4 hr, extA13_9_5 hr, extA13_9_6 hr, extA13_9_7 hr, extA13_9_8 hr, extA13_9_9 hr]

theorem extA13_10_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 10 0) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 13 by norm_num), sum_support hr.V_zero (show 0 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL11 := hr.L_zero 11 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 4
  have t2 := hr.Lmon 6
  have t3 := hr.Lmon 7
  have t4 := hr.V_nonneg 0
  have t5 := hr.bm 1 10
  have t6 := hr.bm 2 9
  have t7 := hr.bm 3 8
  have t8 := hr.word2 0 2 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 0 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 0 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 0 6 (by norm_num) (by norm_num)
  have t12 := hr.cut 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_10_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 10 1) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 13 by norm_num), sum_support hr.V_zero (show 1 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL11 := hr.L_zero 11 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.bm 1 10
  have t3 := hr.bm 2 9
  have t4 := hr.bm 3 8
  have t5 := hr.bm 4 7
  have t6 := hr.word2 0 2 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 0 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 0 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 0 6 (by norm_num) (by norm_num)
  have t11 := hr.cut 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 1 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extA13_10_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 10 2) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 13 by norm_num), sum_support hr.V_zero (show 2 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL11 := hr.L_zero 11 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 5
  have t3 := hr.Lmon 6
  have t4 := hr.dense
  have t5 := hr.bm 4 7
  have t6 := hr.word2 0 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 1 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 1 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 2 5 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extA13_10_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 10 3) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 13 by norm_num), sum_support hr.V_zero (show 3 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL11 := hr.L_zero 11 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.dense
  have t4 := hr.bm 4 7
  have t5 := hr.word2 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 0 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 1 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 1 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 2 5 (by norm_num) (by norm_num)
  have t12 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_10_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 10 4) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 13 by norm_num), sum_support hr.V_zero (show 4 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.dense
  have t4 := hr.safeBM 0 5
  have t5 := hr.word2 0 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 1 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 4 4 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_10_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 10 5) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 13 by norm_num), sum_support hr.V_zero (show 5 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.contain 0
  have t4 := hr.word2 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 4 4 (by norm_num) (by norm_num)
  have t9 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extA13_10_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 10 6) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 13 by norm_num), sum_support hr.V_zero (show 6 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.contain 1
  have t4 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.half 2 5 (by norm_num) (by norm_num)
  have t6 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 4 4 (by norm_num) (by norm_num)
  have t9 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 6 3 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extA13_10_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 10 7) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 13 by norm_num), sum_support hr.V_zero (show 7 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.contain 1
  have t4 := hr.dense
  have t5 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 4 4 (by norm_num) (by norm_num)
  have t9 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 6 3 (by norm_num) (by norm_num)
  have t12 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_10_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 10 8) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 13 by norm_num), sum_support hr.V_zero (show 8 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.dense
  have t4 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 6 3 (by norm_num) (by norm_num)
  have t10 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 8 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_10_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 10 9) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 13 by norm_num), sum_support hr.V_zero (show 9 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.dense
  have t4 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 8 2 (by norm_num) (by norm_num)
  have t12 := hr.pair 9 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_10_10 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 10 10) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 13 by norm_num), sum_support hr.V_zero (show 10 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.contain 1
  have t2 := hr.dense
  have t3 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 9 3 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 10 2 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 10 1 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_I10 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 13 d L V 10 R) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 10 := hr.hRI
  have hRm : R < 12 := hr.hRm
  interval_cases R
  exacts [extA13_10_0 hr, extA13_10_1 hr, extA13_10_2 hr, extA13_10_3 hr, extA13_10_4 hr, extA13_10_5 hr, extA13_10_6 hr, extA13_10_7 hr, extA13_10_8 hr, extA13_10_9 hr, extA13_10_10 hr]

theorem extA13_11_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 11 0) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 13 by norm_num), sum_support hr.V_zero (show 0 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL12 := hr.L_zero 12 (by norm_num)
  have t0 := hr.Lmon 4
  have t1 := hr.Lmon 6
  have t2 := hr.Lmon 7
  have t3 := hr.bm 2 10
  have t4 := hr.bm 3 9
  have t5 := hr.bm 5 7
  have t6 := hr.word2 0 1 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 0 6 (by norm_num) (by norm_num)
  have t8 := hr.cut 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem extA13_11_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 11 1) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 13 by norm_num), sum_support hr.V_zero (show 1 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL12 := hr.L_zero 12 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 6
  have t2 := hr.Lmon 7
  have t3 := hr.bm 2 10
  have t4 := hr.bm 4 8
  have t5 := hr.bm 5 7
  have t6 := hr.word2 0 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 0 6 (by norm_num) (by norm_num)
  have t8 := hr.cut 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extA13_11_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 11 2) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 13 by norm_num), sum_support hr.V_zero (show 2 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL12 := hr.L_zero 12 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 6
  have t3 := hr.bm 3 9
  have t4 := hr.word2 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.half 0 6 (by norm_num) (by norm_num)
  have t6 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 2 5 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem extA13_11_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 11 3) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 13 by norm_num), sum_support hr.V_zero (show 3 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 6
  have t4 := hr.word2 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.half 0 6 (by norm_num) (by norm_num)
  have t6 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 2 5 (by norm_num) (by norm_num)
  have t9 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extA13_11_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 11 4) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 13 by norm_num), sum_support hr.V_zero (show 4 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.dense
  have t4 := hr.word2 0 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.half 0 6 (by norm_num) (by norm_num)
  have t6 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 4 4 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA13_11_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 11 5) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 13 by norm_num), sum_support hr.V_zero (show 5 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.contain 0
  have t4 := hr.dense
  have t5 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 2 5 (by norm_num) (by norm_num)
  have t9 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 4 4 (by norm_num) (by norm_num)
  have t12 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_11_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 11 6) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 13 by norm_num), sum_support hr.V_zero (show 6 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.dense
  have t4 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 2 5 (by norm_num) (by norm_num)
  have t7 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 4 4 (by norm_num) (by norm_num)
  have t10 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 6 3 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_11_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 11 7) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 13 by norm_num), sum_support hr.V_zero (show 7 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.dense
  have t4 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 4 4 (by norm_num) (by norm_num)
  have t9 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 6 3 (by norm_num) (by norm_num)
  have t12 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_11_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 11 8) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 13 by norm_num), sum_support hr.V_zero (show 8 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.dense
  have t3 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 6 3 (by norm_num) (by norm_num)
  have t10 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 8 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_11_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 11 9) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 13 by norm_num), sum_support hr.V_zero (show 9 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.dense
  have t3 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 8 2 (by norm_num) (by norm_num)
  have t12 := hr.pair 9 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_11_10 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 11 10) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 13 by norm_num), sum_support hr.V_zero (show 10 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.dense
  have t2 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 9 3 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 10 2 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 10 1 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_11_11 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 11 11) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 13 by norm_num), sum_support hr.V_zero (show 11 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.dense
  have t2 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 9 3 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 10 2 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 11 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_I11 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 13 d L V 11 R) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 11 := hr.hRI
  have hRm : R < 12 := hr.hRm
  interval_cases R
  exacts [extA13_11_0 hr, extA13_11_1 hr, extA13_11_2 hr, extA13_11_3 hr, extA13_11_4 hr, extA13_11_5 hr, extA13_11_6 hr, extA13_11_7 hr, extA13_11_8 hr, extA13_11_9 hr, extA13_11_10 hr, extA13_11_11 hr]

theorem extA13_12_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 12 0) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 13 by norm_num), sum_support hr.V_zero (show 0 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 4
  have t4 := hr.Lmon 6
  have t5 := hr.Lmon 7
  have t6 := hr.Lmon 8
  have t7 := hr.Lmon 9
  have t8 := hr.V_nonneg 0
  have t9 := hr.pair 0 12 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 0 1 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 0 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 0 6 (by norm_num) (by norm_num)
  have t13 := hr.cut 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extA13_12_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 12 1) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 13 by norm_num), sum_support hr.V_zero (show 1 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 4
  have t3 := hr.Lmon 6
  have t4 := hr.Lmon 7
  have t5 := hr.Lmon 8
  have t6 := hr.Lmon 9
  have t7 := hr.V_nonneg 1
  have t8 := hr.pair 0 12 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 0 6 (by norm_num) (by norm_num)
  have t10 := hr.cut 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 1 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_12_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 12 2) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 13 by norm_num), sum_support hr.V_zero (show 2 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 5
  have t4 := hr.Lmon 6
  have t5 := hr.Lmon 7
  have t6 := hr.Lmon 8
  have t7 := hr.V_nonneg 1
  have t8 := hr.pair 0 12 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.cut 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 1 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.half 2 5 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extA13_12_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 12 3) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 13 by norm_num), sum_support hr.V_zero (show 3 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 6
  have t4 := hr.Lmon 7
  have t5 := hr.pair 0 12 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 0 6 (by norm_num) (by norm_num)
  have t7 := hr.cut 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 2 5 (by norm_num) (by norm_num)
  have t11 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extA13_12_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 12 4) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 13 by norm_num), sum_support hr.V_zero (show 4 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 6
  have t4 := hr.dense
  have t5 := hr.pair 0 12 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 0 6 (by norm_num) (by norm_num)
  have t7 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 2 5 (by norm_num) (by norm_num)
  have t10 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 4 4 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_12_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 12 5) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 13 by norm_num), sum_support hr.V_zero (show 5 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 5
  have t4 := hr.dense
  have t5 := hr.pair 0 12 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 2 5 (by norm_num) (by norm_num)
  have t9 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 4 4 (by norm_num) (by norm_num)
  have t12 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_12_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 12 6) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 13 by norm_num), sum_support hr.V_zero (show 6 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.dense
  have t3 := hr.pair 0 12 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 2 5 (by norm_num) (by norm_num)
  have t7 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 4 4 (by norm_num) (by norm_num)
  have t10 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 6 3 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_12_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 12 7) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 13 by norm_num), sum_support hr.V_zero (show 7 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.dense
  have t3 := hr.pair 0 12 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 4 4 (by norm_num) (by norm_num)
  have t9 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 6 3 (by norm_num) (by norm_num)
  have t12 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_12_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 12 8) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 13 by norm_num), sum_support hr.V_zero (show 8 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.pair 0 12 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 6 3 (by norm_num) (by norm_num)
  have t10 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 8 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_12_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 12 9) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 13 by norm_num), sum_support hr.V_zero (show 9 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.pair 0 12 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 8 2 (by norm_num) (by norm_num)
  have t12 := hr.pair 9 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_12_10 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 12 10) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 13 by norm_num), sum_support hr.V_zero (show 10 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.dense
  have t1 := hr.pair 0 12 (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 9 3 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 10 2 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 10 1 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_12_11 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 13 d L V 12 11) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 13 by norm_num), sum_support hr.V_zero (show 11 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.dense
  have t1 := hr.pair 0 12 (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 9 3 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 10 2 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 11 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA13_I12 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 13 d L V 12 R) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 12 := hr.hRI
  have hRm : R < 12 := hr.hRm
  interval_cases R
  exacts [extA13_12_0 hr, extA13_12_1 hr, extA13_12_2 hr, extA13_12_3 hr, extA13_12_4 hr, extA13_12_5 hr, extA13_12_6 hr, extA13_12_7 hr, extA13_12_8 hr, extA13_12_9 hr, extA13_12_10 hr, extA13_12_11 hr]

end Leanify.Extension
end

section
-- from `Leanify.Extension.Data.A13`
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

namespace Leanify.Extension

theorem extArithA_13 : ExtArithA 13 := by
  intro d L V I R hr
  have hI : I ≤ 12 := by have := hr.hI; omega
  interval_cases I
  exacts [extA13_I0 hr, extA13_I1 hr, extA13_I2 hr, extA13_I3 hr, extA13_I4 hr, extA13_I5 hr, extA13_I6 hr, extA13_I7 hr, extA13_I8 hr, extA13_I9 hr, extA13_I10 hr, extA13_I11 hr, extA13_I12 hr]

end Leanify.Extension
end

section
-- from `Leanify.Extension.Data.B5_0`
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

namespace Leanify.Extension

theorem extB5_0_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 5 d L V 0 0) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 0 < 5 by norm_num), sum_support hr.V_zero (show 0 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  norm_num at t0 t1
  linarith

theorem extB5_I0 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 5 d L V 0 R) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 0 := hr.hRI
  have hRm : R < 4 := hr.hRm
  interval_cases R
  exacts [extB5_0_0 hr]

theorem extB5_1_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 5 d L V 1 0) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 1 < 5 by norm_num), sum_support hr.V_zero (show 0 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 1
  norm_num at t0 t1
  linarith

theorem extB5_1_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 5 d L V 1 1) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 1 < 5 by norm_num), sum_support hr.V_zero (show 1 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.contain 1
  have t3 := hr.wordk 1 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3
  linarith

theorem extB5_I1 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 5 d L V 1 R) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 1 := hr.hRI
  have hRm : R < 4 := hr.hRm
  interval_cases R
  exacts [extB5_1_0 hr, extB5_1_1 hr]

theorem extB5_2_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 5 d L V 2 0) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 5 by norm_num), sum_support hr.V_zero (show 0 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 1
  have t2 := hr.safeBM 0 1
  have t3 := hr.word2 0 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3
  linarith

theorem extB5_2_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 5 d L V 2 1) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 5 by norm_num), sum_support hr.V_zero (show 1 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.L_nonneg 2
  have t2 := hr.word2 0 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.word2 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3
  linarith

theorem extB5_2_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 5 d L V 2 2) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 5 by norm_num), sum_support hr.V_zero (show 2 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.contain 1
  have t2 := hr.word2 2 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.half 2 1 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3
  linarith

theorem extB5_I2 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 5 d L V 2 R) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 2 := hr.hRI
  have hRm : R < 4 := hr.hRm
  interval_cases R
  exacts [extB5_2_0 hr, extB5_2_1 hr, extB5_2_2 hr]

theorem extB5_3_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 5 d L V 3 0) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 5 by norm_num), sum_support hr.V_zero (show 0 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.word2 0 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t1 := hr.half 0 2 (by norm_num) (by norm_num)
  norm_num at t0 t1
  linarith

theorem extB5_3_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 5 d L V 3 1) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 5 by norm_num), sum_support hr.V_zero (show 1 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.word2 0 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.pair 1 3 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.cut 1 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3
  linarith

theorem extB5_3_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 5 d L V 3 2) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 5 by norm_num), sum_support hr.V_zero (show 2 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.pair 1 3 (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.pair 2 2 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.half 2 1 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3
  linarith

theorem extB5_3_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 5 d L V 3 3) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 5 by norm_num), sum_support hr.V_zero (show 3 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.dense
  have t2 := hr.pair 1 3 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 2 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extB5_I3 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 5 d L V 3 R) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 3 := hr.hRI
  have hRm : R < 4 := hr.hRm
  interval_cases R
  exacts [extB5_3_0 hr, extB5_3_1 hr, extB5_3_2 hr, extB5_3_3 hr]

theorem extB5_4_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 5 d L V 4 0) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 5 by norm_num), sum_support hr.V_zero (show 0 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 2
  have t2 := hr.V_nonneg 0
  have t3 := hr.pair 0 4 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 0 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.half 0 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extB5_4_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 5 d L V 4 1) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 5 by norm_num), sum_support hr.V_zero (show 1 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.pair 0 4 (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.half 0 2 (by norm_num) (by norm_num)
  have t3 := hr.pair 1 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3
  linarith

theorem extB5_4_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 5 d L V 4 2) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 5 by norm_num), sum_support hr.V_zero (show 2 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.dense
  have t1 := hr.pair 0 4 (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.pair 1 3 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 2 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.half 2 1 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extB5_4_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 5 d L V 4 3) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 5 by norm_num), sum_support hr.V_zero (show 3 < 5 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.dense
  have t1 := hr.pair 0 4 (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.pair 1 3 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 2 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extB5_I4 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 5 d L V 4 R) :
    ∑ i ∈ Finset.range 5, (L i + V i) ≤ 5 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 4 := hr.hRI
  have hRm : R < 4 := hr.hRm
  interval_cases R
  exacts [extB5_4_0 hr, extB5_4_1 hr, extB5_4_2 hr, extB5_4_3 hr]

end Leanify.Extension
end

section
-- from `Leanify.Extension.Data.B5`
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

namespace Leanify.Extension

theorem extArithB_5 : ExtArithB 5 := by
  intro d L V I R hr
  have hI : I ≤ 4 := by have := hr.hI; omega
  interval_cases I
  exacts [extB5_I0 hr, extB5_I1 hr, extB5_I2 hr, extB5_I3 hr, extB5_I4 hr]

end Leanify.Extension
end

section
-- from `Leanify.Extension.Data.B7_0`
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

namespace Leanify.Extension

theorem extB7_0_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 7 d L V 0 0) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 0 < 7 by norm_num), sum_support hr.V_zero (show 0 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  norm_num at t0 t1
  linarith

theorem extB7_I0 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 7 d L V 0 R) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 0 := hr.hRI
  have hRm : R < 6 := hr.hRm
  interval_cases R
  exacts [extB7_0_0 hr]

theorem extB7_1_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 7 d L V 1 0) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 1 < 7 by norm_num), sum_support hr.V_zero (show 0 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 1
  norm_num at t0 t1
  linarith

theorem extB7_1_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 7 d L V 1 1) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 1 < 7 by norm_num), sum_support hr.V_zero (show 1 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL2 := hr.L_zero 2 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  have t2 := hr.contain 1
  have t3 := hr.bm 1 1
  norm_num at t0 t1 t2 t3
  linarith

theorem extB7_I1 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 7 d L V 1 R) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 1 := hr.hRI
  have hRm : R < 6 := hr.hRm
  interval_cases R
  exacts [extB7_1_0 hr, extB7_1_1 hr]

theorem extB7_2_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 7 d L V 2 0) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 7 by norm_num), sum_support hr.V_zero (show 0 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL3 := hr.L_zero 3 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 2
  have t2 := hr.safeBM 0 1
  have t3 := hr.wordk 0 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3
  linarith

theorem extB7_2_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 7 d L V 2 1) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 7 by norm_num), sum_support hr.V_zero (show 1 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 2
  have t2 := hr.safeBM 1 1
  norm_num at t0 t1 t2
  linarith

theorem extB7_2_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 7 d L V 2 2) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 7 by norm_num), sum_support hr.V_zero (show 2 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.boxV 0
  have t1 := hr.contain 1
  have t2 := hr.word2 2 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.wordk 2 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3
  linarith

theorem extB7_I2 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 7 d L V 2 R) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 2 := hr.hRI
  have hRm : R < 6 := hr.hRm
  interval_cases R
  exacts [extB7_2_0 hr, extB7_2_1 hr, extB7_2_2 hr]

theorem extB7_3_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 7 d L V 3 0) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 7 by norm_num), sum_support hr.V_zero (show 0 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL4 := hr.L_zero 4 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 3
  have t2 := hr.bm 2 2
  have t3 := hr.safeBM 0 1
  have t4 := hr.word2 0 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extB7_3_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 7 d L V 3 1) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 7 by norm_num), sum_support hr.V_zero (show 1 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 2
  have t2 := hr.word2 0 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.wordk 0 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extB7_3_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 7 d L V 3 2) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 7 by norm_num), sum_support hr.V_zero (show 2 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.L_nonneg 3
  have t2 := hr.word2 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.word2 2 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3
  linarith

theorem extB7_3_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 7 d L V 3 3) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 7 by norm_num), sum_support hr.V_zero (show 3 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.contain 2
  have t2 := hr.contain 3
  have t3 := hr.word2 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 2 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 3 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 3 0 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.cut 3 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extB7_I3 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 7 d L V 3 R) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 3 := hr.hRI
  have hRm : R < 6 := hr.hRm
  interval_cases R
  exacts [extB7_3_0 hr, extB7_3_1 hr, extB7_3_2 hr, extB7_3_3 hr]

theorem extB7_4_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 7 d L V 4 0) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 7 by norm_num), sum_support hr.V_zero (show 0 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL5 := hr.L_zero 5 (by norm_num)
  have t0 := hr.bm 1 1
  have t1 := hr.bm 1 4
  have t2 := hr.word2 0 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.word2 0 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.wordk 0 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extB7_4_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 7 d L V 4 1) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 7 by norm_num), sum_support hr.V_zero (show 1 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.word2 0 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.word2 0 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.safeBM 1 1
  have t5 := hr.word2 1 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extB7_4_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 7 d L V 4 2) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 7 by norm_num), sum_support hr.V_zero (show 2 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.L_nonneg 4
  have t3 := hr.word2 0 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 1 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 2 4 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 2 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extB7_4_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 7 d L V 4 3) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 7 by norm_num), sum_support hr.V_zero (show 3 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.contain 1
  have t2 := hr.pair 2 4 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.half 2 2 (by norm_num) (by norm_num)
  have t4 := hr.pair 3 3 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.cut 3 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extB7_4_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 7 d L V 4 4) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 7 by norm_num), sum_support hr.V_zero (show 4 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.contain 1
  have t2 := hr.dense
  have t3 := hr.pair 2 4 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 3 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 2 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 4 1 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extB7_I4 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 7 d L V 4 R) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 4 := hr.hRI
  have hRm : R < 6 := hr.hRm
  interval_cases R
  exacts [extB7_4_0 hr, extB7_4_1 hr, extB7_4_2 hr, extB7_4_3 hr, extB7_4_4 hr]

theorem extB7_5_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 7 d L V 5 0) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 7 by norm_num), sum_support hr.V_zero (show 0 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL6 := hr.L_zero 6 (by norm_num)
  have t0 := hr.bm 2 4
  have t1 := hr.word2 0 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.half 0 3 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2
  linarith

theorem extB7_5_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 7 d L V 5 1) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 7 by norm_num), sum_support hr.V_zero (show 1 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.word2 0 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.half 0 3 (by norm_num) (by norm_num)
  have t3 := hr.pair 1 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3
  linarith

theorem extB7_5_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 7 d L V 5 2) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 7 by norm_num), sum_support hr.V_zero (show 2 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.word2 0 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 1 5 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 2 4 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.half 2 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extB7_5_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 7 d L V 5 3) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 7 by norm_num), sum_support hr.V_zero (show 3 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.pair 1 5 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 4 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.half 2 2 (by norm_num) (by norm_num)
  have t5 := hr.pair 3 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extB7_5_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 7 d L V 5 4) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 7 by norm_num), sum_support hr.V_zero (show 4 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.dense
  have t2 := hr.pair 1 5 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 4 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 3 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 2 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 4 1 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extB7_5_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 7 d L V 5 5) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 7 by norm_num), sum_support hr.V_zero (show 5 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.dense
  have t2 := hr.pair 1 5 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 4 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 3 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 2 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extB7_I5 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 7 d L V 5 R) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 5 := hr.hRI
  have hRm : R < 6 := hr.hRm
  interval_cases R
  exacts [extB7_5_0 hr, extB7_5_1 hr, extB7_5_2 hr, extB7_5_3 hr, extB7_5_4 hr, extB7_5_5 hr]

theorem extB7_6_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 7 d L V 6 0) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 7 by norm_num), sum_support hr.V_zero (show 0 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 3
  have t2 := hr.Lmon 4
  have t3 := hr.V_nonneg 0
  have t4 := hr.pair 0 6 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 0 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 0 3 (by norm_num) (by norm_num)
  have t7 := hr.cut 0 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extB7_6_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 7 d L V 6 1) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 7 by norm_num), sum_support hr.V_zero (show 1 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 3
  have t2 := hr.pair 0 6 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.half 0 3 (by norm_num) (by norm_num)
  have t4 := hr.cut 0 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 1 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extB7_6_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 7 d L V 6 2) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 7 by norm_num), sum_support hr.V_zero (show 2 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 2
  have t2 := hr.dense
  have t3 := hr.pair 0 6 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 1 5 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 2 4 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 2 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extB7_6_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 7 d L V 6 3) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 7 by norm_num), sum_support hr.V_zero (show 3 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.pair 0 6 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 1 5 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 2 4 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.half 2 2 (by norm_num) (by norm_num)
  have t6 := hr.pair 3 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extB7_6_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 7 d L V 6 4) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 7 by norm_num), sum_support hr.V_zero (show 4 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.dense
  have t1 := hr.pair 0 6 (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.pair 1 5 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 4 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 3 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 2 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 4 1 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extB7_6_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 7 d L V 6 5) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 7 by norm_num), sum_support hr.V_zero (show 5 < 7 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.dense
  have t1 := hr.pair 0 6 (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.pair 1 5 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 4 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 3 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 2 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extB7_I6 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 7 d L V 6 R) :
    ∑ i ∈ Finset.range 7, (L i + V i) ≤ 7 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 6 := hr.hRI
  have hRm : R < 6 := hr.hRm
  interval_cases R
  exacts [extB7_6_0 hr, extB7_6_1 hr, extB7_6_2 hr, extB7_6_3 hr, extB7_6_4 hr, extB7_6_5 hr]

end Leanify.Extension
end

section
-- from `Leanify.Extension.Data.B7`
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

namespace Leanify.Extension

theorem extArithB_7 : ExtArithB 7 := by
  intro d L V I R hr
  have hI : I ≤ 6 := by have := hr.hI; omega
  interval_cases I
  exacts [extB7_I0 hr, extB7_I1 hr, extB7_I2 hr, extB7_I3 hr, extB7_I4 hr, extB7_I5 hr, extB7_I6 hr]

end Leanify.Extension
end

section
-- from `Leanify.Extension.Data.B11_0`
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

namespace Leanify.Extension

theorem extB11_0_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 0 0) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 0 < 11 by norm_num), sum_support hr.V_zero (show 0 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  norm_num at t0 t1
  linarith

theorem extB11_I0 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 11 d L V 0 R) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 0 := hr.hRI
  have hRm : R < 10 := hr.hRm
  interval_cases R
  exacts [extB11_0_0 hr]

theorem extB11_1_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 1 0) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 1 < 11 by norm_num), sum_support hr.V_zero (show 0 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 1
  norm_num at t0 t1
  linarith

theorem extB11_1_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 1 1) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 1 < 11 by norm_num), sum_support hr.V_zero (show 1 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL2 := hr.L_zero 2 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  have t2 := hr.contain 1
  have t3 := hr.bm 1 1
  norm_num at t0 t1 t2 t3
  linarith

theorem extB11_I1 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 11 d L V 1 R) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 1 := hr.hRI
  have hRm : R < 10 := hr.hRm
  interval_cases R
  exacts [extB11_1_0 hr, extB11_1_1 hr]

theorem extB11_2_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 2 0) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 11 by norm_num), sum_support hr.V_zero (show 0 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL3 := hr.L_zero 3 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 2
  have t2 := hr.safeBM 0 1
  have t3 := hr.safeBM 0 2
  norm_num at t0 t1 t2 t3
  linarith

theorem extB11_2_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 2 1) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 11 by norm_num), sum_support hr.V_zero (show 1 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 2
  have t2 := hr.safeBM 1 1
  norm_num at t0 t1 t2
  linarith

theorem extB11_2_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 2 2) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 11 by norm_num), sum_support hr.V_zero (show 2 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL3 := hr.L_zero 3 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.contain 1
  have t3 := hr.bm 1 2
  have t4 := hr.safeBM 2 1
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extB11_I2 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 11 d L V 2 R) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 2 := hr.hRI
  have hRm : R < 10 := hr.hRm
  interval_cases R
  exacts [extB11_2_0 hr, extB11_2_1 hr, extB11_2_2 hr]

theorem extB11_3_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 3 0) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 11 by norm_num), sum_support hr.V_zero (show 0 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL4 := hr.L_zero 4 (by norm_num)
  have zL6 := hr.L_zero 6 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 2
  have t2 := hr.bm 3 3
  have t3 := hr.safeBM 0 1
  norm_num at t0 t1 t2 t3
  linarith

theorem extB11_3_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 3 1) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 11 by norm_num), sum_support hr.V_zero (show 1 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL4 := hr.L_zero 4 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 3
  have t2 := hr.safeBM 0 2
  have t3 := hr.safeBM 1 1
  have t4 := hr.wordk 1 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extB11_3_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 3 2) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 11 by norm_num), sum_support hr.V_zero (show 2 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 3
  have t2 := hr.safeBM 1 2
  have t3 := hr.safeBM 2 1
  norm_num at t0 t1 t2 t3
  linarith

theorem extB11_3_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 3 3) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 11 by norm_num), sum_support hr.V_zero (show 3 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL4 := hr.L_zero 4 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  have t2 := hr.contain 1
  have t3 := hr.bm 1 3
  have t4 := hr.safeBM 2 2
  have t5 := hr.safeBM 3 1
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extB11_I3 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 11 d L V 3 R) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 3 := hr.hRI
  have hRm : R < 10 := hr.hRm
  interval_cases R
  exacts [extB11_3_0 hr, extB11_3_1 hr, extB11_3_2 hr, extB11_3_3 hr]

theorem extB11_4_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 4 0) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 11 by norm_num), sum_support hr.V_zero (show 0 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL5 := hr.L_zero 5 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 4
  have t2 := hr.bm 2 3
  have t3 := hr.safeBM 0 1
  have t4 := hr.wordk 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extB11_4_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 4 1) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 11 by norm_num), sum_support hr.V_zero (show 1 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL5 := hr.L_zero 5 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 4
  have t2 := hr.bm 2 3
  have t3 := hr.safeBM 0 2
  have t4 := hr.wordk 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 1
  have t6 := hr.wordk 1 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extB11_4_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 4 2) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 11 by norm_num), sum_support hr.V_zero (show 2 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL5 := hr.L_zero 5 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 4
  have t2 := hr.safeBM 0 3
  have t3 := hr.safeBM 1 2
  have t4 := hr.safeBM 2 1
  have t5 := hr.word2 2 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extB11_4_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 4 3) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 11 by norm_num), sum_support hr.V_zero (show 3 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 4
  have t2 := hr.safeBM 1 3
  have t3 := hr.safeBM 2 2
  have t4 := hr.safeBM 3 1
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extB11_4_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 4 4) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 11 by norm_num), sum_support hr.V_zero (show 4 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.contain 2
  have t2 := hr.contain 3
  have t3 := hr.bm 1 1
  have t4 := hr.safeBM 1 1
  have t5 := hr.wordk 1 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.wordk 2 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 4 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extB11_I4 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 11 d L V 4 R) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 4 := hr.hRI
  have hRm : R < 10 := hr.hRm
  interval_cases R
  exacts [extB11_4_0 hr, extB11_4_1 hr, extB11_4_2 hr, extB11_4_3 hr, extB11_4_4 hr]

theorem extB11_5_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 5 0) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 11 by norm_num), sum_support hr.V_zero (show 0 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL6 := hr.L_zero 6 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 5
  have t2 := hr.bm 2 4
  have t3 := hr.bm 3 3
  have t4 := hr.safeBM 0 1
  have t5 := hr.word2 0 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extB11_5_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 5 1) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 11 by norm_num), sum_support hr.V_zero (show 1 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL6 := hr.L_zero 6 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 4
  have t2 := hr.bm 2 4
  have t3 := hr.bm 3 3
  have t4 := hr.safeBM 0 2
  have t5 := hr.word2 0 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 1 1
  have t7 := hr.word2 1 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extB11_5_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 5 2) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 11 by norm_num), sum_support hr.V_zero (show 2 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL6 := hr.L_zero 6 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 4
  have t2 := hr.bm 3 3
  have t3 := hr.safeBM 0 3
  have t4 := hr.word2 0 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 2
  have t6 := hr.word2 1 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 2 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extB11_5_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 5 3) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 11 by norm_num), sum_support hr.V_zero (show 3 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 4
  have t2 := hr.safeBM 0 4
  have t3 := hr.word2 0 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.safeBM 1 3
  have t5 := hr.safeBM 2 2
  have t6 := hr.word2 2 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 3 1
  have t8 := hr.word2 3 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem extB11_5_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 5 4) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 11 by norm_num), sum_support hr.V_zero (show 4 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.contain 2
  have t2 := hr.word2 1 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.safeBM 3 2
  have t4 := hr.wordk 3 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 4 1
  have t6 := hr.word2 4 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.wordk 4 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extB11_5_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 5 5) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 11 by norm_num), sum_support hr.V_zero (show 5 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 3
  have t4 := hr.contain 4
  have t5 := hr.contain 5
  have t6 := hr.word2 2 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 3 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 3 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 4 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 5 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.cut 5 5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extB11_I5 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 11 d L V 5 R) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 5 := hr.hRI
  have hRm : R < 10 := hr.hRm
  interval_cases R
  exacts [extB11_5_0 hr, extB11_5_1 hr, extB11_5_2 hr, extB11_5_3 hr, extB11_5_4 hr, extB11_5_5 hr]

theorem extB11_6_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 6 0) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 11 by norm_num), sum_support hr.V_zero (show 0 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL7 := hr.L_zero 7 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 3
  have t2 := hr.bm 1 6
  have t3 := hr.bm 2 5
  have t4 := hr.bm 3 4
  have t5 := hr.safeBM 0 1
  have t6 := hr.word2 0 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extB11_6_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 6 1) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 11 by norm_num), sum_support hr.V_zero (show 1 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL7 := hr.L_zero 7 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 6
  have t2 := hr.bm 2 5
  have t3 := hr.bm 3 4
  have t4 := hr.safeBM 0 2
  have t5 := hr.word2 0 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 0 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 1 1
  have t8 := hr.word2 1 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem extB11_6_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 6 2) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 11 by norm_num), sum_support hr.V_zero (show 2 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.safeBM 0 3
  have t2 := hr.word2 0 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.safeBM 1 2
  have t4 := hr.word2 1 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 2 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 2 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extB11_6_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 6 3) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 11 by norm_num), sum_support hr.V_zero (show 3 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.word2 0 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.word2 0 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.safeBM 1 3
  have t5 := hr.safeBM 2 2
  have t6 := hr.word2 2 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 2 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 3 1
  have t9 := hr.word2 3 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extB11_6_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 6 4) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 11 by norm_num), sum_support hr.V_zero (show 4 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.L_nonneg 6
  have t3 := hr.safeBM 1 4
  have t4 := hr.word2 1 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 1 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 2 3
  have t7 := hr.word2 2 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 2 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 3 1 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 3 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extB11_6_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 6 5) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 11 by norm_num), sum_support hr.V_zero (show 5 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.L_nonneg 6
  have t4 := hr.word2 2 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 3 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extB11_6_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 6 6) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 11 by norm_num), sum_support hr.V_zero (show 6 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.contain 3
  have t5 := hr.L_nonneg 6
  have t6 := hr.word2 1 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 4 3 (by norm_num) (by norm_num)
  have t9 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 6 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extB11_I6 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 11 d L V 6 R) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 6 := hr.hRI
  have hRm : R < 10 := hr.hRm
  interval_cases R
  exacts [extB11_6_0 hr, extB11_6_1 hr, extB11_6_2 hr, extB11_6_3 hr, extB11_6_4 hr, extB11_6_5 hr, extB11_6_6 hr]

theorem extB11_7_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 7 0) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 11 by norm_num), sum_support hr.V_zero (show 0 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL8 := hr.L_zero 8 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 7
  have t2 := hr.bm 2 6
  have t3 := hr.bm 3 5
  have t4 := hr.bm 4 4
  have t5 := hr.safeBM 0 1
  have t6 := hr.word2 0 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 0 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extB11_7_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 7 1) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 11 by norm_num), sum_support hr.V_zero (show 1 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL8 := hr.L_zero 8 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.bm 2 6
  have t2 := hr.bm 4 4
  have t3 := hr.word2 0 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 0 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 1 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 1 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extB11_7_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 7 2) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 11 by norm_num), sum_support hr.V_zero (show 2 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.word2 0 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.word2 1 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 2 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extB11_7_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 7 3) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 11 by norm_num), sum_support hr.V_zero (show 3 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.dense
  have t3 := hr.word2 0 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 0 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 3
  have t6 := hr.word2 1 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 2 2
  have t8 := hr.word2 2 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 2 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extB11_7_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 7 4) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 11 by norm_num), sum_support hr.V_zero (show 4 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.contain 1
  have t4 := hr.L_nonneg 7
  have t5 := hr.word2 1 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 1 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 2 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 2 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 4 3 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extB11_7_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 7 5) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 11 by norm_num), sum_support hr.V_zero (show 5 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.L_nonneg 7
  have t5 := hr.word2 2 1 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 2 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 2 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 4 2 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 4 3 (by norm_num) (by norm_num)
  have t12 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB11_7_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 7 6) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 11 by norm_num), sum_support hr.V_zero (show 6 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 4 3 (by norm_num) (by norm_num)
  have t7 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 6 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extB11_7_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 7 7) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 11 by norm_num), sum_support hr.V_zero (show 7 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.dense
  have t5 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 6 2 (by norm_num) (by norm_num)
  have t10 := hr.pair 7 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extB11_I7 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 11 d L V 7 R) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 7 := hr.hRI
  have hRm : R < 10 := hr.hRm
  interval_cases R
  exacts [extB11_7_0 hr, extB11_7_1 hr, extB11_7_2 hr, extB11_7_3 hr, extB11_7_4 hr, extB11_7_5 hr, extB11_7_6 hr, extB11_7_7 hr]

theorem extB11_8_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 8 0) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 11 by norm_num), sum_support hr.V_zero (show 0 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL9 := hr.L_zero 9 (by norm_num)
  have t0 := hr.bm 1 8
  have t1 := hr.bm 2 7
  have t2 := hr.bm 3 6
  have t3 := hr.bm 4 5
  have t4 := hr.word2 0 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 0 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 0 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.cut 0 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extB11_8_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 8 1) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 11 by norm_num), sum_support hr.V_zero (show 1 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL9 := hr.L_zero 9 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.bm 2 7
  have t3 := hr.bm 3 6
  have t4 := hr.bm 4 5
  have t5 := hr.word2 0 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 0 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 0 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 0 5 (by norm_num) (by norm_num)
  have t9 := hr.word2 1 1 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 1 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extB11_8_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 8 2) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 11 by norm_num), sum_support hr.V_zero (show 2 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 5
  have t3 := hr.dense
  have t4 := hr.word2 0 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 0 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 0 5 (by norm_num) (by norm_num)
  have t7 := hr.word2 1 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 1 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 2 4 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extB11_8_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 8 3) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 11 by norm_num), sum_support hr.V_zero (show 3 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.dense
  have t3 := hr.word2 0 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 0 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 3
  have t6 := hr.word2 1 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 2 4 (by norm_num) (by norm_num)
  have t9 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extB11_8_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 8 4) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 11 by norm_num), sum_support hr.V_zero (show 4 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.word2 1 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 4 3 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extB11_8_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 8 5) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 11 by norm_num), sum_support hr.V_zero (show 5 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 3
  have t3 := hr.contain 0
  have t4 := hr.contain 1
  have t5 := hr.L_nonneg 7
  have t6 := hr.word2 1 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 4 3 (by norm_num) (by norm_num)
  have t11 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extB11_8_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 8 6) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 11 by norm_num), sum_support hr.V_zero (show 6 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.dense
  have t4 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 4 3 (by norm_num) (by norm_num)
  have t8 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 6 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extB11_8_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 8 7) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 11 by norm_num), sum_support hr.V_zero (show 7 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.dense
  have t4 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 6 2 (by norm_num) (by norm_num)
  have t10 := hr.pair 7 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extB11_8_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 8 8) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 11 by norm_num), sum_support hr.V_zero (show 8 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.contain 1
  have t2 := hr.dense
  have t3 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 7 3 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 8 2 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 8 1 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extB11_I8 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 11 d L V 8 R) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 8 := hr.hRI
  have hRm : R < 10 := hr.hRm
  interval_cases R
  exacts [extB11_8_0 hr, extB11_8_1 hr, extB11_8_2 hr, extB11_8_3 hr, extB11_8_4 hr, extB11_8_5 hr, extB11_8_6 hr, extB11_8_7 hr, extB11_8_8 hr]

theorem extB11_9_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 9 0) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 11 by norm_num), sum_support hr.V_zero (show 0 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have t0 := hr.bm 2 8
  have t1 := hr.bm 3 7
  have t2 := hr.bm 4 6
  have t3 := hr.word2 0 1 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.half 0 5 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extB11_9_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 9 1) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 11 by norm_num), sum_support hr.V_zero (show 1 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.bm 2 8
  have t2 := hr.bm 4 6
  have t3 := hr.word2 0 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.half 0 5 (by norm_num) (by norm_num)
  have t5 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extB11_9_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 9 2) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 11 by norm_num), sum_support hr.V_zero (show 2 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 5
  have t3 := hr.word2 0 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.half 0 5 (by norm_num) (by norm_num)
  have t5 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 2 4 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extB11_9_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 9 3) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 11 by norm_num), sum_support hr.V_zero (show 3 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 4
  have t4 := hr.word2 0 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 2 4 (by norm_num) (by norm_num)
  have t8 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem extB11_9_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 9 4) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 11 by norm_num), sum_support hr.V_zero (show 4 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.dense
  have t4 := hr.word2 0 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 2 4 (by norm_num) (by norm_num)
  have t8 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 4 3 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extB11_9_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 9 5) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 11 by norm_num), sum_support hr.V_zero (show 5 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.dense
  have t4 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 2 4 (by norm_num) (by norm_num)
  have t7 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 4 3 (by norm_num) (by norm_num)
  have t10 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extB11_9_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 9 6) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 11 by norm_num), sum_support hr.V_zero (show 6 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.dense
  have t3 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 4 3 (by norm_num) (by norm_num)
  have t8 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 6 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extB11_9_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 9 7) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 11 by norm_num), sum_support hr.V_zero (show 7 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.dense
  have t3 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 6 2 (by norm_num) (by norm_num)
  have t10 := hr.pair 7 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extB11_9_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 9 8) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 11 by norm_num), sum_support hr.V_zero (show 8 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.dense
  have t2 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 7 3 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 8 2 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 8 1 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extB11_9_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 9 9) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 11 by norm_num), sum_support hr.V_zero (show 9 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.dense
  have t2 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 7 3 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 8 2 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 9 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extB11_I9 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 11 d L V 9 R) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 9 := hr.hRI
  have hRm : R < 10 := hr.hRm
  interval_cases R
  exacts [extB11_9_0 hr, extB11_9_1 hr, extB11_9_2 hr, extB11_9_3 hr, extB11_9_4 hr, extB11_9_5 hr, extB11_9_6 hr, extB11_9_7 hr, extB11_9_8 hr, extB11_9_9 hr]

theorem extB11_10_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 10 0) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 11 by norm_num), sum_support hr.V_zero (show 0 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 5
  have t4 := hr.Lmon 6
  have t5 := hr.Lmon 7
  have t6 := hr.V_nonneg 0
  have t7 := hr.pair 0 10 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 0 1 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 0 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 0 5 (by norm_num) (by norm_num)
  have t11 := hr.cut 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extB11_10_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 10 1) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 11 by norm_num), sum_support hr.V_zero (show 1 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 5
  have t3 := hr.Lmon 6
  have t4 := hr.Lmon 7
  have t5 := hr.V_nonneg 0
  have t6 := hr.pair 0 10 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 0 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 0 5 (by norm_num) (by norm_num)
  have t9 := hr.cut 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.cut 1 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extB11_10_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 10 2) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 11 by norm_num), sum_support hr.V_zero (show 2 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 5
  have t3 := hr.Lmon 6
  have t4 := hr.pair 0 10 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.half 0 5 (by norm_num) (by norm_num)
  have t6 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.cut 1 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 2 4 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extB11_10_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 10 3) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 11 by norm_num), sum_support hr.V_zero (show 3 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 5
  have t4 := hr.pair 0 10 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.half 0 5 (by norm_num) (by norm_num)
  have t6 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 2 4 (by norm_num) (by norm_num)
  have t9 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extB11_10_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 10 4) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 11 by norm_num), sum_support hr.V_zero (show 4 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.dense
  have t3 := hr.pair 0 10 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.half 0 5 (by norm_num) (by norm_num)
  have t5 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 2 4 (by norm_num) (by norm_num)
  have t8 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 4 3 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extB11_10_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 10 5) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 11 by norm_num), sum_support hr.V_zero (show 5 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 3
  have t3 := hr.dense
  have t4 := hr.pair 0 10 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 4 3 (by norm_num) (by norm_num)
  have t10 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extB11_10_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 10 6) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 11 by norm_num), sum_support hr.V_zero (show 6 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 2
  have t2 := hr.dense
  have t3 := hr.pair 0 10 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 6 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extB11_10_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 10 7) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 11 by norm_num), sum_support hr.V_zero (show 7 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.pair 0 10 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 6 2 (by norm_num) (by norm_num)
  have t10 := hr.pair 7 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extB11_10_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 10 8) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 11 by norm_num), sum_support hr.V_zero (show 8 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.dense
  have t1 := hr.pair 0 10 (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 7 3 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 8 2 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 8 1 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extB11_10_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 11 d L V 10 9) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 11 by norm_num), sum_support hr.V_zero (show 9 < 11 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.dense
  have t1 := hr.pair 0 10 (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.pair 1 9 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 8 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 7 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 6 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 5 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 6 4 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 7 3 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 8 2 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 9 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extB11_I10 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 11 d L V 10 R) :
    ∑ i ∈ Finset.range 11, (L i + V i) ≤ 11 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 10 := hr.hRI
  have hRm : R < 10 := hr.hRm
  interval_cases R
  exacts [extB11_10_0 hr, extB11_10_1 hr, extB11_10_2 hr, extB11_10_3 hr, extB11_10_4 hr, extB11_10_5 hr, extB11_10_6 hr, extB11_10_7 hr, extB11_10_8 hr, extB11_10_9 hr]

end Leanify.Extension
end

section
-- from `Leanify.Extension.Data.B11`
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

namespace Leanify.Extension

theorem extArithB_11 : ExtArithB 11 := by
  intro d L V I R hr
  have hI : I ≤ 10 := by have := hr.hI; omega
  interval_cases I
  exacts [extB11_I0 hr, extB11_I1 hr, extB11_I2 hr, extB11_I3 hr, extB11_I4 hr, extB11_I5 hr, extB11_I6 hr, extB11_I7 hr, extB11_I8 hr, extB11_I9 hr, extB11_I10 hr]

end Leanify.Extension
end

section
-- from `Leanify.Extension.Data.B13_0`
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

namespace Leanify.Extension

theorem extB13_0_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 0 0) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 0 < 13 by norm_num), sum_support hr.V_zero (show 0 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  norm_num at t0 t1
  linarith

theorem extB13_I0 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 13 d L V 0 R) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 0 := hr.hRI
  have hRm : R < 12 := hr.hRm
  interval_cases R
  exacts [extB13_0_0 hr]

theorem extB13_1_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 1 0) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 1 < 13 by norm_num), sum_support hr.V_zero (show 0 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 1
  norm_num at t0 t1
  linarith

theorem extB13_1_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 1 1) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 1 < 13 by norm_num), sum_support hr.V_zero (show 1 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL2 := hr.L_zero 2 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  have t2 := hr.contain 1
  have t3 := hr.bm 1 1
  norm_num at t0 t1 t2 t3
  linarith

theorem extB13_I1 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 13 d L V 1 R) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 1 := hr.hRI
  have hRm : R < 12 := hr.hRm
  interval_cases R
  exacts [extB13_1_0 hr, extB13_1_1 hr]

theorem extB13_2_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 2 0) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 13 by norm_num), sum_support hr.V_zero (show 0 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL3 := hr.L_zero 3 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 2
  have t2 := hr.safeBM 0 1
  have t3 := hr.safeBM 0 2
  norm_num at t0 t1 t2 t3
  linarith

theorem extB13_2_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 2 1) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 13 by norm_num), sum_support hr.V_zero (show 1 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 2
  have t2 := hr.safeBM 1 1
  norm_num at t0 t1 t2
  linarith

theorem extB13_2_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 2 2) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 13 by norm_num), sum_support hr.V_zero (show 2 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL3 := hr.L_zero 3 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  have t2 := hr.contain 2
  have t3 := hr.bm 1 2
  have t4 := hr.safeBM 1 2
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extB13_I2 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 13 d L V 2 R) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 2 := hr.hRI
  have hRm : R < 12 := hr.hRm
  interval_cases R
  exacts [extB13_2_0 hr, extB13_2_1 hr, extB13_2_2 hr]

theorem extB13_3_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 3 0) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 13 by norm_num), sum_support hr.V_zero (show 0 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL4 := hr.L_zero 4 (by norm_num)
  have zL6 := hr.L_zero 6 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 2
  have t2 := hr.bm 3 3
  have t3 := hr.safeBM 0 1
  norm_num at t0 t1 t2 t3
  linarith

theorem extB13_3_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 3 1) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 13 by norm_num), sum_support hr.V_zero (show 1 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL6 := hr.L_zero 6 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 3 3
  have t2 := hr.safeBM 0 2
  have t3 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3
  linarith

theorem extB13_3_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 3 2) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 13 by norm_num), sum_support hr.V_zero (show 2 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 3
  have t2 := hr.safeBM 1 2
  have t3 := hr.safeBM 2 1
  norm_num at t0 t1 t2 t3
  linarith

theorem extB13_3_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 3 3) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 13 by norm_num), sum_support hr.V_zero (show 3 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.safeBM 1 3
  have t3 := hr.safeBM 2 2
  have t4 := hr.safeBM 3 1
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extB13_I3 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 13 d L V 3 R) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 3 := hr.hRI
  have hRm : R < 12 := hr.hRm
  interval_cases R
  exacts [extB13_3_0 hr, extB13_3_1 hr, extB13_3_2 hr, extB13_3_3 hr]

theorem extB13_4_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 4 0) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 13 by norm_num), sum_support hr.V_zero (show 0 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL5 := hr.L_zero 5 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 4
  have t2 := hr.bm 2 3
  have t3 := hr.safeBM 0 1
  have t4 := hr.wordk 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extB13_4_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 4 1) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 13 by norm_num), sum_support hr.V_zero (show 1 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL5 := hr.L_zero 5 (by norm_num)
  have zL6 := hr.L_zero 6 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 3
  have t2 := hr.bm 3 3
  have t3 := hr.safeBM 0 2
  have t4 := hr.wordk 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extB13_4_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 4 2) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 13 by norm_num), sum_support hr.V_zero (show 2 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL6 := hr.L_zero 6 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 3 3
  have t2 := hr.safeBM 0 3
  have t3 := hr.wordk 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.safeBM 1 2
  have t5 := hr.safeBM 2 1
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extB13_4_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 4 3) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 13 by norm_num), sum_support hr.V_zero (show 3 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 4
  have t2 := hr.safeBM 1 3
  have t3 := hr.safeBM 2 2
  have t4 := hr.safeBM 3 1
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extB13_4_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 4 4) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 13 by norm_num), sum_support hr.V_zero (show 4 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL5 := hr.L_zero 5 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.contain 1
  have t3 := hr.bm 1 4
  have t4 := hr.safeBM 2 3
  have t5 := hr.safeBM 3 2
  have t6 := hr.safeBM 4 1
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extB13_I4 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 13 d L V 4 R) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 4 := hr.hRI
  have hRm : R < 12 := hr.hRm
  interval_cases R
  exacts [extB13_4_0 hr, extB13_4_1 hr, extB13_4_2 hr, extB13_4_3 hr, extB13_4_4 hr]

theorem extB13_5_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 5 0) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 13 by norm_num), sum_support hr.V_zero (show 0 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL6 := hr.L_zero 6 (by norm_num)
  have zL7 := hr.L_zero 7 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 5
  have t2 := hr.bm 2 4
  have t3 := hr.bm 2 5
  have t4 := hr.bm 3 3
  have t5 := hr.safeBM 0 1
  have t6 := hr.wordk 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extB13_5_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 5 1) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 13 by norm_num), sum_support hr.V_zero (show 1 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL6 := hr.L_zero 6 (by norm_num)
  have zL7 := hr.L_zero 7 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.Lmon 4
  have t1 := hr.boxL 0
  have t2 := hr.bm 2 5
  have t3 := hr.bm 3 3
  have t4 := hr.safeBM 0 2
  have t5 := hr.wordk 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extB13_5_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 5 2) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 13 by norm_num), sum_support hr.V_zero (show 2 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL6 := hr.L_zero 6 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 5
  have t2 := hr.bm 3 3
  have t3 := hr.safeBM 0 3
  have t4 := hr.wordk 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 2
  have t6 := hr.safeBM 2 1
  have t7 := hr.word2 2 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extB13_5_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 5 3) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 13 by norm_num), sum_support hr.V_zero (show 3 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL6 := hr.L_zero 6 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 2
  have t2 := hr.bm 2 4
  have t3 := hr.safeBM 0 4
  have t4 := hr.safeBM 1 3
  have t5 := hr.safeBM 2 2
  have t6 := hr.word2 2 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 3 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extB13_5_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 5 4) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 13 by norm_num), sum_support hr.V_zero (show 4 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 5
  have t2 := hr.safeBM 1 4
  have t3 := hr.safeBM 2 3
  have t4 := hr.safeBM 3 2
  have t5 := hr.safeBM 4 1
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extB13_5_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 5 5) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 13 by norm_num), sum_support hr.V_zero (show 5 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.contain 1
  have t2 := hr.contain 3
  have t3 := hr.contain 4
  have t4 := hr.bm 1 4
  have t5 := hr.safeBM 1 1
  have t6 := hr.word2 2 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.wordk 2 5 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.wordk 3 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 4 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 5 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extB13_I5 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 13 d L V 5 R) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 5 := hr.hRI
  have hRm : R < 12 := hr.hRm
  interval_cases R
  exacts [extB13_5_0 hr, extB13_5_1 hr, extB13_5_2 hr, extB13_5_3 hr, extB13_5_4 hr, extB13_5_5 hr]

theorem extB13_6_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 6 0) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 13 by norm_num), sum_support hr.V_zero (show 0 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL7 := hr.L_zero 7 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 6
  have t2 := hr.bm 2 5
  have t3 := hr.bm 3 4
  have t4 := hr.safeBM 0 1
  have t5 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extB13_6_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 6 1) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 13 by norm_num), sum_support hr.V_zero (show 1 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL7 := hr.L_zero 7 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 5
  have t2 := hr.bm 2 5
  have t3 := hr.bm 3 4
  have t4 := hr.safeBM 0 2
  have t5 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 1 1
  have t7 := hr.word2 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extB13_6_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 6 2) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 13 by norm_num), sum_support hr.V_zero (show 2 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL7 := hr.L_zero 7 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 6
  have t2 := hr.bm 3 4
  have t3 := hr.safeBM 0 3
  have t4 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.wordk 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 1 2
  have t7 := hr.safeBM 2 1
  have t8 := hr.word2 2 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem extB13_6_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 6 3) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 13 by norm_num), sum_support hr.V_zero (show 3 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL7 := hr.L_zero 7 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 5
  have t2 := hr.bm 3 4
  have t3 := hr.safeBM 0 4
  have t4 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 3
  have t6 := hr.word2 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 2 2
  have t8 := hr.word2 2 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 3 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extB13_6_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 6 4) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 13 by norm_num), sum_support hr.V_zero (show 4 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 5
  have t2 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.wordk 0 6 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.safeBM 1 4
  have t5 := hr.safeBM 2 3
  have t6 := hr.word2 2 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 3 2
  have t8 := hr.word2 3 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 4 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extB13_6_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 6 5) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 13 by norm_num), sum_support hr.V_zero (show 5 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.L_nonneg 6
  have t2 := hr.word2 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.word2 2 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.safeBM 3 3
  have t5 := hr.safeBM 4 2
  have t6 := hr.safeBM 5 1
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extB13_6_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 6 6) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 13 by norm_num), sum_support hr.V_zero (show 6 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.contain 3
  have t5 := hr.contain 4
  have t6 := hr.contain 5
  have t7 := hr.word2 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 4 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 5 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 6 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 6 3 (by norm_num) (by norm_num)
  have t13 := hr.cut 6 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extB13_I6 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 13 d L V 6 R) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 6 := hr.hRI
  have hRm : R < 12 := hr.hRm
  interval_cases R
  exacts [extB13_6_0 hr, extB13_6_1 hr, extB13_6_2 hr, extB13_6_3 hr, extB13_6_4 hr, extB13_6_5 hr, extB13_6_6 hr]

theorem extB13_7_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 7 0) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 13 by norm_num), sum_support hr.V_zero (show 0 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL8 := hr.L_zero 8 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 7
  have t2 := hr.bm 2 6
  have t3 := hr.bm 3 3
  have t4 := hr.bm 3 5
  have t5 := hr.bm 4 4
  have t6 := hr.safeBM 0 1
  have t7 := hr.word2 0 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem extB13_7_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 7 1) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 13 by norm_num), sum_support hr.V_zero (show 1 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL8 := hr.L_zero 8 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 7
  have t2 := hr.bm 2 6
  have t3 := hr.bm 3 5
  have t4 := hr.bm 4 4
  have t5 := hr.safeBM 0 2
  have t6 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 1 1
  have t8 := hr.word2 1 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem extB13_7_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 7 2) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 13 by norm_num), sum_support hr.V_zero (show 2 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL8 := hr.L_zero 8 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.bm 3 5
  have t2 := hr.bm 4 4
  have t3 := hr.word2 0 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 2
  have t6 := hr.safeBM 2 1
  have t7 := hr.word2 2 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extB13_7_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 7 3) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 13 by norm_num), sum_support hr.V_zero (show 3 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.safeBM 0 4
  have t3 := hr.word2 0 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 3
  have t6 := hr.word2 1 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 2 2
  have t8 := hr.word2 2 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 3 1
  have t10 := hr.word2 3 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 3 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extB13_7_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 7 4) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 13 by norm_num), sum_support hr.V_zero (show 4 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.safeBM 1 4
  have t3 := hr.word2 1 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 2 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 2 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 3 2
  have t7 := hr.word2 3 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 4 1
  have t9 := hr.word2 4 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extB13_7_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 7 5) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 13 by norm_num), sum_support hr.V_zero (show 5 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.L_nonneg 7
  have t3 := hr.safeBM 1 5
  have t4 := hr.word2 1 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 2 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 2 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 3 3
  have t8 := hr.word2 3 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 3 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 4 2
  have t11 := hr.word2 4 1 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 4 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extB13_7_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 7 6) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 13 by norm_num), sum_support hr.V_zero (show 6 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.contain 3
  have t5 := hr.L_nonneg 7
  have t6 := hr.word2 2 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 4 1 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 4 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 6 3 (by norm_num) (by norm_num)
  have t12 := hr.cut 6 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_7_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 7 7) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 13 by norm_num), sum_support hr.V_zero (show 7 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.contain 3
  have t5 := hr.contain 4
  have t6 := hr.V_nonneg 7
  have t7 := hr.word2 4 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 6 3 (by norm_num) (by norm_num)
  have t11 := hr.cut 6 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 7 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extB13_I7 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 13 d L V 7 R) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 7 := hr.hRI
  have hRm : R < 12 := hr.hRm
  interval_cases R
  exacts [extB13_7_0 hr, extB13_7_1 hr, extB13_7_2 hr, extB13_7_3 hr, extB13_7_4 hr, extB13_7_5 hr, extB13_7_6 hr, extB13_7_7 hr]

theorem extB13_8_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 8 0) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 13 by norm_num), sum_support hr.V_zero (show 0 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL9 := hr.L_zero 9 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 8
  have t2 := hr.bm 2 5
  have t3 := hr.bm 2 7
  have t4 := hr.bm 3 6
  have t5 := hr.bm 4 5
  have t6 := hr.safeBM 0 1
  have t7 := hr.word2 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 0 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem extB13_8_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 8 1) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 13 by norm_num), sum_support hr.V_zero (show 1 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL9 := hr.L_zero 9 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.bm 1 8
  have t2 := hr.bm 2 7
  have t3 := hr.bm 3 6
  have t4 := hr.bm 4 5
  have t5 := hr.safeBM 0 2
  have t6 := hr.word2 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 0 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 1 1
  have t10 := hr.word2 1 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extB13_8_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 8 2) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 13 by norm_num), sum_support hr.V_zero (show 2 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.word2 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 1 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 1 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 2 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 2 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extB13_8_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 8 3) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 13 by norm_num), sum_support hr.V_zero (show 3 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.safeBM 0 4
  have t3 := hr.word2 0 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 1 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 2 2
  have t7 := hr.word2 2 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 3 1
  have t9 := hr.word2 3 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 3 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extB13_8_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 8 4) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 13 by norm_num), sum_support hr.V_zero (show 4 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.word2 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.word2 2 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.safeBM 3 2
  have t5 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 4 4 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extB13_8_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 8 5) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 13 by norm_num), sum_support hr.V_zero (show 5 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.contain 1
  have t4 := hr.L_nonneg 8
  have t5 := hr.word2 1 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 2 4
  have t7 := hr.word2 2 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 2 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 2 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 3 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 3 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extB13_8_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 8 6) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 13 by norm_num), sum_support hr.V_zero (show 6 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Vmon 0
  have t2 := hr.contain 0
  have t3 := hr.contain 3
  have t4 := hr.L_nonneg 8
  have t5 := hr.word2 2 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 2 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 4 4 (by norm_num) (by norm_num)
  have t9 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 6 3 (by norm_num) (by norm_num)
  have t12 := hr.cut 6 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_8_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 8 7) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 13 by norm_num), sum_support hr.V_zero (show 7 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.contain 3
  have t5 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 4 4 (by norm_num) (by norm_num)
  have t7 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 6 3 (by norm_num) (by norm_num)
  have t10 := hr.cut 6 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extB13_8_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 8 8) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 13 by norm_num), sum_support hr.V_zero (show 8 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.contain 3
  have t5 := hr.dense
  have t6 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 6 3 (by norm_num) (by norm_num)
  have t10 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 8 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_I8 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 13 d L V 8 R) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 8 := hr.hRI
  have hRm : R < 12 := hr.hRm
  interval_cases R
  exacts [extB13_8_0 hr, extB13_8_1 hr, extB13_8_2 hr, extB13_8_3 hr, extB13_8_4 hr, extB13_8_5 hr, extB13_8_6 hr, extB13_8_7 hr, extB13_8_8 hr]

theorem extB13_9_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 9 0) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 13 by norm_num), sum_support hr.V_zero (show 0 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have t0 := hr.bm 1 2
  have t1 := hr.bm 1 9
  have t2 := hr.bm 2 8
  have t3 := hr.bm 3 7
  have t4 := hr.bm 5 5
  have t5 := hr.word2 0 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.wordk 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem extB13_9_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 9 1) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 13 by norm_num), sum_support hr.V_zero (show 1 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.bm 2 8
  have t2 := hr.bm 5 5
  have t3 := hr.word2 0 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.half 0 6 (by norm_num) (by norm_num)
  have t5 := hr.word2 1 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extB13_9_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 9 2) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 13 by norm_num), sum_support hr.V_zero (show 2 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.word2 0 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.half 0 6 (by norm_num) (by norm_num)
  have t4 := hr.word2 1 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 2 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 2 5 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extB13_9_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 9 3) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 13 by norm_num), sum_support hr.V_zero (show 3 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.dense
  have t3 := hr.word2 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 1 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 1 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 2 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 2 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extB13_9_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 9 4) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 13 by norm_num), sum_support hr.V_zero (show 4 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.word2 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 2 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 4 4 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extB13_9_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 9 5) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 13 by norm_num), sum_support hr.V_zero (show 5 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.contain 0
  have t4 := hr.contain 1
  have t5 := hr.word2 1 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 2 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 2 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 4 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 4 4 (by norm_num) (by norm_num)
  have t13 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extB13_9_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 9 6) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 13 by norm_num), sum_support hr.V_zero (show 6 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.contain 1
  have t4 := hr.contain 2
  have t5 := hr.L_nonneg 8
  have t6 := hr.word2 2 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 2 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 4 4 (by norm_num) (by norm_num)
  have t11 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.half 6 3 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extB13_9_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 9 7) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 13 by norm_num), sum_support hr.V_zero (show 7 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Vmon 0
  have t2 := hr.Lmon 1
  have t3 := hr.Lmon 3
  have t4 := hr.contain 0
  have t5 := hr.contain 2
  have t6 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 6 3 (by norm_num) (by norm_num)
  have t11 := hr.cut 6 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_9_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 9 8) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 13 by norm_num), sum_support hr.V_zero (show 8 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.dense
  have t5 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 6 3 (by norm_num) (by norm_num)
  have t10 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 8 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_9_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 9 9) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 13 by norm_num), sum_support hr.V_zero (show 9 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.dense
  have t5 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 8 2 (by norm_num) (by norm_num)
  have t12 := hr.pair 9 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_I9 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 13 d L V 9 R) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 9 := hr.hRI
  have hRm : R < 12 := hr.hRm
  interval_cases R
  exacts [extB13_9_0 hr, extB13_9_1 hr, extB13_9_2 hr, extB13_9_3 hr, extB13_9_4 hr, extB13_9_5 hr, extB13_9_6 hr, extB13_9_7 hr, extB13_9_8 hr, extB13_9_9 hr]

theorem extB13_10_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 10 0) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 13 by norm_num), sum_support hr.V_zero (show 0 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL11 := hr.L_zero 11 (by norm_num)
  have t0 := hr.bm 1 10
  have t1 := hr.bm 2 9
  have t2 := hr.bm 3 8
  have t3 := hr.bm 4 7
  have t4 := hr.bm 5 6
  have t5 := hr.word2 0 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.cut 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extB13_10_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 10 1) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 13 by norm_num), sum_support hr.V_zero (show 1 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL11 := hr.L_zero 11 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.bm 1 10
  have t3 := hr.bm 3 8
  have t4 := hr.bm 4 7
  have t5 := hr.bm 5 6
  have t6 := hr.word2 0 2 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 0 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 0 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 0 6 (by norm_num) (by norm_num)
  have t11 := hr.word2 1 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 1 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_10_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 10 2) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 13 by norm_num), sum_support hr.V_zero (show 2 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL11 := hr.L_zero 11 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 6
  have t3 := hr.dense
  have t4 := hr.bm 4 7
  have t5 := hr.word2 0 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 0 6 (by norm_num) (by norm_num)
  have t8 := hr.word2 1 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 1 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 2 5 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extB13_10_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 10 3) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 13 by norm_num), sum_support hr.V_zero (show 3 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.dense
  have t4 := hr.word2 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 0 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 0 6 (by norm_num) (by norm_num)
  have t7 := hr.word2 1 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 1 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 2 5 (by norm_num) (by norm_num)
  have t11 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extB13_10_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 10 4) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 13 by norm_num), sum_support hr.V_zero (show 4 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.contain 0
  have t4 := hr.dense
  have t5 := hr.word2 0 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 1 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 4 4 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_10_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 10 5) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 13 by norm_num), sum_support hr.V_zero (show 5 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.contain 0
  have t4 := hr.word2 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 4 4 (by norm_num) (by norm_num)
  have t9 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extB13_10_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 10 6) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 13 by norm_num), sum_support hr.V_zero (show 6 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.contain 1
  have t4 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.half 2 5 (by norm_num) (by norm_num)
  have t6 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 4 4 (by norm_num) (by norm_num)
  have t9 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 6 3 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extB13_10_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 10 7) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 13 by norm_num), sum_support hr.V_zero (show 7 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.contain 1
  have t4 := hr.dense
  have t5 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 4 4 (by norm_num) (by norm_num)
  have t9 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 6 3 (by norm_num) (by norm_num)
  have t12 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_10_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 10 8) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 13 by norm_num), sum_support hr.V_zero (show 8 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 2
  have t2 := hr.contain 0
  have t3 := hr.contain 1
  have t4 := hr.dense
  have t5 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 8 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_10_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 10 9) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 13 by norm_num), sum_support hr.V_zero (show 9 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.dense
  have t4 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 8 2 (by norm_num) (by norm_num)
  have t12 := hr.pair 9 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_10_10 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 10 10) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 13 by norm_num), sum_support hr.V_zero (show 10 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.contain 1
  have t2 := hr.dense
  have t3 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 9 3 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 10 2 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 10 1 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_I10 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 13 d L V 10 R) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 10 := hr.hRI
  have hRm : R < 12 := hr.hRm
  interval_cases R
  exacts [extB13_10_0 hr, extB13_10_1 hr, extB13_10_2 hr, extB13_10_3 hr, extB13_10_4 hr, extB13_10_5 hr, extB13_10_6 hr, extB13_10_7 hr, extB13_10_8 hr, extB13_10_9 hr, extB13_10_10 hr]

theorem extB13_11_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 11 0) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 13 by norm_num), sum_support hr.V_zero (show 0 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL12 := hr.L_zero 12 (by norm_num)
  have t0 := hr.bm 2 10
  have t1 := hr.bm 3 9
  have t2 := hr.bm 4 8
  have t3 := hr.bm 5 7
  have t4 := hr.word2 0 1 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.half 0 6 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extB13_11_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 11 1) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 13 by norm_num), sum_support hr.V_zero (show 1 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL12 := hr.L_zero 12 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.bm 2 10
  have t2 := hr.bm 3 9
  have t3 := hr.bm 4 8
  have t4 := hr.word2 0 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.half 0 6 (by norm_num) (by norm_num)
  have t6 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extB13_11_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 11 2) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 13 by norm_num), sum_support hr.V_zero (show 2 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL12 := hr.L_zero 12 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 6
  have t3 := hr.bm 3 9
  have t4 := hr.word2 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.half 0 6 (by norm_num) (by norm_num)
  have t6 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 2 5 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem extB13_11_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 11 3) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 13 by norm_num), sum_support hr.V_zero (show 3 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 6
  have t4 := hr.word2 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.half 0 6 (by norm_num) (by norm_num)
  have t6 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 2 5 (by norm_num) (by norm_num)
  have t9 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extB13_11_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 11 4) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 13 by norm_num), sum_support hr.V_zero (show 4 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 6
  have t4 := hr.dense
  have t5 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 2 5 (by norm_num) (by norm_num)
  have t9 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 4 4 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extB13_11_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 11 5) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 13 by norm_num), sum_support hr.V_zero (show 5 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.contain 0
  have t4 := hr.dense
  have t5 := hr.word2 0 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 2 5 (by norm_num) (by norm_num)
  have t9 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 4 4 (by norm_num) (by norm_num)
  have t12 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_11_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 11 6) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 13 by norm_num), sum_support hr.V_zero (show 6 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.dense
  have t4 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 2 5 (by norm_num) (by norm_num)
  have t7 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 4 4 (by norm_num) (by norm_num)
  have t10 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 6 3 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_11_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 11 7) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 13 by norm_num), sum_support hr.V_zero (show 7 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.dense
  have t4 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 4 4 (by norm_num) (by norm_num)
  have t9 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 6 3 (by norm_num) (by norm_num)
  have t12 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_11_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 11 8) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 13 by norm_num), sum_support hr.V_zero (show 8 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.dense
  have t3 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 6 3 (by norm_num) (by norm_num)
  have t10 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 8 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_11_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 11 9) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 13 by norm_num), sum_support hr.V_zero (show 9 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.dense
  have t3 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 8 2 (by norm_num) (by norm_num)
  have t12 := hr.pair 9 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_11_10 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 11 10) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 13 by norm_num), sum_support hr.V_zero (show 10 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.dense
  have t2 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 9 3 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 10 2 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 10 1 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_11_11 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 11 11) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 13 by norm_num), sum_support hr.V_zero (show 11 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.dense
  have t2 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 9 3 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 10 2 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 11 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_I11 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 13 d L V 11 R) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 11 := hr.hRI
  have hRm : R < 12 := hr.hRm
  interval_cases R
  exacts [extB13_11_0 hr, extB13_11_1 hr, extB13_11_2 hr, extB13_11_3 hr, extB13_11_4 hr, extB13_11_5 hr, extB13_11_6 hr, extB13_11_7 hr, extB13_11_8 hr, extB13_11_9 hr, extB13_11_10 hr, extB13_11_11 hr]

theorem extB13_12_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 12 0) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 13 by norm_num), sum_support hr.V_zero (show 0 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 4
  have t4 := hr.Lmon 6
  have t5 := hr.Lmon 7
  have t6 := hr.Lmon 8
  have t7 := hr.Lmon 9
  have t8 := hr.Lmon 10
  have t9 := hr.V_nonneg 0
  have t10 := hr.pair 0 12 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 0 2 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 0 6 (by norm_num) (by norm_num)
  have t13 := hr.cut 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extB13_12_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 12 1) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 13 by norm_num), sum_support hr.V_zero (show 1 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 4
  have t4 := hr.Lmon 6
  have t5 := hr.Lmon 7
  have t6 := hr.Lmon 8
  have t7 := hr.V_nonneg 0
  have t8 := hr.pair 0 12 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 0 2 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 0 6 (by norm_num) (by norm_num)
  have t11 := hr.cut 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_12_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 12 2) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 13 by norm_num), sum_support hr.V_zero (show 2 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 6
  have t4 := hr.Lmon 7
  have t5 := hr.Lmon 8
  have t6 := hr.Lmon 11
  have t7 := hr.V_nonneg 1
  have t8 := hr.pair 0 12 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 0 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 0 6 (by norm_num) (by norm_num)
  have t11 := hr.cut 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.half 2 5 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem extB13_12_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 12 3) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 13 by norm_num), sum_support hr.V_zero (show 3 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 6
  have t4 := hr.Lmon 7
  have t5 := hr.pair 0 12 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 0 6 (by norm_num) (by norm_num)
  have t7 := hr.cut 0 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 2 5 (by norm_num) (by norm_num)
  have t11 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extB13_12_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 12 4) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 13 by norm_num), sum_support hr.V_zero (show 4 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 6
  have t4 := hr.dense
  have t5 := hr.pair 0 12 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 0 6 (by norm_num) (by norm_num)
  have t7 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 2 5 (by norm_num) (by norm_num)
  have t10 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 4 4 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_12_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 12 5) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 13 by norm_num), sum_support hr.V_zero (show 5 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.dense
  have t4 := hr.pair 0 12 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.half 0 6 (by norm_num) (by norm_num)
  have t6 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 2 5 (by norm_num) (by norm_num)
  have t9 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 4 4 (by norm_num) (by norm_num)
  have t12 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_12_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 12 6) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 13 by norm_num), sum_support hr.V_zero (show 6 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.dense
  have t3 := hr.pair 0 12 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 2 5 (by norm_num) (by norm_num)
  have t7 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 4 4 (by norm_num) (by norm_num)
  have t10 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 6 3 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_12_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 12 7) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 13 by norm_num), sum_support hr.V_zero (show 7 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.dense
  have t3 := hr.pair 0 12 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 4 4 (by norm_num) (by norm_num)
  have t9 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 6 3 (by norm_num) (by norm_num)
  have t12 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_12_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 12 8) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 13 by norm_num), sum_support hr.V_zero (show 8 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.pair 0 12 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 6 3 (by norm_num) (by norm_num)
  have t10 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 8 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_12_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 12 9) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 13 by norm_num), sum_support hr.V_zero (show 9 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.pair 0 12 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 8 2 (by norm_num) (by norm_num)
  have t12 := hr.pair 9 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_12_10 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 12 10) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 13 by norm_num), sum_support hr.V_zero (show 10 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.dense
  have t1 := hr.pair 0 12 (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 9 3 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 10 2 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 10 1 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_12_11 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 13 d L V 12 11) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 13 by norm_num), sum_support hr.V_zero (show 11 < 13 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.dense
  have t1 := hr.pair 0 12 (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.pair 1 11 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 10 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 9 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 8 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 7 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 6 6 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 7 5 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 8 4 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 9 3 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 10 2 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 11 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extB13_I12 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 13 d L V 12 R) :
    ∑ i ∈ Finset.range 13, (L i + V i) ≤ 13 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 12 := hr.hRI
  have hRm : R < 12 := hr.hRm
  interval_cases R
  exacts [extB13_12_0 hr, extB13_12_1 hr, extB13_12_2 hr, extB13_12_3 hr, extB13_12_4 hr, extB13_12_5 hr, extB13_12_6 hr, extB13_12_7 hr, extB13_12_8 hr, extB13_12_9 hr, extB13_12_10 hr, extB13_12_11 hr]

end Leanify.Extension
end

section
-- from `Leanify.Extension.Data.B13`
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

namespace Leanify.Extension

theorem extArithB_13 : ExtArithB 13 := by
  intro d L V I R hr
  have hI : I ≤ 12 := by have := hr.hI; omega
  interval_cases I
  exacts [extB13_I0 hr, extB13_I1 hr, extB13_I2 hr, extB13_I3 hr, extB13_I4 hr, extB13_I5 hr, extB13_I6 hr, extB13_I7 hr, extB13_I8 hr, extB13_I9 hr, extB13_I10 hr, extB13_I11 hr, extB13_I12 hr]

end Leanify.Extension
end

section
-- from `Leanify.Extension.Data.B17_1`
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

namespace Leanify.Extension

theorem extB17_15_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 15 0) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 17 by norm_num), sum_support hr.V_zero (show 0 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL16 := hr.L_zero 16 (by norm_num)
  have t0 := hr.bm 1 15
  have t1 := hr.bm 2 14
  have t2 := hr.bm 4 12
  have t3 := hr.bm 5 11
  have t4 := hr.bm 6 10
  have t5 := hr.bm 7 9
  have t6 := hr.word2 0 3 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 0 8 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extB17_15_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 15 1) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 17 by norm_num), sum_support hr.V_zero (show 1 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL16 := hr.L_zero 16 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.bm 2 14
  have t2 := hr.bm 4 12
  have t3 := hr.bm 5 11
  have t4 := hr.bm 6 10
  have t5 := hr.bm 7 9
  have t6 := hr.word2 0 3 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 0 8 (by norm_num) (by norm_num)
  have t8 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem extB17_15_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 15 2) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 17 by norm_num), sum_support hr.V_zero (show 2 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL16 := hr.L_zero 16 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 8
  have t3 := hr.bm 3 13
  have t4 := hr.bm 4 12
  have t5 := hr.bm 5 11
  have t6 := hr.word2 0 6 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 0 8 (by norm_num) (by norm_num)
  have t8 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 2 7 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extB17_15_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 15 3) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 17 by norm_num), sum_support hr.V_zero (show 3 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL16 := hr.L_zero 16 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 8
  have t4 := hr.bm 4 12
  have t5 := hr.bm 6 10
  have t6 := hr.word2 0 5 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 0 8 (by norm_num) (by norm_num)
  have t8 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 2 7 (by norm_num) (by norm_num)
  have t11 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extB17_15_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 15 4) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 17 by norm_num), sum_support hr.V_zero (show 4 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 3
  have t4 := hr.Lmon 8
  have t5 := hr.Lmon 9
  have t6 := hr.word2 0 5 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 0 8 (by norm_num) (by norm_num)
  have t8 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 2 7 (by norm_num) (by norm_num)
  have t11 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.half 4 6 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extB17_15_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 15 5) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 17 by norm_num), sum_support hr.V_zero (show 5 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 3
  have t4 := hr.Lmon 4
  have t5 := hr.Lmon 8
  have t6 := hr.Lmon 9
  have t7 := hr.word2 0 7 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 0 8 (by norm_num) (by norm_num)
  have t9 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.half 4 6 (by norm_num) (by norm_num)
  have t14 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem extB17_15_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 15 6) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 17 by norm_num), sum_support hr.V_zero (show 6 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 3
  have t4 := hr.dense
  have t5 := hr.word2 0 7 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 0 8 (by norm_num) (by norm_num)
  have t7 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 4 6 (by norm_num) (by norm_num)
  have t12 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.half 6 5 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem extB17_15_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 15 7) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 17 by norm_num), sum_support hr.V_zero (show 7 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 3
  have t4 := hr.contain 0
  have t5 := hr.dense
  have t6 := hr.word2 0 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 2 7 (by norm_num) (by norm_num)
  have t10 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 4 6 (by norm_num) (by norm_num)
  have t13 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.half 6 5 (by norm_num) (by norm_num)
  have t16 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extB17_15_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 15 8) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 17 by norm_num), sum_support hr.V_zero (show 8 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.contain 0
  have t4 := hr.dense
  have t5 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 2 7 (by norm_num) (by norm_num)
  have t8 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 4 6 (by norm_num) (by norm_num)
  have t11 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.half 6 5 (by norm_num) (by norm_num)
  have t14 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.half 8 4 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extB17_15_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 15 9) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 17 by norm_num), sum_support hr.V_zero (show 9 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.contain 0
  have t4 := hr.dense
  have t5 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 4 6 (by norm_num) (by norm_num)
  have t10 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 6 5 (by norm_num) (by norm_num)
  have t13 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.half 8 4 (by norm_num) (by norm_num)
  have t16 := hr.pair 9 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extB17_15_10 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 15 10) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 17 by norm_num), sum_support hr.V_zero (show 10 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.dense
  have t4 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 6 5 (by norm_num) (by norm_num)
  have t11 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.half 8 4 (by norm_num) (by norm_num)
  have t14 := hr.pair 9 7 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 10 6 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.half 10 3 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extB17_15_11 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 15 11) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 17 by norm_num), sum_support hr.V_zero (show 11 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.dense
  have t4 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 8 4 (by norm_num) (by norm_num)
  have t13 := hr.pair 9 7 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 10 6 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.half 10 3 (by norm_num) (by norm_num)
  have t16 := hr.pair 11 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extB17_15_12 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 15 12) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 17 by norm_num), sum_support hr.V_zero (show 12 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 2
  have t2 := hr.contain 0
  have t3 := hr.dense
  have t4 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 9 7 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 10 6 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 11 5 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 12 4 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.half 12 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extB17_15_13 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 15 13) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 17 by norm_num), sum_support hr.V_zero (show 13 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.dense
  have t3 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 9 7 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 10 6 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 11 5 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 12 4 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.half 12 2 (by norm_num) (by norm_num)
  have t16 := hr.pair 13 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extB17_15_14 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 15 14) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 17 by norm_num), sum_support hr.V_zero (show 14 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.dense
  have t2 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 9 7 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 10 6 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 11 5 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 12 4 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 13 3 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 14 2 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.half 14 1 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extB17_15_15 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 15 15) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 17 by norm_num), sum_support hr.V_zero (show 15 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.dense
  have t2 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 9 7 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 10 6 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 11 5 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 12 4 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 13 3 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 14 2 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.pair 15 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extB17_I15 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 17 d L V 15 R) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 15 := hr.hRI
  have hRm : R < 16 := hr.hRm
  interval_cases R
  exacts [extB17_15_0 hr, extB17_15_1 hr, extB17_15_2 hr, extB17_15_3 hr, extB17_15_4 hr, extB17_15_5 hr, extB17_15_6 hr, extB17_15_7 hr, extB17_15_8 hr, extB17_15_9 hr, extB17_15_10 hr, extB17_15_11 hr, extB17_15_12 hr, extB17_15_13 hr, extB17_15_14 hr, extB17_15_15 hr]

theorem extB17_16_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 16 0) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 16 < 17 by norm_num), sum_support hr.V_zero (show 0 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 3
  have t4 := hr.Lmon 6
  have t5 := hr.Lmon 8
  have t6 := hr.Lmon 9
  have t7 := hr.Lmon 10
  have t8 := hr.Lmon 11
  have t9 := hr.Lmon 12
  have t10 := hr.Lmon 13
  have t11 := hr.V_nonneg 0
  have t12 := hr.pair 0 16 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 0 1 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 0 3 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.word2 0 5 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.half 0 8 (by norm_num) (by norm_num)
  have t17 := hr.cut 0 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17
  linarith

theorem extB17_16_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 16 1) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 16 < 17 by norm_num), sum_support hr.V_zero (show 1 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 3
  have t4 := hr.Lmon 6
  have t5 := hr.Lmon 8
  have t6 := hr.Lmon 9
  have t7 := hr.Lmon 10
  have t8 := hr.Lmon 11
  have t9 := hr.Lmon 12
  have t10 := hr.V_nonneg 0
  have t11 := hr.pair 0 16 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 0 2 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 0 3 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.half 0 8 (by norm_num) (by norm_num)
  have t15 := hr.cut 0 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.cut 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17
  linarith

theorem extB17_16_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 16 2) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 16 < 17 by norm_num), sum_support hr.V_zero (show 2 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 8
  have t4 := hr.Lmon 9
  have t5 := hr.Lmon 10
  have t6 := hr.Lmon 11
  have t7 := hr.Lmon 12
  have t8 := hr.V_nonneg 0
  have t9 := hr.pair 0 16 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 0 4 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 0 8 (by norm_num) (by norm_num)
  have t12 := hr.cut 0 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.cut 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.half 2 7 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extB17_16_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 16 3) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 16 < 17 by norm_num), sum_support hr.V_zero (show 3 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 3
  have t4 := hr.Lmon 8
  have t5 := hr.Lmon 9
  have t6 := hr.Lmon 10
  have t7 := hr.Lmon 11
  have t8 := hr.V_nonneg 1
  have t9 := hr.pair 0 16 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 0 8 (by norm_num) (by norm_num)
  have t11 := hr.cut 0 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 1 4 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.cut 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.half 2 7 (by norm_num) (by norm_num)
  have t17 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17
  linarith

theorem extB17_16_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 16 4) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 16 < 17 by norm_num), sum_support hr.V_zero (show 4 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 3
  have t4 := hr.Lmon 8
  have t5 := hr.Lmon 9
  have t6 := hr.Lmon 10
  have t7 := hr.pair 0 16 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 0 8 (by norm_num) (by norm_num)
  have t9 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.cut 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 2 7 (by norm_num) (by norm_num)
  have t13 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.half 4 6 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem extB17_16_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 16 5) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 16 < 17 by norm_num), sum_support hr.V_zero (show 5 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 3
  have t4 := hr.Lmon 4
  have t5 := hr.Lmon 8
  have t6 := hr.Lmon 9
  have t7 := hr.pair 0 16 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 0 8 (by norm_num) (by norm_num)
  have t9 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 2 7 (by norm_num) (by norm_num)
  have t12 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.half 4 6 (by norm_num) (by norm_num)
  have t15 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem extB17_16_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 16 6) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 16 < 17 by norm_num), sum_support hr.V_zero (show 6 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 3
  have t4 := hr.Lmon 8
  have t5 := hr.dense
  have t6 := hr.pair 0 16 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 0 8 (by norm_num) (by norm_num)
  have t8 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 2 7 (by norm_num) (by norm_num)
  have t11 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.half 4 6 (by norm_num) (by norm_num)
  have t14 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.half 6 5 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extB17_16_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 16 7) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 16 < 17 by norm_num), sum_support hr.V_zero (show 7 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 3
  have t4 := hr.Lmon 7
  have t5 := hr.dense
  have t6 := hr.pair 0 16 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 2 7 (by norm_num) (by norm_num)
  have t10 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 4 6 (by norm_num) (by norm_num)
  have t13 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.half 6 5 (by norm_num) (by norm_num)
  have t16 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extB17_16_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 16 8) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 16 < 17 by norm_num), sum_support hr.V_zero (show 8 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.dense
  have t4 := hr.pair 0 16 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.half 2 7 (by norm_num) (by norm_num)
  have t8 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 4 6 (by norm_num) (by norm_num)
  have t11 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.half 6 5 (by norm_num) (by norm_num)
  have t14 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.half 8 4 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extB17_16_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 16 9) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 16 < 17 by norm_num), sum_support hr.V_zero (show 9 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 4
  have t4 := hr.dense
  have t5 := hr.pair 0 16 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 4 6 (by norm_num) (by norm_num)
  have t11 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.half 8 4 (by norm_num) (by norm_num)
  have t16 := hr.pair 9 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extB17_16_10 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 16 10) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 16 < 17 by norm_num), sum_support hr.V_zero (show 10 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 3
  have t3 := hr.dense
  have t4 := hr.pair 0 16 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 6 5 (by norm_num) (by norm_num)
  have t12 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 9 7 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 10 6 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.half 10 3 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extB17_16_11 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 16 11) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 16 < 17 by norm_num), sum_support hr.V_zero (show 11 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 3
  have t3 := hr.dense
  have t4 := hr.pair 0 16 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 9 7 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 10 6 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.half 10 3 (by norm_num) (by norm_num)
  have t16 := hr.pair 11 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extB17_16_12 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 16 12) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 16 < 17 by norm_num), sum_support hr.V_zero (show 12 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 2
  have t2 := hr.dense
  have t3 := hr.pair 0 16 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 9 7 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 10 6 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 11 5 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 12 4 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.half 12 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extB17_16_13 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 16 13) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 16 < 17 by norm_num), sum_support hr.V_zero (show 13 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.pair 0 16 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 9 7 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 10 6 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 11 5 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 12 4 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.half 12 2 (by norm_num) (by norm_num)
  have t16 := hr.pair 13 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extB17_16_14 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 16 14) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 16 < 17 by norm_num), sum_support hr.V_zero (show 14 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.dense
  have t1 := hr.pair 0 16 (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 9 7 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 10 6 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 11 5 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 12 4 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 13 3 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 14 2 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.half 14 1 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extB17_16_15 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 17 d L V 16 15) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 16 < 17 by norm_num), sum_support hr.V_zero (show 15 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.dense
  have t1 := hr.pair 0 16 (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 9 7 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 10 6 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 11 5 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 12 4 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 13 3 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 14 2 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.pair 15 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extB17_I16 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 17 d L V 16 R) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 16 := hr.hRI
  have hRm : R < 16 := hr.hRm
  interval_cases R
  exacts [extB17_16_0 hr, extB17_16_1 hr, extB17_16_2 hr, extB17_16_3 hr, extB17_16_4 hr, extB17_16_5 hr, extB17_16_6 hr, extB17_16_7 hr, extB17_16_8 hr, extB17_16_9 hr, extB17_16_10 hr, extB17_16_11 hr, extB17_16_12 hr, extB17_16_13 hr, extB17_16_14 hr, extB17_16_15 hr]

end Leanify.Extension
end

section
-- from `Leanify.Extension.Data.B17`
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

namespace Leanify.Extension

theorem extArithB_17 : ExtArithB 17 := by
  intro d L V I R hr
  have hI : I ≤ 16 := by have := hr.hI; omega
  interval_cases I
  exacts [extB17_I0 hr, extB17_I1 hr, extB17_I2 hr, extB17_I3 hr, extB17_I4 hr, extB17_I5 hr, extB17_I6 hr, extB17_I7 hr, extB17_I8 hr, extB17_I9 hr, extB17_I10 hr, extB17_I11 hr, extB17_I12 hr, extB17_I13 hr, extB17_I14 hr, extB17_I15 hr, extB17_I16 hr]

end Leanify.Extension
end

section
-- from `Leanify.Extension.ArithAll`
set_option autoImplicit false

namespace Leanify.Extension

theorem extArithA_all (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : ExtArithA p := by
  by_cases h19 : 19 ≤ p
  · intro d L V I R hr
    exact arith_of_coarse (Tf := fun d => (8 * d - 1) / 10) (Hf := fun d => (5 * d - 1) / 6)
      (fun d L V I R hr => by have := coarseA_30_18 d L V I R hr; push_cast at this ⊢; exact this)
      h19 d L V I R hr
  · interval_cases p <;> norm_num at hp
    exacts [extArithA_5, extArithA_7, extArithA_11, extArithA_13, extArithA_17]

theorem extArithB_all (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : ExtArithB p := by
  by_cases h19 : 19 ≤ p
  · intro d L V I R hr
    exact arith_of_coarse (Tf := fun d => 2 * d - 2 / 3) (Hf := fun d => 11 * d / 10 - 3 / 10)
      (fun d L V I R hr => by have := coarseB_30_18 d L V I R hr; push_cast at this ⊢; exact this)
      h19 d L V I R hr
  · interval_cases p <;> norm_num at hp
    exacts [extArithB_5, extArithB_7, extArithB_11, extArithB_13, extArithB_17]

end Leanify.Extension
end
