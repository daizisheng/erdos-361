import Erdos361.Layered.Upper.Lib.Extension.Rows

/-! merged module `Leanify.Extension.ArithAll_Mg1` (cj_cluster): `Leanify.Extension.Data.A17_0`, `Leanify.Extension.Data.A17_1`, `Leanify.Extension.Data.A17` -/

section
-- from `Leanify.Extension.Data.A17_0`
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

namespace Leanify.Extension

theorem extA17_0_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 0 0) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 0 < 17 by norm_num), sum_support hr.V_zero (show 0 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  norm_num at t0 t1
  linarith

theorem extA17_I0 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 17 d L V 0 R) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 0 := hr.hRI
  have hRm : R < 16 := hr.hRm
  interval_cases R
  exacts [extA17_0_0 hr]

theorem extA17_1_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 1 0) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 1 < 17 by norm_num), sum_support hr.V_zero (show 0 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 1
  norm_num at t0 t1
  linarith

theorem extA17_1_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 1 1) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 1 < 17 by norm_num), sum_support hr.V_zero (show 1 < 17 by norm_num)]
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

theorem extA17_I1 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 17 d L V 1 R) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 1 := hr.hRI
  have hRm : R < 16 := hr.hRm
  interval_cases R
  exacts [extA17_1_0 hr, extA17_1_1 hr]

theorem extA17_2_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 2 0) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 17 by norm_num), sum_support hr.V_zero (show 0 < 17 by norm_num)]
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

theorem extA17_2_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 2 1) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 17 by norm_num), sum_support hr.V_zero (show 1 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 2
  have t2 := hr.safeBM 1 1
  norm_num at t0 t1 t2
  linarith

theorem extA17_2_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 2 2) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 17 by norm_num), sum_support hr.V_zero (show 2 < 17 by norm_num)]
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

theorem extA17_I2 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 17 d L V 2 R) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 2 := hr.hRI
  have hRm : R < 16 := hr.hRm
  interval_cases R
  exacts [extA17_2_0 hr, extA17_2_1 hr, extA17_2_2 hr]

theorem extA17_3_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 3 0) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 17 by norm_num), sum_support hr.V_zero (show 0 < 17 by norm_num)]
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

theorem extA17_3_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 3 1) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 17 by norm_num), sum_support hr.V_zero (show 1 < 17 by norm_num)]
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

theorem extA17_3_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 3 2) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 17 by norm_num), sum_support hr.V_zero (show 2 < 17 by norm_num)]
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

theorem extA17_3_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 3 3) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 17 by norm_num), sum_support hr.V_zero (show 3 < 17 by norm_num)]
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

theorem extA17_I3 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 17 d L V 3 R) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 3 := hr.hRI
  have hRm : R < 16 := hr.hRm
  interval_cases R
  exacts [extA17_3_0 hr, extA17_3_1 hr, extA17_3_2 hr, extA17_3_3 hr]

theorem extA17_4_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 4 0) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 17 by norm_num), sum_support hr.V_zero (show 0 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL5 := hr.L_zero 5 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 4
  have t2 := hr.bm 2 3
  have t3 := hr.safeBM 0 1
  have t4 := hr.wordk 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem extA17_4_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 4 1) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 17 by norm_num), sum_support hr.V_zero (show 1 < 17 by norm_num)]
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
  have t4 := hr.wordk 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extA17_4_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 4 2) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 17 by norm_num), sum_support hr.V_zero (show 2 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL5 := hr.L_zero 5 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 3
  have t2 := hr.safeBM 0 3
  have t3 := hr.wordk 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.safeBM 1 2
  have t5 := hr.wordk 1 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 2 1
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extA17_4_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 4 3) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 17 by norm_num), sum_support hr.V_zero (show 3 < 17 by norm_num)]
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

theorem extA17_4_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 4 4) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 17 by norm_num), sum_support hr.V_zero (show 4 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.safeBM 1 4
  have t3 := hr.safeBM 2 3
  have t4 := hr.safeBM 3 2
  have t5 := hr.safeBM 4 1
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extA17_I4 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 17 d L V 4 R) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 4 := hr.hRI
  have hRm : R < 16 := hr.hRm
  interval_cases R
  exacts [extA17_4_0 hr, extA17_4_1 hr, extA17_4_2 hr, extA17_4_3 hr, extA17_4_4 hr]

theorem extA17_5_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 5 0) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 17 by norm_num), sum_support hr.V_zero (show 0 < 17 by norm_num)]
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
  have t6 := hr.wordk 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extA17_5_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 5 1) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 17 by norm_num), sum_support hr.V_zero (show 1 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL6 := hr.L_zero 6 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 5
  have t2 := hr.bm 2 4
  have t3 := hr.bm 3 3
  have t4 := hr.safeBM 0 2
  have t5 := hr.wordk 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 1 1
  have t7 := hr.wordk 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extA17_5_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 5 2) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 17 by norm_num), sum_support hr.V_zero (show 2 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL6 := hr.L_zero 6 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 4
  have t2 := hr.bm 3 3
  have t3 := hr.safeBM 0 3
  have t4 := hr.wordk 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 2
  have t6 := hr.wordk 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 2 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extA17_5_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 5 3) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 17 by norm_num), sum_support hr.V_zero (show 3 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL6 := hr.L_zero 6 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 3 3
  have t2 := hr.safeBM 0 4
  have t3 := hr.safeBM 1 3
  have t4 := hr.wordk 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 2 2
  have t6 := hr.safeBM 3 1
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem extA17_5_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 5 4) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 17 by norm_num), sum_support hr.V_zero (show 4 < 17 by norm_num)]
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

theorem extA17_5_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 5 5) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 17 by norm_num), sum_support hr.V_zero (show 5 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.contain 2
  have t2 := hr.contain 3
  have t3 := hr.contain 4
  have t4 := hr.contain 5
  have t5 := hr.bm 1 1
  have t6 := hr.bm 1 3
  have t7 := hr.bm 2 3
  have t8 := hr.safeBM 0 1
  have t9 := hr.wordk 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.wordk 4 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.wordk 4 6 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extA17_I5 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 17 d L V 5 R) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 5 := hr.hRI
  have hRm : R < 16 := hr.hRm
  interval_cases R
  exacts [extA17_5_0 hr, extA17_5_1 hr, extA17_5_2 hr, extA17_5_3 hr, extA17_5_4 hr, extA17_5_5 hr]

theorem extA17_6_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 6 0) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 17 by norm_num), sum_support hr.V_zero (show 0 < 17 by norm_num)]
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
  have t5 := hr.wordk 0 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem extA17_6_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 6 1) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 17 by norm_num), sum_support hr.V_zero (show 1 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL7 := hr.L_zero 7 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 6
  have t2 := hr.bm 2 3
  have t3 := hr.safeBM 0 2
  have t4 := hr.wordk 0 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.wordk 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 1 1
  have t7 := hr.wordk 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.wordk 1 5 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem extA17_6_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 6 2) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 17 by norm_num), sum_support hr.V_zero (show 2 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL7 := hr.L_zero 7 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.bm 1 6
  have t1 := hr.bm 3 4
  have t2 := hr.safeBM 0 3
  have t3 := hr.wordk 0 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.wordk 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 2
  have t6 := hr.wordk 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.wordk 1 5 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 2 1
  have t9 := hr.wordk 2 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extA17_6_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 6 3) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 17 by norm_num), sum_support hr.V_zero (show 3 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 4
  have t2 := hr.wordk 0 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.wordk 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.safeBM 1 3
  have t5 := hr.wordk 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.wordk 1 5 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 2 2
  have t8 := hr.safeBM 3 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem extA17_6_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 6 4) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 17 by norm_num), sum_support hr.V_zero (show 4 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.L_nonneg 6
  have t1 := hr.bm 1 2
  have t2 := hr.safeBM 0 3
  have t3 := hr.safeBM 0 5
  have t4 := hr.wordk 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 4
  have t6 := hr.wordk 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 2 3
  have t8 := hr.safeBM 3 1
  have t9 := hr.safeBM 3 2
  have t10 := hr.safeBM 4 1
  have t11 := hr.word2 4 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extA17_6_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 6 5) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 17 by norm_num), sum_support hr.V_zero (show 5 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.L_nonneg 6
  have t5 := hr.bm 2 3
  have t6 := hr.wordk 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.wordk 2 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 3 1
  have t9 := hr.safeBM 3 3
  have t10 := hr.word2 4 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.wordk 4 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 5 1
  have t13 := hr.word2 5 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extA17_6_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 6 6) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 17 by norm_num), sum_support hr.V_zero (show 6 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 2
  have t3 := hr.contain 3
  have t4 := hr.contain 6
  have t5 := hr.bm 1 2
  have t6 := hr.bm 2 3
  have t7 := hr.bm 2 4
  have t8 := hr.safeBM 1 1
  have t9 := hr.wordk 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 3 4
  have t11 := hr.word2 4 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 5 1
  have t13 := hr.safeBM 5 2
  have t14 := hr.word2 5 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem extA17_I6 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 17 d L V 6 R) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 6 := hr.hRI
  have hRm : R < 16 := hr.hRm
  interval_cases R
  exacts [extA17_6_0 hr, extA17_6_1 hr, extA17_6_2 hr, extA17_6_3 hr, extA17_6_4 hr, extA17_6_5 hr, extA17_6_6 hr]

theorem extA17_7_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 7 0) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 17 by norm_num), sum_support hr.V_zero (show 0 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL8 := hr.L_zero 8 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.Lmon 6
  have t1 := hr.boxL 0
  have t2 := hr.bm 1 7
  have t3 := hr.bm 2 2
  have t4 := hr.bm 3 5
  have t5 := hr.safeBM 0 1
  have t6 := hr.wordk 0 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.wordk 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extA17_7_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 7 1) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 17 by norm_num), sum_support hr.V_zero (show 1 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL8 := hr.L_zero 8 (by norm_num)
  have zL9 := hr.L_zero 9 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.bm 1 7
  have t1 := hr.bm 2 7
  have t2 := hr.bm 4 4
  have t3 := hr.safeBM 0 2
  have t4 := hr.wordk 0 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.wordk 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 1 1
  have t7 := hr.wordk 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.wordk 1 5 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem extA17_7_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 7 2) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 17 by norm_num), sum_support hr.V_zero (show 2 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.bm 1 6
  have t2 := hr.bm 2 5
  have t3 := hr.bm 3 4
  have t4 := hr.safeBM 0 3
  have t5 := hr.wordk 0 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.wordk 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 1 2
  have t8 := hr.wordk 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extA17_7_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 7 3) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 17 by norm_num), sum_support hr.V_zero (show 3 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.L_nonneg 7
  have t2 := hr.bm 2 3
  have t3 := hr.safeBM 0 4
  have t4 := hr.safeBM 1 3
  have t5 := hr.wordk 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 2 2
  have t7 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 3 6 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem extA17_7_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 7 4) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 17 by norm_num), sum_support hr.V_zero (show 4 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.L_nonneg 7
  have t3 := hr.safeBM 0 2
  have t4 := hr.safeBM 0 5
  have t5 := hr.safeBM 1 2
  have t6 := hr.safeBM 1 4
  have t7 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 3 2
  have t9 := hr.word2 3 6 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 4 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 4 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.cut 4 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.cut 4 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extA17_7_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 7 5) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 17 by norm_num), sum_support hr.V_zero (show 5 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.L_nonneg 7
  have t3 := hr.safeBM 0 2
  have t4 := hr.safeBM 0 6
  have t5 := hr.safeBM 1 3
  have t6 := hr.safeBM 1 5
  have t7 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 3 2
  have t9 := hr.safeBM 3 3
  have t10 := hr.safeBM 4 2
  have t11 := hr.word2 4 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 5 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 5 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extA17_7_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 7 6) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 17 by norm_num), sum_support hr.V_zero (show 6 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 3
  have t4 := hr.L_nonneg 7
  have t5 := hr.bm 1 4
  have t6 := hr.safeBM 1 1
  have t7 := hr.safeBM 1 6
  have t8 := hr.wordk 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 2 1
  have t10 := hr.safeBM 2 4
  have t11 := hr.safeBM 4 3
  have t12 := hr.word2 4 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 5 2
  have t14 := hr.word2 6 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem extA17_7_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 7 7) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 17 by norm_num), sum_support hr.V_zero (show 7 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL8 := hr.L_zero 8 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.contain 3
  have t5 := hr.bm 1 3
  have t6 := hr.bm 1 4
  have t7 := hr.bm 2 2
  have t8 := hr.bm 2 6
  have t9 := hr.safeBM 1 6
  have t10 := hr.safeBM 4 3
  have t11 := hr.safeBM 4 4
  have t12 := hr.word2 4 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 5 3
  have t14 := hr.word2 6 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.word2 7 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.word2 7 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extA17_I7 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 17 d L V 7 R) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 7 := hr.hRI
  have hRm : R < 16 := hr.hRm
  interval_cases R
  exacts [extA17_7_0 hr, extA17_7_1 hr, extA17_7_2 hr, extA17_7_3 hr, extA17_7_4 hr, extA17_7_5 hr, extA17_7_6 hr, extA17_7_7 hr]

theorem extA17_8_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 8 0) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 17 by norm_num), sum_support hr.V_zero (show 0 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL9 := hr.L_zero 9 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.V_nonneg 0
  have t2 := hr.bm 1 7
  have t3 := hr.bm 2 6
  have t4 := hr.bm 2 7
  have t5 := hr.bm 3 5
  have t6 := hr.word2 0 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.cut 0 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.cut 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem extA17_8_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 8 1) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 17 by norm_num), sum_support hr.V_zero (show 1 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.L_nonneg 8
  have t2 := hr.bm 2 6
  have t3 := hr.bm 4 4
  have t4 := hr.word2 0 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 1 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.cut 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.cut 1 5 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extA17_8_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 8 2) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 17 by norm_num), sum_support hr.V_zero (show 2 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.L_nonneg 8
  have t3 := hr.bm 3 4
  have t4 := hr.safeBM 0 2
  have t5 := hr.safeBM 0 3
  have t6 := hr.word2 0 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.wordk 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 1 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.cut 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.cut 1 5 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 2 6 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA17_8_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 8 3) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 17 by norm_num), sum_support hr.V_zero (show 3 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.L_nonneg 8
  have t3 := hr.bm 2 4
  have t4 := hr.bm 3 3
  have t5 := hr.safeBM 0 4
  have t6 := hr.word2 0 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.wordk 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 1 3
  have t9 := hr.wordk 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 2 6 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 3 5 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 3 6 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extA17_8_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 8 4) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 17 by norm_num), sum_support hr.V_zero (show 4 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.L_nonneg 8
  have t4 := hr.word2 0 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 4
  have t6 := hr.word2 1 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 2 3
  have t8 := hr.safeBM 3 2
  have t9 := hr.word2 3 5 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 3 6 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 4 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 4 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 4 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extA17_8_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 8 5) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 17 by norm_num), sum_support hr.V_zero (show 5 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.L_nonneg 8
  have t3 := hr.bm 2 2
  have t4 := hr.safeBM 0 6
  have t5 := hr.safeBM 1 5
  have t6 := hr.word2 1 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 2 4
  have t8 := hr.word2 2 6 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 3 3
  have t10 := hr.word2 3 5 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 4 2
  have t12 := hr.word2 4 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 5 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 5 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem extA17_8_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 8 6) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 17 by norm_num), sum_support hr.V_zero (show 6 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 3
  have t4 := hr.L_nonneg 8
  have t5 := hr.word2 1 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 2 6 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 3 4
  have t9 := hr.safeBM 4 3
  have t10 := hr.word2 4 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 5 2
  have t12 := hr.word2 5 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 6 1
  have t14 := hr.word2 6 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.word2 6 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.word2 6 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extA17_8_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 8 7) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 17 by norm_num), sum_support hr.V_zero (show 7 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.Vmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 3
  have t3 := hr.L_nonneg 8
  have t4 := hr.safeBM 1 7
  have t5 := hr.safeBM 2 6
  have t6 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 3 5
  have t8 := hr.word2 4 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 5 3
  have t10 := hr.word2 5 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 6 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 7 1
  have t13 := hr.cut 7 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extA17_8_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 8 8) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 17 by norm_num), sum_support hr.V_zero (show 8 < 17 by norm_num)]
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
  have t7 := hr.contain 7
  have t8 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 3 6 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 5 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 5 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 6 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 8 1 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 8 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.word2 8 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.half 8 4 (by norm_num) (by norm_num)
  have t17 := hr.cut 8 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17
  linarith

theorem extA17_I8 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 17 d L V 8 R) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 8 := hr.hRI
  have hRm : R < 16 := hr.hRm
  interval_cases R
  exacts [extA17_8_0 hr, extA17_8_1 hr, extA17_8_2 hr, extA17_8_3 hr, extA17_8_4 hr, extA17_8_5 hr, extA17_8_6 hr, extA17_8_7 hr, extA17_8_8 hr]

theorem extA17_9_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 9 0) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 17 by norm_num), sum_support hr.V_zero (show 0 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.V_nonneg 0
  have t2 := hr.bm 2 2
  have t3 := hr.bm 3 5
  have t4 := hr.word2 0 7 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 0 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.cut 0 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.cut 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem extA17_9_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 9 1) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 17 by norm_num), sum_support hr.V_zero (show 1 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 5
  have t3 := hr.V_nonneg 1
  have t4 := hr.L_nonneg 9
  have t5 := hr.bm 2 3
  have t6 := hr.word2 0 7 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 0 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.cut 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 1 6 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 1 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.cut 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.cut 1 5 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA17_9_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 9 2) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 17 by norm_num), sum_support hr.V_zero (show 2 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.L_nonneg 9
  have t3 := hr.bm 3 6
  have t4 := hr.bm 4 4
  have t5 := hr.word2 0 7 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 0 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 1 6 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 1 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.cut 1 5 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 2 5 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA17_9_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 9 3) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 17 by norm_num), sum_support hr.V_zero (show 3 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.L_nonneg 9
  have t4 := hr.bm 3 6
  have t5 := hr.bm 4 4
  have t6 := hr.safeBM 0 4
  have t7 := hr.word2 0 7 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 0 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 1 3
  have t10 := hr.word2 1 6 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 2 5 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 3 4 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 3 6 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extA17_9_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 9 4) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 17 by norm_num), sum_support hr.V_zero (show 4 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.L_nonneg 9
  have t4 := hr.safeBM 0 5
  have t5 := hr.word2 0 7 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 1 4
  have t7 := hr.word2 1 6 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 2 6 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 3 2
  have t11 := hr.word2 3 4 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 3 5 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 3 6 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 4 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem extA17_9_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 9 5) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 17 by norm_num), sum_support hr.V_zero (show 5 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.L_nonneg 9
  have t4 := hr.safeBM 0 6
  have t5 := hr.safeBM 1 5
  have t6 := hr.word2 1 6 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 2 4
  have t8 := hr.word2 2 5 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 2 6 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 3 3
  have t12 := hr.safeBM 4 2
  have t13 := hr.word2 4 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 5 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.word2 5 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem extA17_9_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 9 6) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 17 by norm_num), sum_support hr.V_zero (show 6 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Vmon 0
  have t2 := hr.contain 0
  have t3 := hr.safeBM 1 6
  have t4 := hr.word2 1 6 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 1 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 2 5 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 2 6 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 3 4
  have t9 := hr.word2 3 5 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 3 6 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 4 3
  have t12 := hr.safeBM 5 2
  have t13 := hr.word2 5 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.safeBM 6 1
  have t15 := hr.word2 6 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem extA17_9_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 9 7) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 17 by norm_num), sum_support hr.V_zero (show 7 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.L_nonneg 9
  have t4 := hr.safeBM 2 6
  have t5 := hr.word2 3 4 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 4 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 5 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 6 2
  have t9 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem extA17_9_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 9 8) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 17 by norm_num), sum_support hr.V_zero (show 8 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.contain 4
  have t5 := hr.contain 5
  have t6 := hr.word2 3 6 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 6 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.cut 7 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 8 4 (by norm_num) (by norm_num)
  have t12 := hr.cut 8 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA17_9_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 9 9) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 17 by norm_num), sum_support hr.V_zero (show 9 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Vmon 1
  have t2 := hr.contain 0
  have t3 := hr.contain 1
  have t4 := hr.contain 3
  have t5 := hr.contain 4
  have t6 := hr.contain 5
  have t7 := hr.word2 2 6 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 6 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.cut 7 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 8 2 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.half 8 4 (by norm_num) (by norm_num)
  have t14 := hr.cut 8 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 9 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem extA17_I9 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 17 d L V 9 R) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 9 := hr.hRI
  have hRm : R < 16 := hr.hRm
  interval_cases R
  exacts [extA17_9_0 hr, extA17_9_1 hr, extA17_9_2 hr, extA17_9_3 hr, extA17_9_4 hr, extA17_9_5 hr, extA17_9_6 hr, extA17_9_7 hr, extA17_9_8 hr, extA17_9_9 hr]

theorem extA17_10_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 10 0) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 17 by norm_num), sum_support hr.V_zero (show 0 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL11 := hr.L_zero 11 (by norm_num)
  have zL12 := hr.L_zero 12 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.V_nonneg 0
  have t3 := hr.bm 2 2
  have t4 := hr.bm 2 10
  have t5 := hr.bm 3 3
  have t6 := hr.bm 5 5
  have t7 := hr.bm 5 6
  have t8 := hr.word2 0 6 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 0 7 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 0 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.cut 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extA17_10_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 10 1) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 17 by norm_num), sum_support hr.V_zero (show 1 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL11 := hr.L_zero 11 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.V_nonneg 1
  have t3 := hr.bm 2 3
  have t4 := hr.bm 2 9
  have t5 := hr.word2 0 6 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 0 7 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 0 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.cut 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 1 5 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 1 6 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 1 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.cut 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.cut 1 5 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extA17_10_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 10 2) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 17 by norm_num), sum_support hr.V_zero (show 2 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL11 := hr.L_zero 11 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.bm 3 3
  have t3 := hr.bm 4 6
  have t4 := hr.bm 4 7
  have t5 := hr.word2 0 6 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 0 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 1 5 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 1 6 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.cut 1 5 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 2 4 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 2 5 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA17_10_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 10 3) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 17 by norm_num), sum_support hr.V_zero (show 3 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL11 := hr.L_zero 11 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.dense
  have t3 := hr.bm 3 8
  have t4 := hr.bm 5 6
  have t5 := hr.safeBM 0 4
  have t6 := hr.word2 0 7 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 0 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 1 3
  have t9 := hr.word2 1 5 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 2 5 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 2 6 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 3 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 3 4 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem extA17_10_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 10 4) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 17 by norm_num), sum_support hr.V_zero (show 4 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.dense
  have t3 := hr.safeBM 0 5
  have t4 := hr.word2 0 6 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 0 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 1 4
  have t7 := hr.word2 1 5 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 2 3
  have t9 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 3 2
  have t11 := hr.word2 3 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 3 4 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 4 2 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 4 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.word2 4 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem extA17_10_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 10 5) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 17 by norm_num), sum_support hr.V_zero (show 5 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.safeBM 0 6
  have t3 := hr.word2 1 5 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 1 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 2 4
  have t6 := hr.word2 2 5 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 3 3
  have t8 := hr.word2 4 2 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 4 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 5 1
  have t11 := hr.word2 5 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 5 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA17_10_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 10 6) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 17 by norm_num), sum_support hr.V_zero (show 6 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.dense
  have t4 := hr.safeBM 1 6
  have t5 := hr.word2 1 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 2 5
  have t7 := hr.word2 2 6 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 3 4
  have t10 := hr.word2 3 4 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 4 3
  have t12 := hr.word2 5 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 5 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem extA17_10_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 10 7) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 17 by norm_num), sum_support hr.V_zero (show 7 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.contain 1
  have t4 := hr.L_nonneg 10
  have t5 := hr.safeBM 2 6
  have t6 := hr.word2 2 4 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 3 5
  have t9 := hr.word2 3 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 4 4
  have t11 := hr.word2 4 2 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 4 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 5 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 5 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extA17_10_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 10 8) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 17 by norm_num), sum_support hr.V_zero (show 8 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.contain 1
  have t4 := hr.contain 2
  have t5 := hr.contain 4
  have t6 := hr.L_nonneg 10
  have t7 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 3 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 5 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.half 8 4 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extA17_10_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 10 9) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 17 by norm_num), sum_support hr.V_zero (show 9 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.contain 1
  have t4 := hr.contain 2
  have t5 := hr.contain 4
  have t6 := hr.L_nonneg 10
  have t7 := hr.word2 3 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 5 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 8 4 (by norm_num) (by norm_num)
  have t13 := hr.pair 9 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extA17_10_10 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 10 10) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 17 by norm_num), sum_support hr.V_zero (show 10 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.contain 1
  have t4 := hr.contain 2
  have t5 := hr.contain 3
  have t6 := hr.contain 4
  have t7 := hr.contain 5
  have t8 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 6 5 (by norm_num) (by norm_num)
  have t10 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 8 4 (by norm_num) (by norm_num)
  have t13 := hr.pair 9 7 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 10 6 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.half 10 3 (by norm_num) (by norm_num)
  have t16 := hr.cut 10 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extA17_I10 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 17 d L V 10 R) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 10 := hr.hRI
  have hRm : R < 16 := hr.hRm
  interval_cases R
  exacts [extA17_10_0 hr, extA17_10_1 hr, extA17_10_2 hr, extA17_10_3 hr, extA17_10_4 hr, extA17_10_5 hr, extA17_10_6 hr, extA17_10_7 hr, extA17_10_8 hr, extA17_10_9 hr, extA17_10_10 hr]

theorem extA17_11_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 11 0) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 17 by norm_num), sum_support hr.V_zero (show 0 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL12 := hr.L_zero 12 (by norm_num)
  have zL13 := hr.L_zero 13 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.V_nonneg 0
  have t3 := hr.bm 2 10
  have t4 := hr.bm 3 3
  have t5 := hr.bm 3 10
  have t6 := hr.bm 6 6
  have t7 := hr.word2 0 5 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 0 6 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 0 7 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 0 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.cut 0 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extA17_11_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 11 1) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 17 by norm_num), sum_support hr.V_zero (show 1 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL12 := hr.L_zero 12 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.V_nonneg 1
  have t3 := hr.bm 2 10
  have t4 := hr.bm 3 9
  have t5 := hr.bm 5 7
  have t6 := hr.bm 6 6
  have t7 := hr.word2 0 6 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 0 7 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 0 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 1 4 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 1 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.cut 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.cut 1 5 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extA17_11_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 11 2) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 17 by norm_num), sum_support hr.V_zero (show 2 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL12 := hr.L_zero 12 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.bm 3 9
  have t3 := hr.bm 6 6
  have t4 := hr.word2 0 5 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 0 6 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 0 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 1 4 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 1 5 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 1 6 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.cut 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 2 3 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 2 4 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.half 2 7 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem extA17_11_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 11 3) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 17 by norm_num), sum_support hr.V_zero (show 3 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL12 := hr.L_zero 12 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.dense
  have t4 := hr.bm 5 7
  have t5 := hr.bm 6 6
  have t6 := hr.word2 0 5 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 0 7 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 0 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 1 4 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 1 5 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 2 3 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 2 4 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 2 6 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 3 4 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.word2 3 6 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem extA17_11_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 11 4) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 17 by norm_num), sum_support hr.V_zero (show 4 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.dense
  have t3 := hr.word2 0 5 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 0 6 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 1 5 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 1 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 2 3
  have t8 := hr.word2 2 3 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 2 4 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 3 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 3 4 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 3 5 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 4 2 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.word2 4 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.word2 4 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extA17_11_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 11 5) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 17 by norm_num), sum_support hr.V_zero (show 5 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.dense
  have t3 := hr.word2 0 6 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.word2 0 7 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 5
  have t6 := hr.word2 1 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 2 4
  have t8 := hr.word2 2 5 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 3 3
  have t10 := hr.word2 3 6 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 4 2 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 4 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 4 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem extA17_11_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 11 6) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 17 by norm_num), sum_support hr.V_zero (show 6 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.dense
  have t4 := hr.safeBM 1 6
  have t5 := hr.word2 1 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 2 5
  have t7 := hr.word2 2 6 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 3 4
  have t10 := hr.word2 4 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.half 6 5 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem extA17_11_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 11 7) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 17 by norm_num), sum_support hr.V_zero (show 7 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.contain 1
  have t4 := hr.L_nonneg 11
  have t5 := hr.word2 2 3 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 2 6 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 3 5 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 3 6 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 4 4
  have t11 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.half 6 5 (by norm_num) (by norm_num)
  have t14 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.cut 7 3 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem extA17_11_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 11 8) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 17 by norm_num), sum_support hr.V_zero (show 8 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.contain 0
  have t4 := hr.contain 1
  have t5 := hr.contain 2
  have t6 := hr.contain 4
  have t7 := hr.L_nonneg 11
  have t8 := hr.word2 2 3 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 3 6 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 6 5 (by norm_num) (by norm_num)
  have t13 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.half 8 4 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem extA17_11_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 11 9) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 17 by norm_num), sum_support hr.V_zero (show 9 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Vmon 1
  have t3 := hr.Lmon 2
  have t4 := hr.contain 0
  have t5 := hr.contain 1
  have t6 := hr.contain 4
  have t7 := hr.contain 8
  have t8 := hr.L_nonneg 10
  have t9 := hr.word2 3 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 3 5 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 4 6 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.word2 8 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.half 8 4 (by norm_num) (by norm_num)
  have t18 := hr.pair 9 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18
  linarith

theorem extA17_11_10 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 11 10) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 17 by norm_num), sum_support hr.V_zero (show 10 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.contain 1
  have t4 := hr.contain 2
  have t5 := hr.contain 3
  have t6 := hr.contain 4
  have t7 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 6 5 (by norm_num) (by norm_num)
  have t10 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 8 4 (by norm_num) (by norm_num)
  have t13 := hr.pair 9 7 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 10 6 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.half 10 3 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem extA17_11_11 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 11 11) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 17 by norm_num), sum_support hr.V_zero (show 11 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.contain 1
  have t4 := hr.contain 2
  have t5 := hr.contain 3
  have t6 := hr.contain 4
  have t7 := hr.dense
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

theorem extA17_I11 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 17 d L V 11 R) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 11 := hr.hRI
  have hRm : R < 16 := hr.hRm
  interval_cases R
  exacts [extA17_11_0 hr, extA17_11_1 hr, extA17_11_2 hr, extA17_11_3 hr, extA17_11_4 hr, extA17_11_5 hr, extA17_11_6 hr, extA17_11_7 hr, extA17_11_8 hr, extA17_11_9 hr, extA17_11_10 hr, extA17_11_11 hr]

theorem extA17_12_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 12 0) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 17 by norm_num), sum_support hr.V_zero (show 0 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL13 := hr.L_zero 13 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.V_nonneg 0
  have t3 := hr.bm 2 11
  have t4 := hr.bm 3 10
  have t5 := hr.bm 5 8
  have t6 := hr.word2 0 4 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 0 5 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 0 7 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 0 8 (by norm_num) (by norm_num)
  have t10 := hr.cut 0 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem extA17_12_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 12 1) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 17 by norm_num), sum_support hr.V_zero (show 1 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL13 := hr.L_zero 13 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 8
  have t3 := hr.V_nonneg 1
  have t4 := hr.bm 2 11
  have t5 := hr.bm 3 10
  have t6 := hr.bm 6 7
  have t7 := hr.word2 0 4 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 0 6 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 0 7 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 0 8 (by norm_num) (by norm_num)
  have t11 := hr.word2 1 3 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 1 4 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 1 5 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 1 6 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.cut 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem extA17_12_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 12 2) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 17 by norm_num), sum_support hr.V_zero (show 2 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL13 := hr.L_zero 13 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.dense
  have t3 := hr.bm 2 11
  have t4 := hr.bm 4 9
  have t5 := hr.bm 5 8
  have t6 := hr.word2 0 6 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 0 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 1 3 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 1 4 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 1 5 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 2 2 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 2 3 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 2 5 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 2 6 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.half 2 7 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem extA17_12_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 12 3) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 17 by norm_num), sum_support hr.V_zero (show 3 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL13 := hr.L_zero 13 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.dense
  have t3 := hr.bm 2 11
  have t4 := hr.bm 5 8
  have t5 := hr.word2 0 4 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 0 6 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 0 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 1 4 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 1 6 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 2 2 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 2 3 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 2 5 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 2 6 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.half 2 7 (by norm_num) (by norm_num)
  have t15 := hr.word2 3 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.word2 3 5 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extA17_12_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 12 4) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 17 by norm_num), sum_support hr.V_zero (show 4 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.dense
  have t4 := hr.word2 0 5 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 0 6 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 0 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 1 4 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 1 5 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 1 6 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 2 5 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 3 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 3 4 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.half 4 6 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem extA17_12_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 12 5) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 17 by norm_num), sum_support hr.V_zero (show 5 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.dense
  have t4 := hr.word2 0 6 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.word2 0 7 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 0 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 1 5
  have t8 := hr.word2 1 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 2 4 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 2 6 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 3 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 3 4 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 3 5 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extA17_12_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 12 6) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 17 by norm_num), sum_support hr.V_zero (show 6 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.contain 0
  have t4 := hr.dense
  have t5 := hr.safeBM 1 6
  have t6 := hr.word2 1 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 2 5
  have t8 := hr.word2 2 6 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 3 4 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.half 6 5 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem extA17_12_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 12 7) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 17 by norm_num), sum_support hr.V_zero (show 7 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 3
  have t4 := hr.contain 0
  have t5 := hr.contain 1
  have t6 := hr.word2 1 4 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 2 4 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 2 6 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 3 5 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 3 6 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 5 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.word2 6 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.half 6 5 (by norm_num) (by norm_num)
  have t18 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18
  linarith

theorem extA17_12_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 12 8) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 17 by norm_num), sum_support hr.V_zero (show 8 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.contain 0
  have t4 := hr.contain 1
  have t5 := hr.contain 2
  have t6 := hr.L_nonneg 12
  have t7 := hr.word2 2 2 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 3 6 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 6 5 (by norm_num) (by norm_num)
  have t13 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.half 8 4 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem extA17_12_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 12 9) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 17 by norm_num), sum_support hr.V_zero (show 9 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.contain 0
  have t4 := hr.contain 1
  have t5 := hr.contain 2
  have t6 := hr.contain 3
  have t7 := hr.word2 3 4 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 3 5 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 4 6 (by norm_num) (by norm_num)
  have t11 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 7 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.word2 8 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.half 8 4 (by norm_num) (by norm_num)
  have t18 := hr.pair 9 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18
  linarith

theorem extA17_12_10 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 12 10) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 17 by norm_num), sum_support hr.V_zero (show 10 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 3
  have t3 := hr.contain 0
  have t4 := hr.contain 1
  have t5 := hr.contain 2
  have t6 := hr.contain 3
  have t7 := hr.dense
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

theorem extA17_12_11 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 12 11) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 17 by norm_num), sum_support hr.V_zero (show 11 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Vmon 0
  have t2 := hr.Lmon 1
  have t3 := hr.Lmon 3
  have t4 := hr.contain 0
  have t5 := hr.contain 2
  have t6 := hr.contain 3
  have t7 := hr.dense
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

theorem extA17_12_12 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 12 12) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 17 by norm_num), sum_support hr.V_zero (show 12 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.contain 3
  have t5 := hr.dense
  have t6 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 9 7 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 10 6 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.half 10 3 (by norm_num) (by norm_num)
  have t14 := hr.pair 11 5 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 12 4 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.half 12 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extA17_I12 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 17 d L V 12 R) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 12 := hr.hRI
  have hRm : R < 16 := hr.hRm
  interval_cases R
  exacts [extA17_12_0 hr, extA17_12_1 hr, extA17_12_2 hr, extA17_12_3 hr, extA17_12_4 hr, extA17_12_5 hr, extA17_12_6 hr, extA17_12_7 hr, extA17_12_8 hr, extA17_12_9 hr, extA17_12_10 hr, extA17_12_11 hr, extA17_12_12 hr]

theorem extA17_13_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 13 0) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 17 by norm_num), sum_support hr.V_zero (show 0 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL14 := hr.L_zero 14 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 8
  have t3 := hr.Lmon 9
  have t4 := hr.V_nonneg 0
  have t5 := hr.bm 2 12
  have t6 := hr.bm 4 10
  have t7 := hr.bm 7 7
  have t8 := hr.word2 0 3 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 0 4 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 0 5 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 0 8 (by norm_num) (by norm_num)
  have t12 := hr.cut 0 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA17_13_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 13 1) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 17 by norm_num), sum_support hr.V_zero (show 1 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL14 := hr.L_zero 14 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 8
  have t2 := hr.dense
  have t3 := hr.bm 1 13
  have t4 := hr.bm 2 12
  have t5 := hr.bm 3 11
  have t6 := hr.bm 4 10
  have t7 := hr.bm 7 7
  have t8 := hr.word2 0 4 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 0 6 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 0 8 (by norm_num) (by norm_num)
  have t11 := hr.cut 0 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 1 2 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 1 3 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 1 4 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.word2 1 6 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.cut 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extA17_13_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 13 2) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 17 by norm_num), sum_support hr.V_zero (show 2 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL14 := hr.L_zero 14 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.dense
  have t2 := hr.bm 2 12
  have t3 := hr.bm 3 11
  have t4 := hr.bm 4 10
  have t5 := hr.bm 5 9
  have t6 := hr.word2 0 4 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 0 6 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 0 8 (by norm_num) (by norm_num)
  have t9 := hr.word2 1 2 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 1 3 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 1 4 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 2 1 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 2 5 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 2 6 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.half 2 7 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem extA17_13_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 13 3) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 17 by norm_num), sum_support hr.V_zero (show 3 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL14 := hr.L_zero 14 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.dense
  have t3 := hr.bm 2 12
  have t4 := hr.bm 5 9
  have t5 := hr.bm 6 8
  have t6 := hr.word2 0 4 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 0 6 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 0 8 (by norm_num) (by norm_num)
  have t9 := hr.word2 1 3 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 1 4 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 2 3 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 2 4 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 2 5 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.half 2 7 (by norm_num) (by norm_num)
  have t15 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem extA17_13_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 13 4) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 17 by norm_num), sum_support hr.V_zero (show 4 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL14 := hr.L_zero 14 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.dense
  have t4 := hr.bm 5 9
  have t5 := hr.word2 0 7 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 0 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 1 4 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 1 5 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 2 3 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 2 4 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 2 7 (by norm_num) (by norm_num)
  have t12 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.half 4 6 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem extA17_13_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 13 5) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 17 by norm_num), sum_support hr.V_zero (show 5 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 3
  have t4 := hr.dense
  have t5 := hr.word2 0 7 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 0 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 1 5 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 1 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 2 4
  have t10 := hr.word2 2 4 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 2 5 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.half 4 6 (by norm_num) (by norm_num)
  have t15 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem extA17_13_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 13 6) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 17 by norm_num), sum_support hr.V_zero (show 6 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 3
  have t4 := hr.contain 0
  have t5 := hr.dense
  have t6 := hr.word2 0 7 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 1 6 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 1 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 2 5 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 2 6 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.half 6 5 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extA17_13_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 13 7) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 17 by norm_num), sum_support hr.V_zero (show 7 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 3
  have t4 := hr.contain 0
  have t5 := hr.contain 1
  have t6 := hr.word2 1 4 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.word2 1 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.word2 2 6 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 4 6 (by norm_num) (by norm_num)
  have t13 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 5 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.half 6 5 (by norm_num) (by norm_num)
  have t17 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17
  linarith

theorem extA17_13_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 13 8) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 17 by norm_num), sum_support hr.V_zero (show 8 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.contain 0
  have t4 := hr.contain 1
  have t5 := hr.contain 2
  have t6 := hr.word2 2 7 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 4 6 (by norm_num) (by norm_num)
  have t10 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 6 5 (by norm_num) (by norm_num)
  have t13 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.half 8 4 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem extA17_13_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 13 9) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 17 by norm_num), sum_support hr.V_zero (show 9 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 5
  have t4 := hr.contain 0
  have t5 := hr.contain 1
  have t6 := hr.contain 2
  have t7 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 6 5 (by norm_num) (by norm_num)
  have t12 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.half 8 4 (by norm_num) (by norm_num)
  have t15 := hr.pair 9 7 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem extA17_13_10 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 13 10) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 17 by norm_num), sum_support hr.V_zero (show 10 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.contain 1
  have t4 := hr.contain 2
  have t5 := hr.dense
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

theorem extA17_13_11 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 13 11) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 17 by norm_num), sum_support hr.V_zero (show 11 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Vmon 0
  have t2 := hr.Lmon 1
  have t3 := hr.contain 0
  have t4 := hr.contain 2
  have t5 := hr.dense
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

theorem extA17_13_12 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 13 12) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 17 by norm_num), sum_support hr.V_zero (show 12 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.dense
  have t5 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 9 7 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 10 6 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.half 10 3 (by norm_num) (by norm_num)
  have t14 := hr.pair 11 5 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 12 4 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.half 12 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extA17_13_13 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 13 13) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 17 by norm_num), sum_support hr.V_zero (show 13 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.dense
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

theorem extA17_I13 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 17 d L V 13 R) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 13 := hr.hRI
  have hRm : R < 16 := hr.hRm
  interval_cases R
  exacts [extA17_13_0 hr, extA17_13_1 hr, extA17_13_2 hr, extA17_13_3 hr, extA17_13_4 hr, extA17_13_5 hr, extA17_13_6 hr, extA17_13_7 hr, extA17_13_8 hr, extA17_13_9 hr, extA17_13_10 hr, extA17_13_11 hr, extA17_13_12 hr, extA17_13_13 hr]

theorem extA17_14_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 14 0) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 17 by norm_num), sum_support hr.V_zero (show 0 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL15 := hr.L_zero 15 (by norm_num)
  have zL16 := hr.L_zero 16 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 6
  have t2 := hr.Lmon 8
  have t3 := hr.Lmon 9
  have t4 := hr.V_nonneg 0
  have t5 := hr.bm 1 14
  have t6 := hr.bm 2 13
  have t7 := hr.bm 3 12
  have t8 := hr.bm 3 13
  have t9 := hr.bm 4 11
  have t10 := hr.bm 5 10
  have t11 := hr.word2 0 2 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 0 3 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 0 4 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 0 5 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.half 0 8 (by norm_num) (by norm_num)
  have t16 := hr.cut 0 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extA17_14_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 14 1) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 17 by norm_num), sum_support hr.V_zero (show 1 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL15 := hr.L_zero 15 (by norm_num)
  have t0 := hr.Lmon 8
  have t1 := hr.Lmon 9
  have t2 := hr.dense
  have t3 := hr.bm 1 14
  have t4 := hr.bm 3 12
  have t5 := hr.bm 4 11
  have t6 := hr.bm 5 10
  have t7 := hr.word2 0 7 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 0 8 (by norm_num) (by norm_num)
  have t9 := hr.cut 0 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 1 2 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.cut 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extA17_14_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 14 2) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 17 by norm_num), sum_support hr.V_zero (show 2 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL15 := hr.L_zero 15 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 8
  have t3 := hr.dense
  have t4 := hr.bm 3 12
  have t5 := hr.bm 4 11
  have t6 := hr.bm 5 10
  have t7 := hr.bm 6 9
  have t8 := hr.word2 0 3 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 0 4 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 0 5 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 0 6 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 0 8 (by norm_num) (by norm_num)
  have t13 := hr.word2 1 2 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 1 5 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.half 2 7 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extA17_14_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 14 3) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 17 by norm_num), sum_support hr.V_zero (show 3 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL15 := hr.L_zero 15 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 8
  have t4 := hr.dense
  have t5 := hr.bm 4 11
  have t6 := hr.bm 5 10
  have t7 := hr.bm 6 9
  have t8 := hr.word2 0 4 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 0 5 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 0 6 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 0 8 (by norm_num) (by norm_num)
  have t12 := hr.word2 1 3 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 1 5 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.half 2 7 (by norm_num) (by norm_num)
  have t16 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extA17_14_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 14 4) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 17 by norm_num), sum_support hr.V_zero (show 4 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL15 := hr.L_zero 15 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.dense
  have t4 := hr.bm 5 10
  have t5 := hr.word2 0 7 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 0 8 (by norm_num) (by norm_num)
  have t7 := hr.word2 1 4 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 4 6 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem extA17_14_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 14 5) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 17 by norm_num), sum_support hr.V_zero (show 5 < 17 by norm_num)]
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
  have t7 := hr.word2 1 5 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 4 6 (by norm_num) (by norm_num)
  have t12 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA17_14_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 14 6) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 17 by norm_num), sum_support hr.V_zero (show 6 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 3
  have t4 := hr.dense
  have t5 := hr.word2 0 7 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.word2 0 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 1 6
  have t8 := hr.word2 1 6 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 1 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.half 4 6 (by norm_num) (by norm_num)
  have t14 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.half 6 5 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extA17_14_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 14 7) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 17 by norm_num), sum_support hr.V_zero (show 7 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 3
  have t4 := hr.contain 0
  have t5 := hr.dense
  have t6 := hr.word2 1 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 4 6 (by norm_num) (by norm_num)
  have t11 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.half 6 5 (by norm_num) (by norm_num)
  have t14 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem extA17_14_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 14 8) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 17 by norm_num), sum_support hr.V_zero (show 8 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.contain 0
  have t4 := hr.contain 1
  have t5 := hr.dense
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

theorem extA17_14_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 14 9) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 17 by norm_num), sum_support hr.V_zero (show 9 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 4
  have t4 := hr.contain 0
  have t5 := hr.contain 1
  have t6 := hr.dense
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

theorem extA17_14_10 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 14 10) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 17 by norm_num), sum_support hr.V_zero (show 10 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 4
  have t3 := hr.contain 0
  have t4 := hr.contain 1
  have t5 := hr.dense
  have t6 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.half 8 4 (by norm_num) (by norm_num)
  have t14 := hr.pair 9 7 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 10 6 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.half 10 3 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extA17_14_11 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 14 11) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 17 by norm_num), sum_support hr.V_zero (show 11 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.contain 1
  have t4 := hr.dense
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

theorem extA17_14_12 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 14 12) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 17 by norm_num), sum_support hr.V_zero (show 12 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.dense
  have t4 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.pair 6 10 (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.pair 7 9 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 8 8 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 9 7 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 10 6 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.half 10 3 (by norm_num) (by norm_num)
  have t14 := hr.pair 11 5 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 12 4 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.half 12 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extA17_14_13 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 14 13) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 17 by norm_num), sum_support hr.V_zero (show 13 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.dense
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

theorem extA17_14_14 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 14 14) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 17 by norm_num), sum_support hr.V_zero (show 14 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.contain 1
  have t2 := hr.dense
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

theorem extA17_I14 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 17 d L V 14 R) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 14 := hr.hRI
  have hRm : R < 16 := hr.hRm
  interval_cases R
  exacts [extA17_14_0 hr, extA17_14_1 hr, extA17_14_2 hr, extA17_14_3 hr, extA17_14_4 hr, extA17_14_5 hr, extA17_14_6 hr, extA17_14_7 hr, extA17_14_8 hr, extA17_14_9 hr, extA17_14_10 hr, extA17_14_11 hr, extA17_14_12 hr, extA17_14_13 hr, extA17_14_14 hr]

end Leanify.Extension
end

section
-- from `Leanify.Extension.Data.A17_1`
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

namespace Leanify.Extension

theorem extA17_15_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 15 0) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 17 by norm_num), sum_support hr.V_zero (show 0 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL16 := hr.L_zero 16 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 6
  have t2 := hr.Lmon 8
  have t3 := hr.Lmon 9
  have t4 := hr.Lmon 10
  have t5 := hr.Lmon 11
  have t6 := hr.V_nonneg 0
  have t7 := hr.bm 1 15
  have t8 := hr.bm 2 14
  have t9 := hr.bm 2 15
  have t10 := hr.bm 3 13
  have t11 := hr.bm 4 12
  have t12 := hr.bm 4 14
  have t13 := hr.word2 0 2 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 0 5 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.half 0 8 (by norm_num) (by norm_num)
  have t16 := hr.cut 0 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extA17_15_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 15 1) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 17 by norm_num), sum_support hr.V_zero (show 1 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL16 := hr.L_zero 16 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 8
  have t2 := hr.Lmon 9
  have t3 := hr.Lmon 10
  have t4 := hr.bm 3 13
  have t5 := hr.bm 4 12
  have t6 := hr.bm 6 11
  have t7 := hr.bm 7 10
  have t8 := hr.word2 0 2 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 0 8 (by norm_num) (by norm_num)
  have t10 := hr.cut 0 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.cut 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA17_15_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 15 2) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 17 by norm_num), sum_support hr.V_zero (show 2 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL16 := hr.L_zero 16 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 8
  have t3 := hr.Lmon 9
  have t4 := hr.bm 3 13
  have t5 := hr.bm 4 12
  have t6 := hr.bm 6 10
  have t7 := hr.word2 0 5 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.half 0 8 (by norm_num) (by norm_num)
  have t9 := hr.cut 0 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.half 2 7 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem extA17_15_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 15 3) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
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

theorem extA17_15_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 15 4) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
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

theorem extA17_15_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 15 5) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 17 by norm_num), sum_support hr.V_zero (show 5 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 3
  have t4 := hr.Lmon 4
  have t5 := hr.Lmon 6
  have t6 := hr.Lmon 8
  have t7 := hr.Lmon 9
  have t8 := hr.word2 0 8 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.half 0 8 (by norm_num) (by norm_num)
  have t10 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 4 12 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.half 4 6 (by norm_num) (by norm_num)
  have t15 := hr.pair 5 11 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem extA17_15_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 15 6) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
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

theorem extA17_15_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 15 7) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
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

theorem extA17_15_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 15 8) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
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

theorem extA17_15_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 15 9) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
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

theorem extA17_15_10 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 15 10) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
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

theorem extA17_15_11 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 15 11) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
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

theorem extA17_15_12 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 15 12) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 17 by norm_num), sum_support hr.V_zero (show 12 < 17 by norm_num)]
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
  have t13 := hr.half 10 3 (by norm_num) (by norm_num)
  have t14 := hr.pair 11 5 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 12 4 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.half 12 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extA17_15_13 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 15 13) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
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

theorem extA17_15_14 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 15 14) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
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

theorem extA17_15_15 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 15 15) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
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

theorem extA17_I15 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 17 d L V 15 R) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 15 := hr.hRI
  have hRm : R < 16 := hr.hRm
  interval_cases R
  exacts [extA17_15_0 hr, extA17_15_1 hr, extA17_15_2 hr, extA17_15_3 hr, extA17_15_4 hr, extA17_15_5 hr, extA17_15_6 hr, extA17_15_7 hr, extA17_15_8 hr, extA17_15_9 hr, extA17_15_10 hr, extA17_15_11 hr, extA17_15_12 hr, extA17_15_13 hr, extA17_15_14 hr, extA17_15_15 hr]

theorem extA17_16_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 16 0) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 16 < 17 by norm_num), sum_support hr.V_zero (show 0 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 4
  have t4 := hr.Lmon 6
  have t5 := hr.Lmon 8
  have t6 := hr.Lmon 9
  have t7 := hr.Lmon 10
  have t8 := hr.Lmon 11
  have t9 := hr.Lmon 12
  have t10 := hr.Lmon 13
  have t11 := hr.Lmon 14
  have t12 := hr.V_nonneg 0
  have t13 := hr.pair 0 16 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 0 3 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.word2 0 4 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.half 0 8 (by norm_num) (by norm_num)
  have t17 := hr.cut 0 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17
  linarith

theorem extA17_16_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 16 1) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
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
  have t11 := hr.V_nonneg 1
  have t12 := hr.pair 0 16 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 0 2 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.half 0 8 (by norm_num) (by norm_num)
  have t15 := hr.cut 0 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.word2 1 2 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.cut 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18
  linarith

theorem extA17_16_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 16 2) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 16 < 17 by norm_num), sum_support hr.V_zero (show 2 < 17 by norm_num)]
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
  have t8 := hr.Lmon 15
  have t9 := hr.V_nonneg 1
  have t10 := hr.word2 0 3 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.half 0 8 (by norm_num) (by norm_num)
  have t12 := hr.cut 0 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.cut 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.half 2 7 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extA17_16_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 16 3) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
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
  have t8 := hr.V_nonneg 2
  have t9 := hr.pair 0 16 (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.half 0 8 (by norm_num) (by norm_num)
  have t11 := hr.cut 0 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.pair 1 15 (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.cut 1 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 2 14 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.word2 2 4 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.half 2 7 (by norm_num) (by norm_num)
  have t17 := hr.pair 3 13 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17
  linarith

theorem extA17_16_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 16 4) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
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

theorem extA17_16_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 16 5) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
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

theorem extA17_16_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 16 6) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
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

theorem extA17_16_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 16 7) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 16 < 17 by norm_num), sum_support hr.V_zero (show 7 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 3
  have t4 := hr.dense
  have t5 := hr.pair 0 16 (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.half 0 8 (by norm_num) (by norm_num)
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

theorem extA17_16_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 16 8) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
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

theorem extA17_16_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 16 9) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 16 < 17 by norm_num), sum_support hr.V_zero (show 9 < 17 by norm_num)]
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

theorem extA17_16_10 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 16 10) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 16 < 17 by norm_num), sum_support hr.V_zero (show 10 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.dense
  have t3 := hr.pair 0 16 (by norm_num) (by norm_num) (by norm_num)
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

theorem extA17_16_11 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 16 11) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 16 < 17 by norm_num), sum_support hr.V_zero (show 11 < 17 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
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
  have t12 := hr.half 8 4 (by norm_num) (by norm_num)
  have t13 := hr.pair 9 7 (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.pair 10 6 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.half 10 3 (by norm_num) (by norm_num)
  have t16 := hr.pair 11 5 (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extA17_16_12 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 16 12) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 16 < 17 by norm_num), sum_support hr.V_zero (show 12 < 17 by norm_num)]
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
  have t13 := hr.half 10 3 (by norm_num) (by norm_num)
  have t14 := hr.pair 11 5 (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.pair 12 4 (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.half 12 2 (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem extA17_16_13 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 16 13) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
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

theorem extA17_16_14 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 16 14) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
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

theorem extA17_16_15 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 17 d L V 16 15) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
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

theorem extA17_I16 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 17 d L V 16 R) :
    ∑ i ∈ Finset.range 17, (L i + V i) ≤ 17 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 16 := hr.hRI
  have hRm : R < 16 := hr.hRm
  interval_cases R
  exacts [extA17_16_0 hr, extA17_16_1 hr, extA17_16_2 hr, extA17_16_3 hr, extA17_16_4 hr, extA17_16_5 hr, extA17_16_6 hr, extA17_16_7 hr, extA17_16_8 hr, extA17_16_9 hr, extA17_16_10 hr, extA17_16_11 hr, extA17_16_12 hr, extA17_16_13 hr, extA17_16_14 hr, extA17_16_15 hr]

end Leanify.Extension
end

section
-- from `Leanify.Extension.Data.A17`
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

namespace Leanify.Extension

theorem extArithA_17 : ExtArithA 17 := by
  intro d L V I R hr
  have hI : I ≤ 16 := by have := hr.hI; omega
  interval_cases I
  exacts [extA17_I0 hr, extA17_I1 hr, extA17_I2 hr, extA17_I3 hr, extA17_I4 hr, extA17_I5 hr, extA17_I6 hr, extA17_I7 hr, extA17_I8 hr, extA17_I9 hr, extA17_I10 hr, extA17_I11 hr, extA17_I12 hr, extA17_I13 hr, extA17_I14 hr, extA17_I15 hr, extA17_I16 hr]

end Leanify.Extension
end
