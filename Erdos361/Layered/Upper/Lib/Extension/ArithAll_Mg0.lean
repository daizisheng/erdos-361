import Erdos361.Layered.Upper.Lib.Extension.Rows
import Erdos361.Layered.Upper.Lib.Extension.Data.CA_2
import Erdos361.Layered.Upper.Lib.Extension.Data.CA_3
import Erdos361.Layered.Upper.Lib.Extension.Data.CA_4
import Erdos361.Layered.Upper.Lib.Extension.Data.CA_5
import Erdos361.Layered.Upper.Lib.Extension.Data.CA_6
import Erdos361.Layered.Upper.Lib.Extension.Data.CB_2
import Erdos361.Layered.Upper.Lib.Extension.Data.CB_3
import Erdos361.Layered.Upper.Lib.Extension.Data.CB_4
import Erdos361.Layered.Upper.Lib.Extension.Data.CB_5
import Erdos361.Layered.Upper.Lib.Extension.Data.CB_6

/-! merged module `Leanify.Extension.ArithAll_Mg0` (cj_cluster): `Leanify.Extension.Data.CA_0`, `Leanify.Extension.Data.CA_1`, `Leanify.Extension.Data.CA`, `Leanify.Extension.Data.CB_0`, `Leanify.Extension.Data.CB_1`, `Leanify.Extension.Data.CB` -/

section
-- from `Leanify.Extension.Data.CA_0`
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

namespace Leanify.Extension

theorem coarseA30_18_0_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 0 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 0 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  norm_num at t0 t1
  linarith

theorem coarseA30_18_I0 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 31 d L V 0 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 0 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseA30_18_0_0 hr]

theorem coarseA30_18_1_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 1 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 1 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.L_nonneg 1
  have t2 := hr.safeBM 0 1
  norm_num at t0 t1 t2
  linarith

theorem coarseA30_18_1_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 1 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 1 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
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

theorem coarseA30_18_I1 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 31 d L V 1 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 1 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseA30_18_1_0 hr, coarseA30_18_1_1 hr]

theorem coarseA30_18_2_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 2 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV1 := hr.V_zero 1 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  have t2 := hr.safeBM 0 1
  have t3 := hr.safeBM 0 2
  norm_num at t0 t1 t2 t3
  linarith

theorem coarseA30_18_2_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 2 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  have t2 := hr.safeBM 0 2
  have t3 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3
  linarith

theorem coarseA30_18_2_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 2 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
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

theorem coarseA30_18_I2 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 31 d L V 2 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 2 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseA30_18_2_0 hr, coarseA30_18_2_1 hr, coarseA30_18_2_2 hr]

theorem coarseA30_18_3_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 3 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL4 := hr.L_zero 4 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 2
  have t2 := hr.safeBM 0 1
  have t3 := hr.safeBM 0 2
  have t4 := hr.safeBM 0 3
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem coarseA30_18_3_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 3 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  have t2 := hr.safeBM 0 2
  have t3 := hr.safeBM 0 3
  have t4 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem coarseA30_18_3_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 3 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.L_nonneg 3
  have t2 := hr.safeBM 0 3
  have t3 := hr.safeBM 1 2
  have t4 := hr.safeBM 2 1
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem coarseA30_18_3_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 3 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 30 by norm_num), sum_support hr.V_zero (show 3 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL4 := hr.L_zero 4 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.contain 2
  have t2 := hr.contain 3
  have t3 := hr.bm 1 3
  have t4 := hr.safeBM 0 2
  have t5 := hr.safeBM 1 3
  have t6 := hr.safeBM 2 2
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem coarseA30_18_I3 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 31 d L V 3 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 3 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseA30_18_3_0 hr, coarseA30_18_3_1 hr, coarseA30_18_3_2 hr, coarseA30_18_3_3 hr]

theorem coarseA30_18_4_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 4 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL5 := hr.L_zero 5 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.Lmon 3
  have t1 := hr.boxL 0
  have t2 := hr.bm 1 4
  have t3 := hr.safeBM 0 1
  have t4 := hr.safeBM 0 2
  have t5 := hr.safeBM 0 3
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem coarseA30_18_4_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 4 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL6 := hr.L_zero 6 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 2
  have t1 := hr.boxL 0
  have t2 := hr.bm 3 3
  have t3 := hr.safeBM 0 2
  have t4 := hr.safeBM 0 4
  have t5 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem coarseA30_18_4_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 4 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.safeBM 0 3
  have t3 := hr.safeBM 0 4
  have t4 := hr.safeBM 1 2
  have t5 := hr.safeBM 2 1
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem coarseA30_18_4_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 4 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 30 by norm_num), sum_support hr.V_zero (show 3 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.L_nonneg 4
  have t2 := hr.safeBM 0 4
  have t3 := hr.safeBM 1 3
  have t4 := hr.safeBM 2 2
  have t5 := hr.safeBM 3 1
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem coarseA30_18_4_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 4 4) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 30 by norm_num), sum_support hr.V_zero (show 4 < 30 by norm_num)]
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

theorem coarseA30_18_I4 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 31 d L V 4 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 4 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseA30_18_4_0 hr, coarseA30_18_4_1 hr, coarseA30_18_4_2 hr, coarseA30_18_4_3 hr, coarseA30_18_4_4 hr]

theorem coarseA30_18_5_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 5 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL6 := hr.L_zero 6 (by norm_num)
  have zL8 := hr.L_zero 8 (by norm_num)
  have zL10 := hr.L_zero 10 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 5
  have t2 := hr.bm 4 4
  have t3 := hr.bm 5 5
  have t4 := hr.safeBM 0 1
  have t5 := hr.safeBM 0 2
  have t6 := hr.safeBM 0 3
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem coarseA30_18_5_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 5 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL8 := hr.L_zero 8 (by norm_num)
  have zL10 := hr.L_zero 10 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 2
  have t1 := hr.boxL 0
  have t2 := hr.bm 4 4
  have t3 := hr.bm 5 5
  have t4 := hr.safeBM 0 2
  have t5 := hr.safeBM 0 5
  have t6 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem coarseA30_18_5_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 5 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 5 5
  have t2 := hr.safeBM 0 3
  have t3 := hr.safeBM 0 4
  have t4 := hr.safeBM 0 5
  have t5 := hr.safeBM 1 2
  have t6 := hr.safeBM 2 1
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem coarseA30_18_5_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 5 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 30 by norm_num), sum_support hr.V_zero (show 3 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 4
  have t1 := hr.boxL 0
  have t2 := hr.L_nonneg 4
  have t3 := hr.safeBM 0 4
  have t4 := hr.safeBM 1 3
  have t5 := hr.safeBM 2 2
  have t6 := hr.safeBM 3 1
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem coarseA30_18_5_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 5 4) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 30 by norm_num), sum_support hr.V_zero (show 4 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.L_nonneg 5
  have t2 := hr.safeBM 0 5
  have t3 := hr.safeBM 1 4
  have t4 := hr.safeBM 2 3
  have t5 := hr.safeBM 3 2
  have t6 := hr.safeBM 4 1
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem coarseA30_18_5_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 5 5) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 30 by norm_num), sum_support hr.V_zero (show 5 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.safeBM 1 5
  have t3 := hr.safeBM 2 4
  have t4 := hr.safeBM 3 3
  have t5 := hr.safeBM 4 2
  have t6 := hr.safeBM 5 1
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem coarseA30_18_I5 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 31 d L V 5 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 5 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseA30_18_5_0 hr, coarseA30_18_5_1 hr, coarseA30_18_5_2 hr, coarseA30_18_5_3 hr, coarseA30_18_5_4 hr, coarseA30_18_5_5 hr]

theorem coarseA30_18_6_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 6 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL7 := hr.L_zero 7 (by norm_num)
  have zL10 := hr.L_zero 10 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 6
  have t2 := hr.bm 3 4
  have t3 := hr.bm 5 5
  have t4 := hr.safeBM 0 2
  have t5 := hr.safeBM 0 3
  have t6 := hr.safeBM 0 4
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem coarseA30_18_6_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 6 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL8 := hr.L_zero 8 (by norm_num)
  have zL10 := hr.L_zero 10 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 5
  have t1 := hr.boxL 0
  have t2 := hr.bm 3 5
  have t3 := hr.bm 5 5
  have t4 := hr.safeBM 0 2
  have t5 := hr.safeBM 0 3
  have t6 := hr.safeBM 0 4
  have t7 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem coarseA30_18_6_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 6 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have zL12 := hr.L_zero 12 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 3
  have t1 := hr.boxL 0
  have t2 := hr.bm 5 5
  have t3 := hr.bm 6 6
  have t4 := hr.safeBM 0 3
  have t5 := hr.safeBM 0 5
  have t6 := hr.safeBM 1 2
  have t7 := hr.safeBM 2 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem coarseA30_18_6_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 6 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 30 by norm_num), sum_support hr.V_zero (show 3 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL7 := hr.L_zero 7 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 4
  have t1 := hr.boxL 0
  have t2 := hr.bm 1 6
  have t3 := hr.safeBM 0 4
  have t4 := hr.safeBM 0 6
  have t5 := hr.safeBM 1 3
  have t6 := hr.safeBM 1 5
  have t7 := hr.safeBM 2 2
  have t8 := hr.safeBM 3 1
  have t9 := hr.safeBM 3 3
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem coarseA30_18_6_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 6 4) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 30 by norm_num), sum_support hr.V_zero (show 4 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 5
  have t1 := hr.boxL 0
  have t2 := hr.L_nonneg 5
  have t3 := hr.safeBM 0 5
  have t4 := hr.safeBM 1 4
  have t5 := hr.safeBM 2 3
  have t6 := hr.safeBM 3 2
  have t7 := hr.safeBM 4 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem coarseA30_18_6_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 6 5) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 30 by norm_num), sum_support hr.V_zero (show 5 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.safeBM 0 6
  have t3 := hr.safeBM 1 5
  have t4 := hr.safeBM 2 4
  have t5 := hr.safeBM 3 3
  have t6 := hr.safeBM 4 2
  have t7 := hr.safeBM 5 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem coarseA30_18_6_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 6 6) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 30 by norm_num), sum_support hr.V_zero (show 6 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.safeBM 1 6
  have t3 := hr.safeBM 2 5
  have t4 := hr.safeBM 3 4
  have t5 := hr.safeBM 4 3
  have t6 := hr.safeBM 5 2
  have t7 := hr.safeBM 6 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem coarseA30_18_I6 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 31 d L V 6 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 6 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseA30_18_6_0 hr, coarseA30_18_6_1 hr, coarseA30_18_6_2 hr, coarseA30_18_6_3 hr, coarseA30_18_6_4 hr, coarseA30_18_6_5 hr, coarseA30_18_6_6 hr]

theorem coarseA30_18_7_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 7 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL8 := hr.L_zero 8 (by norm_num)
  have zL10 := hr.L_zero 10 (by norm_num)
  have zL14 := hr.L_zero 14 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.Lmon 5
  have t1 := hr.boxL 0
  have t2 := hr.bm 1 7
  have t3 := hr.bm 4 4
  have t4 := hr.bm 5 5
  have t5 := hr.bm 7 7
  have t6 := hr.safeBM 0 1
  have t7 := hr.safeBM 0 2
  have t8 := hr.safeBM 0 3
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem coarseA30_18_7_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 7 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL8 := hr.L_zero 8 (by norm_num)
  have zL10 := hr.L_zero 10 (by norm_num)
  have zL12 := hr.L_zero 12 (by norm_num)
  have zL14 := hr.L_zero 14 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 2
  have t1 := hr.boxL 0
  have t2 := hr.bm 4 4
  have t3 := hr.bm 5 5
  have t4 := hr.bm 6 6
  have t5 := hr.bm 7 7
  have t6 := hr.safeBM 0 2
  have t7 := hr.safeBM 0 5
  have t8 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem coarseA30_18_7_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 7 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL8 := hr.L_zero 8 (by norm_num)
  have zL10 := hr.L_zero 10 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 3
  have t1 := hr.boxL 0
  have t2 := hr.bm 1 7
  have t3 := hr.bm 4 4
  have t4 := hr.bm 5 5
  have t5 := hr.safeBM 0 3
  have t6 := hr.safeBM 0 6
  have t7 := hr.safeBM 1 2
  have t8 := hr.safeBM 2 1
  have t9 := hr.wordk 2 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem coarseA30_18_7_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 7 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 30 by norm_num), sum_support hr.V_zero (show 3 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL8 := hr.L_zero 8 (by norm_num)
  have zL10 := hr.L_zero 10 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 6
  have t2 := hr.bm 5 5
  have t3 := hr.safeBM 0 4
  have t4 := hr.safeBM 0 5
  have t5 := hr.safeBM 0 6
  have t6 := hr.safeBM 1 3
  have t7 := hr.safeBM 2 2
  have t8 := hr.wordk 2 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 3 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem coarseA30_18_7_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 7 4) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 30 by norm_num), sum_support hr.V_zero (show 4 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.Lmon 5
  have t1 := hr.boxL 0
  have t2 := hr.bm 3 7
  have t3 := hr.safeBM 0 5
  have t4 := hr.safeBM 0 7
  have t5 := hr.safeBM 1 4
  have t6 := hr.safeBM 2 3
  have t7 := hr.wordk 2 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 3 2
  have t9 := hr.safeBM 4 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem coarseA30_18_7_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 7 5) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 30 by norm_num), sum_support hr.V_zero (show 5 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 6
  have t1 := hr.boxL 0
  have t2 := hr.L_nonneg 6
  have t3 := hr.safeBM 0 6
  have t4 := hr.safeBM 1 5
  have t5 := hr.safeBM 2 4
  have t6 := hr.safeBM 3 3
  have t7 := hr.safeBM 4 2
  have t8 := hr.safeBM 5 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem coarseA30_18_7_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 7 6) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 30 by norm_num), sum_support hr.V_zero (show 6 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.safeBM 0 7
  have t3 := hr.safeBM 1 6
  have t4 := hr.safeBM 2 5
  have t5 := hr.safeBM 3 4
  have t6 := hr.safeBM 4 3
  have t7 := hr.safeBM 5 2
  have t8 := hr.safeBM 6 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem coarseA30_18_7_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 7 7) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 30 by norm_num), sum_support hr.V_zero (show 7 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.contain 7
  have t3 := hr.safeBM 0 1
  have t4 := hr.safeBM 1 7
  have t5 := hr.safeBM 2 6
  have t6 := hr.safeBM 3 5
  have t7 := hr.safeBM 4 4
  have t8 := hr.safeBM 5 3
  have t9 := hr.safeBM 6 2
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem coarseA30_18_I7 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 31 d L V 7 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 7 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseA30_18_7_0 hr, coarseA30_18_7_1 hr, coarseA30_18_7_2 hr, coarseA30_18_7_3 hr, coarseA30_18_7_4 hr, coarseA30_18_7_5 hr, coarseA30_18_7_6 hr, coarseA30_18_7_7 hr]

theorem coarseA30_18_8_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 8 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL9 := hr.L_zero 9 (by norm_num)
  have zL10 := hr.L_zero 10 (by norm_num)
  have zL11 := hr.L_zero 11 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 5
  have t1 := hr.Lmon 6
  have t2 := hr.boxL 0
  have t3 := hr.bm 3 6
  have t4 := hr.bm 4 7
  have t5 := hr.bm 5 5
  have t6 := hr.safeBM 0 1
  have t7 := hr.safeBM 0 2
  have t8 := hr.safeBM 0 4
  have t9 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem coarseA30_18_8_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 8 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have zL14 := hr.L_zero 14 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 2
  have t1 := hr.boxL 0
  have t2 := hr.bm 4 6
  have t3 := hr.bm 5 5
  have t4 := hr.bm 7 7
  have t5 := hr.safeBM 0 2
  have t6 := hr.safeBM 0 5
  have t7 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem coarseA30_18_8_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 8 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL9 := hr.L_zero 9 (by norm_num)
  have zL10 := hr.L_zero 10 (by norm_num)
  have zL12 := hr.L_zero 12 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 3
  have t1 := hr.boxL 0
  have t2 := hr.bm 1 8
  have t3 := hr.bm 5 5
  have t4 := hr.bm 6 6
  have t5 := hr.safeBM 0 3
  have t6 := hr.safeBM 0 6
  have t7 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 1 2
  have t9 := hr.safeBM 2 1
  have t10 := hr.wordk 2 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem coarseA30_18_8_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 8 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 30 by norm_num), sum_support hr.V_zero (show 3 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL9 := hr.L_zero 9 (by norm_num)
  have zL10 := hr.L_zero 10 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 7
  have t2 := hr.bm 5 5
  have t3 := hr.safeBM 0 4
  have t4 := hr.safeBM 0 5
  have t5 := hr.safeBM 0 6
  have t6 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 1 3
  have t8 := hr.safeBM 2 2
  have t9 := hr.wordk 2 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 3 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem coarseA30_18_8_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 8 4) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 30 by norm_num), sum_support hr.V_zero (show 4 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 5
  have t1 := hr.Lmon 6
  have t2 := hr.boxL 0
  have t3 := hr.bm 3 7
  have t4 := hr.safeBM 0 5
  have t5 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 1 4
  have t7 := hr.safeBM 2 3
  have t8 := hr.wordk 2 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 3 2
  have t10 := hr.safeBM 4 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem coarseA30_18_8_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 8 5) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 30 by norm_num), sum_support hr.V_zero (show 5 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 6
  have t1 := hr.Lmon 7
  have t2 := hr.boxL 0
  have t3 := hr.safeBM 0 6
  have t4 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 5
  have t6 := hr.safeBM 2 4
  have t7 := hr.safeBM 3 3
  have t8 := hr.safeBM 4 2
  have t9 := hr.safeBM 5 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem coarseA30_18_8_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 8 6) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 30 by norm_num), sum_support hr.V_zero (show 6 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.Lmon 7
  have t1 := hr.boxL 0
  have t2 := hr.contain 1
  have t3 := hr.safeBM 0 6
  have t4 := hr.safeBM 0 7
  have t5 := hr.safeBM 1 6
  have t6 := hr.safeBM 2 5
  have t7 := hr.safeBM 3 4
  have t8 := hr.safeBM 4 3
  have t9 := hr.safeBM 5 2
  have t10 := hr.safeBM 6 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem coarseA30_18_8_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 8 7) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 30 by norm_num), sum_support hr.V_zero (show 7 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.contain 3
  have t2 := hr.contain 5
  have t3 := hr.safeBM 0 5
  have t4 := hr.safeBM 0 8
  have t5 := hr.safeBM 1 7
  have t6 := hr.safeBM 2 6
  have t7 := hr.safeBM 4 4
  have t8 := hr.safeBM 5 3
  have t9 := hr.safeBM 6 2
  have t10 := hr.safeBM 7 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem coarseA30_18_8_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 8 8) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 30 by norm_num), sum_support hr.V_zero (show 8 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV9 := hr.V_zero 9 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.safeBM 1 8
  have t3 := hr.safeBM 2 7
  have t4 := hr.safeBM 3 6
  have t5 := hr.safeBM 4 5
  have t6 := hr.safeBM 5 4
  have t7 := hr.safeBM 6 3
  have t8 := hr.safeBM 7 2
  have t9 := hr.safeBM 8 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem coarseA30_18_I8 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 31 d L V 8 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 8 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseA30_18_8_0 hr, coarseA30_18_8_1 hr, coarseA30_18_8_2 hr, coarseA30_18_8_3 hr, coarseA30_18_8_4 hr, coarseA30_18_8_5 hr, coarseA30_18_8_6 hr, coarseA30_18_8_7 hr, coarseA30_18_8_8 hr]

theorem coarseA30_18_9_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 9 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have zL12 := hr.L_zero 12 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 1
  have t1 := hr.Lmon 8
  have t2 := hr.boxL 0
  have t3 := hr.bm 3 7
  have t4 := hr.bm 4 6
  have t5 := hr.bm 5 5
  have t6 := hr.bm 6 6
  have t7 := hr.safeBM 0 1
  have t8 := hr.safeBM 0 4
  have t9 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem coarseA30_18_9_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 9 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have zL14 := hr.L_zero 14 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 2
  have t1 := hr.Lmon 8
  have t2 := hr.boxL 0
  have t3 := hr.bm 4 6
  have t4 := hr.bm 5 5
  have t5 := hr.bm 7 7
  have t6 := hr.safeBM 0 2
  have t7 := hr.safeBM 0 4
  have t8 := hr.safeBM 0 6
  have t9 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem coarseA30_18_9_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 9 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have zL12 := hr.L_zero 12 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 8
  have t1 := hr.boxL 0
  have t2 := hr.bm 1 9
  have t3 := hr.bm 5 5
  have t4 := hr.bm 6 6
  have t5 := hr.safeBM 0 3
  have t6 := hr.safeBM 0 4
  have t7 := hr.safeBM 0 6
  have t8 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 1 2
  have t10 := hr.safeBM 2 1
  have t11 := hr.wordk 2 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem coarseA30_18_9_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 9 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 30 by norm_num), sum_support hr.V_zero (show 3 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have zL12 := hr.L_zero 12 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 9
  have t2 := hr.bm 2 8
  have t3 := hr.bm 6 6
  have t4 := hr.safeBM 0 4
  have t5 := hr.safeBM 0 5
  have t6 := hr.safeBM 0 6
  have t7 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 1 3
  have t9 := hr.safeBM 2 2
  have t10 := hr.wordk 2 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 3 1
  have t12 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem coarseA30_18_9_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 9 4) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 30 by norm_num), sum_support hr.V_zero (show 4 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 6
  have t1 := hr.boxL 0
  have t2 := hr.bm 2 8
  have t3 := hr.bm 3 7
  have t4 := hr.safeBM 0 5
  have t5 := hr.safeBM 0 6
  have t6 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 1 4
  have t8 := hr.safeBM 2 3
  have t9 := hr.wordk 2 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 3 2
  have t11 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 4 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem coarseA30_18_9_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 9 5) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 30 by norm_num), sum_support hr.V_zero (show 5 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.Lmon 6
  have t1 := hr.boxL 0
  have t2 := hr.bm 2 8
  have t3 := hr.safeBM 0 6
  have t4 := hr.safeBM 0 8
  have t5 := hr.safeBM 1 5
  have t6 := hr.safeBM 2 4
  have t7 := hr.safeBM 3 3
  have t8 := hr.safeBM 4 2
  have t9 := hr.wordk 4 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 5 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem coarseA30_18_9_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 9 6) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 30 by norm_num), sum_support hr.V_zero (show 6 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV7 := hr.V_zero 7 (by norm_num)
  have zV9 := hr.V_zero 9 (by norm_num)
  have t0 := hr.Lmon 7
  have t1 := hr.boxL 0
  have t2 := hr.bm 3 4
  have t3 := hr.safeBM 0 7
  have t4 := hr.safeBM 0 9
  have t5 := hr.safeBM 1 6
  have t6 := hr.safeBM 2 5
  have t7 := hr.safeBM 3 4
  have t8 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 4 3
  have t10 := hr.wordk 4 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 5 2
  have t12 := hr.safeBM 6 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem coarseA30_18_9_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 9 7) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 30 by norm_num), sum_support hr.V_zero (show 7 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV8 := hr.V_zero 8 (by norm_num)
  have zV9 := hr.V_zero 9 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.contain 5
  have t2 := hr.safeBM 0 3
  have t3 := hr.safeBM 0 8
  have t4 := hr.safeBM 0 9
  have t5 := hr.safeBM 1 7
  have t6 := hr.safeBM 2 6
  have t7 := hr.safeBM 3 5
  have t8 := hr.safeBM 4 4
  have t9 := hr.safeBM 5 3
  have t10 := hr.safeBM 6 2
  have t11 := hr.safeBM 7 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem coarseA30_18_9_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 9 8) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 30 by norm_num), sum_support hr.V_zero (show 8 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV9 := hr.V_zero 9 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.contain 8
  have t3 := hr.bm 1 8
  have t4 := hr.safeBM 0 9
  have t5 := hr.safeBM 1 8
  have t6 := hr.safeBM 2 7
  have t7 := hr.safeBM 3 6
  have t8 := hr.safeBM 4 5
  have t9 := hr.safeBM 5 4
  have t10 := hr.safeBM 6 3
  have t11 := hr.safeBM 7 2
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem coarseA30_18_9_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 9 9) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 30 by norm_num), sum_support hr.V_zero (show 9 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV10 := hr.V_zero 10 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.contain 5
  have t3 := hr.contain 8
  have t4 := hr.safeBM 1 9
  have t5 := hr.safeBM 2 1
  have t6 := hr.safeBM 2 4
  have t7 := hr.safeBM 2 8
  have t8 := hr.safeBM 3 5
  have t9 := hr.safeBM 4 6
  have t10 := hr.safeBM 5 5
  have t11 := hr.safeBM 6 4
  have t12 := hr.wordk 6 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 7 3
  have t14 := hr.safeBM 8 2
  have t15 := hr.safeBM 9 1
  have t16 := hr.wordk 9 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem coarseA30_18_I9 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 31 d L V 9 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 9 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseA30_18_9_0 hr, coarseA30_18_9_1 hr, coarseA30_18_9_2 hr, coarseA30_18_9_3 hr, coarseA30_18_9_4 hr, coarseA30_18_9_5 hr, coarseA30_18_9_6 hr, coarseA30_18_9_7 hr, coarseA30_18_9_8 hr, coarseA30_18_9_9 hr]

theorem coarseA30_18_10_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 10 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL11 := hr.L_zero 11 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.Lmon 8
  have t1 := hr.boxL 0
  have t2 := hr.bm 2 9
  have t3 := hr.bm 4 7
  have t4 := hr.bm 5 6
  have t5 := hr.safeBM 0 1
  have t6 := hr.safeBM 0 2
  have t7 := hr.safeBM 0 3
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem coarseA30_18_10_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 10 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL11 := hr.L_zero 11 (by norm_num)
  have zL12 := hr.L_zero 12 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.Lmon 8
  have t1 := hr.boxL 0
  have t2 := hr.bm 3 9
  have t3 := hr.bm 4 7
  have t4 := hr.bm 5 6
  have t5 := hr.safeBM 0 2
  have t6 := hr.safeBM 0 3
  have t7 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem coarseA30_18_10_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 10 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL11 := hr.L_zero 11 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 8
  have t1 := hr.boxL 0
  have t2 := hr.bm 1 9
  have t3 := hr.bm 4 7
  have t4 := hr.bm 5 6
  have t5 := hr.safeBM 0 3
  have t6 := hr.safeBM 0 4
  have t7 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 1 2
  have t10 := hr.safeBM 2 1
  have t11 := hr.wordk 2 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem coarseA30_18_10_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 10 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 30 by norm_num), sum_support hr.V_zero (show 3 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL11 := hr.L_zero 11 (by norm_num)
  have zL12 := hr.L_zero 12 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 10
  have t2 := hr.bm 2 9
  have t3 := hr.bm 6 6
  have t4 := hr.safeBM 0 4
  have t5 := hr.safeBM 0 5
  have t6 := hr.safeBM 0 6
  have t7 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 1 3
  have t10 := hr.safeBM 2 2
  have t11 := hr.wordk 2 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 3 1
  have t13 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem coarseA30_18_10_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 10 4) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 30 by norm_num), sum_support hr.V_zero (show 4 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL11 := hr.L_zero 11 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 9
  have t2 := hr.bm 3 8
  have t3 := hr.safeBM 0 5
  have t4 := hr.safeBM 0 6
  have t5 := hr.safeBM 0 7
  have t6 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 1 4
  have t9 := hr.safeBM 2 3
  have t10 := hr.wordk 2 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 3 2
  have t12 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 4 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem coarseA30_18_10_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 10 5) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 30 by norm_num), sum_support hr.V_zero (show 5 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL11 := hr.L_zero 11 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 3 8
  have t2 := hr.safeBM 0 6
  have t3 := hr.safeBM 0 7
  have t4 := hr.safeBM 0 8
  have t5 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 1 5
  have t8 := hr.safeBM 2 4
  have t9 := hr.safeBM 3 3
  have t10 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 4 2
  have t12 := hr.safeBM 5 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem coarseA30_18_10_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 10 6) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 30 by norm_num), sum_support hr.V_zero (show 6 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV7 := hr.V_zero 7 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have zV9 := hr.V_zero 9 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 3
  have t2 := hr.safeBM 0 7
  have t3 := hr.safeBM 0 8
  have t4 := hr.safeBM 0 9
  have t5 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 1 6
  have t7 := hr.safeBM 2 5
  have t8 := hr.safeBM 3 4
  have t9 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 4 3
  have t11 := hr.wordk 4 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 5 2
  have t13 := hr.safeBM 6 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem coarseA30_18_10_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 10 7) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 30 by norm_num), sum_support hr.V_zero (show 7 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.Lmon 8
  have t1 := hr.boxL 0
  have t2 := hr.L_nonneg 8
  have t3 := hr.safeBM 0 8
  have t4 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 7
  have t6 := hr.safeBM 2 6
  have t7 := hr.safeBM 3 5
  have t8 := hr.safeBM 4 4
  have t9 := hr.safeBM 5 3
  have t10 := hr.safeBM 6 2
  have t11 := hr.safeBM 7 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem coarseA30_18_10_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 10 8) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 30 by norm_num), sum_support hr.V_zero (show 8 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV9 := hr.V_zero 9 (by norm_num)
  have zV10 := hr.V_zero 10 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.L_nonneg 10
  have t2 := hr.safeBM 0 9
  have t3 := hr.safeBM 0 10
  have t4 := hr.safeBM 1 8
  have t5 := hr.safeBM 2 7
  have t6 := hr.safeBM 3 6
  have t7 := hr.safeBM 4 5
  have t8 := hr.safeBM 5 4
  have t9 := hr.safeBM 6 3
  have t10 := hr.safeBM 7 2
  have t11 := hr.safeBM 8 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem coarseA30_18_10_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 10 9) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 30 by norm_num), sum_support hr.V_zero (show 9 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV10 := hr.V_zero 10 (by norm_num)
  have t0 := hr.L_nonneg 10
  have t1 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t2 := hr.safeBM 1 9
  have t3 := hr.safeBM 2 8
  have t4 := hr.safeBM 3 7
  have t5 := hr.safeBM 4 6
  have t6 := hr.safeBM 5 5
  have t7 := hr.safeBM 6 4
  have t8 := hr.safeBM 7 3
  have t9 := hr.safeBM 8 2
  have t10 := hr.safeBM 9 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem coarseA30_18_10_10 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 10 10) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 30 by norm_num), sum_support hr.V_zero (show 10 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.contain 1
  have t2 := hr.contain 3
  have t3 := hr.contain 4
  have t4 := hr.contain 5
  have t5 := hr.contain 7
  have t6 := hr.contain 8
  have t7 := hr.contain 9
  have t8 := hr.contain 10
  have t9 := hr.bm 1 9
  have t10 := hr.bm 2 2
  have t11 := hr.bm 3 7
  have t12 := hr.safeBM 0 2
  have t13 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.safeBM 1 1
  have t15 := hr.safeBM 2 6
  have t16 := hr.wordk 2 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.wordk 6 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.wordk 9 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t20 := hr.wordk 10 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20
  linarith

theorem coarseA30_18_I10 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 31 d L V 10 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 10 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseA30_18_10_0 hr, coarseA30_18_10_1 hr, coarseA30_18_10_2 hr, coarseA30_18_10_3 hr, coarseA30_18_10_4 hr, coarseA30_18_10_5 hr, coarseA30_18_10_6 hr, coarseA30_18_10_7 hr, coarseA30_18_10_8 hr, coarseA30_18_10_9 hr, coarseA30_18_10_10 hr]

end Leanify.Extension
end

section
-- from `Leanify.Extension.Data.CA_1`
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

namespace Leanify.Extension

theorem coarseA30_18_11_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 11 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL12 := hr.L_zero 12 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.boxL 0
  have t2 := hr.bm 3 9
  have t3 := hr.bm 4 8
  have t4 := hr.bm 5 7
  have t5 := hr.bm 6 6
  have t6 := hr.safeBM 0 1
  have t7 := hr.safeBM 0 2
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem coarseA30_18_11_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 11 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL12 := hr.L_zero 12 (by norm_num)
  have zL13 := hr.L_zero 13 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.boxL 0
  have t2 := hr.bm 3 9
  have t3 := hr.bm 4 8
  have t4 := hr.bm 4 9
  have t5 := hr.bm 5 7
  have t6 := hr.bm 6 6
  have t7 := hr.safeBM 0 2
  have t8 := hr.safeBM 0 3
  have t9 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem coarseA30_18_11_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 11 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL12 := hr.L_zero 12 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 8
  have t1 := hr.Lmon 10
  have t2 := hr.boxL 0
  have t3 := hr.bm 4 8
  have t4 := hr.bm 5 7
  have t5 := hr.bm 6 6
  have t6 := hr.safeBM 0 3
  have t7 := hr.safeBM 0 4
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 1 2
  have t11 := hr.safeBM 2 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem coarseA30_18_11_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 11 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 30 by norm_num), sum_support hr.V_zero (show 3 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL12 := hr.L_zero 12 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.boxL 0
  have t2 := hr.bm 1 11
  have t3 := hr.bm 5 7
  have t4 := hr.bm 6 6
  have t5 := hr.safeBM 0 2
  have t6 := hr.safeBM 0 4
  have t7 := hr.safeBM 0 5
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 1 3
  have t11 := hr.safeBM 2 2
  have t12 := hr.wordk 2 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 3 1
  have t14 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem coarseA30_18_11_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 11 4) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 30 by norm_num), sum_support hr.V_zero (show 4 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL12 := hr.L_zero 12 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 5
  have t1 := hr.Lmon 10
  have t2 := hr.boxL 0
  have t3 := hr.bm 2 3
  have t4 := hr.bm 2 8
  have t5 := hr.bm 6 6
  have t6 := hr.safeBM 0 5
  have t7 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 1 4
  have t10 := hr.safeBM 2 3
  have t11 := hr.wordk 2 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 3 2
  have t13 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.safeBM 4 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem coarseA30_18_11_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 11 5) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 30 by norm_num), sum_support hr.V_zero (show 5 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL12 := hr.L_zero 12 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.boxL 0
  have t2 := hr.bm 4 8
  have t3 := hr.safeBM 0 3
  have t4 := hr.safeBM 0 6
  have t5 := hr.safeBM 0 7
  have t6 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 1 5
  have t9 := hr.safeBM 2 4
  have t10 := hr.wordk 2 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 3 3
  have t12 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 4 2
  have t14 := hr.safeBM 5 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem coarseA30_18_11_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 11 6) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 30 by norm_num), sum_support hr.V_zero (show 6 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV7 := hr.V_zero 7 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.boxL 0
  have t2 := hr.safeBM 0 3
  have t3 := hr.safeBM 0 7
  have t4 := hr.safeBM 0 8
  have t5 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 1 6
  have t7 := hr.safeBM 2 5
  have t8 := hr.safeBM 3 4
  have t9 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 4 1
  have t11 := hr.safeBM 4 3
  have t12 := hr.wordk 4 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 5 1
  have t14 := hr.safeBM 5 2
  have t15 := hr.safeBM 6 1
  have t16 := hr.wordk 6 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem coarseA30_18_11_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 11 7) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 30 by norm_num), sum_support hr.V_zero (show 7 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV8 := hr.V_zero 8 (by norm_num)
  have zV9 := hr.V_zero 9 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.boxL 0
  have t2 := hr.safeBM 0 8
  have t3 := hr.safeBM 0 9
  have t4 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 7
  have t6 := hr.safeBM 2 6
  have t7 := hr.safeBM 3 5
  have t8 := hr.safeBM 4 4
  have t9 := hr.safeBM 5 3
  have t10 := hr.safeBM 6 2
  have t11 := hr.safeBM 7 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem coarseA30_18_11_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 11 8) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 30 by norm_num), sum_support hr.V_zero (show 8 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV9 := hr.V_zero 9 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.L_nonneg 11
  have t2 := hr.bm 3 3
  have t3 := hr.safeBM 0 8
  have t4 := hr.safeBM 0 9
  have t5 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 1 1
  have t7 := hr.safeBM 1 7
  have t8 := hr.safeBM 1 8
  have t9 := hr.safeBM 2 6
  have t10 := hr.safeBM 2 7
  have t11 := hr.safeBM 3 6
  have t12 := hr.safeBM 4 5
  have t13 := hr.safeBM 5 4
  have t14 := hr.safeBM 6 2
  have t15 := hr.safeBM 6 3
  have t16 := hr.safeBM 7 1
  have t17 := hr.safeBM 7 2
  have t18 := hr.word2 8 11 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18
  linarith

theorem coarseA30_18_11_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 11 9) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 30 by norm_num), sum_support hr.V_zero (show 9 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV10 := hr.V_zero 10 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.L_nonneg 11
  have t2 := hr.bm 2 4
  have t3 := hr.bm 3 3
  have t4 := hr.safeBM 0 8
  have t5 := hr.safeBM 0 10
  have t6 := hr.safeBM 1 9
  have t7 := hr.safeBM 2 6
  have t8 := hr.safeBM 2 8
  have t9 := hr.safeBM 3 7
  have t10 := hr.safeBM 4 4
  have t11 := hr.safeBM 4 6
  have t12 := hr.safeBM 5 5
  have t13 := hr.safeBM 6 2
  have t14 := hr.safeBM 6 4
  have t15 := hr.safeBM 7 1
  have t16 := hr.safeBM 7 3
  have t17 := hr.word2 8 11 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.safeBM 9 1
  have t19 := hr.word2 9 10 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19
  linarith

theorem coarseA30_18_11_10 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 11 10) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 30 by norm_num), sum_support hr.V_zero (show 10 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV11 := hr.V_zero 11 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.boxV 0
  have t2 := hr.contain 7
  have t3 := hr.contain 10
  have t4 := hr.L_nonneg 11
  have t5 := hr.bm 1 9
  have t6 := hr.bm 3 5
  have t7 := hr.bm 3 7
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 1 7
  have t10 := hr.safeBM 2 6
  have t11 := hr.safeBM 2 9
  have t12 := hr.safeBM 3 4
  have t13 := hr.safeBM 3 5
  have t14 := hr.safeBM 4 7
  have t15 := hr.safeBM 5 3
  have t16 := hr.safeBM 5 6
  have t17 := hr.safeBM 6 5
  have t18 := hr.wordk 6 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.safeBM 7 4
  have t20 := hr.word2 8 11 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t21 := hr.safeBM 9 2
  have t22 := hr.safeBM 10 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22
  linarith

theorem coarseA30_18_11_11 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 11 11) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 30 by norm_num), sum_support hr.V_zero (show 11 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV12 := hr.V_zero 12 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.contain 2
  have t2 := hr.contain 3
  have t3 := hr.contain 4
  have t4 := hr.contain 5
  have t5 := hr.contain 7
  have t6 := hr.bm 1 1
  have t7 := hr.bm 2 8
  have t8 := hr.bm 4 4
  have t9 := hr.safeBM 0 4
  have t10 := hr.safeBM 1 3
  have t11 := hr.safeBM 1 11
  have t12 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 4 3
  have t14 := hr.safeBM 4 8
  have t15 := hr.safeBM 6 6
  have t16 := hr.safeBM 8 2
  have t17 := hr.word2 8 11 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.wordk 9 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.word2 10 10 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t20 := hr.wordk 10 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t21 := hr.safeBM 11 1
  have t22 := hr.word2 11 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22
  linarith

theorem coarseA30_18_I11 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 31 d L V 11 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 11 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseA30_18_11_0 hr, coarseA30_18_11_1 hr, coarseA30_18_11_2 hr, coarseA30_18_11_3 hr, coarseA30_18_11_4 hr, coarseA30_18_11_5 hr, coarseA30_18_11_6 hr, coarseA30_18_11_7 hr, coarseA30_18_11_8 hr, coarseA30_18_11_9 hr, coarseA30_18_11_10 hr, coarseA30_18_11_11 hr]

theorem coarseA30_18_12_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 12 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL13 := hr.L_zero 13 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.Lmon 1
  have t1 := hr.Lmon 10
  have t2 := hr.boxL 0
  have t3 := hr.bm 1 12
  have t4 := hr.bm 4 9
  have t5 := hr.bm 5 8
  have t6 := hr.bm 6 7
  have t7 := hr.safeBM 0 1
  have t8 := hr.safeBM 0 3
  have t9 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem coarseA30_18_12_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 12 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL13 := hr.L_zero 13 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.Lmon 11
  have t2 := hr.boxL 0
  have t3 := hr.bm 3 10
  have t4 := hr.bm 4 9
  have t5 := hr.bm 5 8
  have t6 := hr.bm 6 7
  have t7 := hr.safeBM 0 2
  have t8 := hr.safeBM 0 3
  have t9 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem coarseA30_18_12_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 12 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL13 := hr.L_zero 13 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.Lmon 11
  have t2 := hr.boxL 0
  have t3 := hr.bm 1 12
  have t4 := hr.bm 4 9
  have t5 := hr.bm 5 8
  have t6 := hr.safeBM 0 3
  have t7 := hr.safeBM 0 5
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.wordk 0 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 1 2
  have t12 := hr.safeBM 2 1
  have t13 := hr.wordk 2 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem coarseA30_18_12_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 12 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 30 by norm_num), sum_support hr.V_zero (show 3 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL13 := hr.L_zero 13 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 4
  have t1 := hr.Lmon 10
  have t2 := hr.Lmon 11
  have t3 := hr.boxL 0
  have t4 := hr.bm 1 12
  have t5 := hr.bm 2 11
  have t6 := hr.bm 5 8
  have t7 := hr.safeBM 0 4
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.wordk 0 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 1 3
  have t12 := hr.safeBM 2 2
  have t13 := hr.wordk 2 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.safeBM 3 1
  have t15 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem coarseA30_18_12_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 12 4) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 30 by norm_num), sum_support hr.V_zero (show 4 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.Lmon 11
  have t2 := hr.boxL 0
  have t3 := hr.bm 2 8
  have t4 := hr.bm 3 7
  have t5 := hr.safeBM 0 2
  have t6 := hr.safeBM 0 5
  have t7 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.wordk 0 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 1 4
  have t11 := hr.safeBM 2 3
  have t12 := hr.wordk 2 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 3 2
  have t14 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.safeBM 4 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem coarseA30_18_12_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 12 5) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 30 by norm_num), sum_support hr.V_zero (show 5 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 6
  have t1 := hr.Lmon 10
  have t2 := hr.Lmon 11
  have t3 := hr.boxL 0
  have t4 := hr.bm 3 3
  have t5 := hr.safeBM 0 6
  have t6 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 1 5
  have t9 := hr.safeBM 2 4
  have t10 := hr.wordk 2 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.wordk 2 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 3 3
  have t13 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.safeBM 4 2
  have t15 := hr.safeBM 5 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem coarseA30_18_12_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 12 6) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 30 by norm_num), sum_support hr.V_zero (show 6 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.Lmon 7
  have t1 := hr.L_nonneg 12
  have t2 := hr.bm 1 11
  have t3 := hr.safeBM 0 6
  have t4 := hr.safeBM 0 7
  have t5 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 1 5
  have t7 := hr.safeBM 1 6
  have t8 := hr.safeBM 2 4
  have t9 := hr.safeBM 2 5
  have t10 := hr.safeBM 3 4
  have t11 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 4 3
  have t13 := hr.safeBM 5 2
  have t14 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem coarseA30_18_12_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 12 7) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 30 by norm_num), sum_support hr.V_zero (show 7 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV8 := hr.V_zero 8 (by norm_num)
  have zV9 := hr.V_zero 9 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.L_nonneg 12
  have t2 := hr.bm 2 4
  have t3 := hr.bm 2 9
  have t4 := hr.safeBM 0 3
  have t5 := hr.safeBM 0 6
  have t6 := hr.safeBM 0 8
  have t7 := hr.safeBM 0 9
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 1 7
  have t10 := hr.safeBM 2 4
  have t11 := hr.safeBM 2 6
  have t12 := hr.safeBM 3 5
  have t13 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.safeBM 4 2
  have t15 := hr.safeBM 4 4
  have t16 := hr.safeBM 5 2
  have t17 := hr.safeBM 5 3
  have t18 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.word2 7 11 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19
  linarith

theorem coarseA30_18_12_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 12 8) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 30 by norm_num), sum_support hr.V_zero (show 8 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV9 := hr.V_zero 9 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.L_nonneg 12
  have t4 := hr.safeBM 0 6
  have t5 := hr.safeBM 0 7
  have t6 := hr.safeBM 0 9
  have t7 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 1 8
  have t9 := hr.safeBM 2 4
  have t10 := hr.safeBM 2 7
  have t11 := hr.safeBM 3 3
  have t12 := hr.safeBM 4 5
  have t13 := hr.safeBM 5 2
  have t14 := hr.safeBM 5 4
  have t15 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.safeBM 7 2
  have t17 := hr.word2 7 11 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.word2 8 10 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.word2 8 11 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19
  linarith

theorem coarseA30_18_12_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 12 9) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 30 by norm_num), sum_support hr.V_zero (show 9 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV10 := hr.V_zero 10 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.L_nonneg 12
  have t2 := hr.bm 2 8
  have t3 := hr.bm 3 4
  have t4 := hr.safeBM 0 4
  have t5 := hr.safeBM 0 10
  have t6 := hr.safeBM 1 5
  have t7 := hr.safeBM 1 9
  have t8 := hr.safeBM 2 4
  have t9 := hr.safeBM 2 8
  have t10 := hr.safeBM 3 7
  have t11 := hr.safeBM 4 3
  have t12 := hr.safeBM 4 6
  have t13 := hr.safeBM 5 1
  have t14 := hr.safeBM 5 5
  have t15 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.safeBM 7 3
  have t17 := hr.word2 7 11 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.safeBM 8 2
  have t19 := hr.word2 8 10 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t20 := hr.safeBM 9 1
  have t21 := hr.word2 9 9 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t22 := hr.cut 9 3 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22
  linarith

theorem coarseA30_18_12_10 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 12 10) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 30 by norm_num), sum_support hr.V_zero (show 10 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV11 := hr.V_zero 11 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.L_nonneg 12
  have t2 := hr.safeBM 0 6
  have t3 := hr.safeBM 0 11
  have t4 := hr.safeBM 1 5
  have t5 := hr.safeBM 1 10
  have t6 := hr.safeBM 2 9
  have t7 := hr.safeBM 3 3
  have t8 := hr.safeBM 3 8
  have t9 := hr.safeBM 4 7
  have t10 := hr.safeBM 5 1
  have t11 := hr.safeBM 5 5
  have t12 := hr.safeBM 5 6
  have t13 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.safeBM 7 4
  have t15 := hr.safeBM 8 3
  have t16 := hr.word2 8 10 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.word2 8 11 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.safeBM 9 2
  have t19 := hr.safeBM 10 1
  have t20 := hr.word2 10 8 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20
  linarith

theorem coarseA30_18_12_11 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 12 11) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 30 by norm_num), sum_support hr.V_zero (show 11 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV12 := hr.V_zero 12 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.contain 11
  have t2 := hr.L_nonneg 12
  have t3 := hr.bm 1 11
  have t4 := hr.bm 3 6
  have t5 := hr.safeBM 0 12
  have t6 := hr.safeBM 1 1
  have t7 := hr.safeBM 1 11
  have t8 := hr.safeBM 2 4
  have t9 := hr.safeBM 2 10
  have t10 := hr.safeBM 3 9
  have t11 := hr.safeBM 4 8
  have t12 := hr.safeBM 5 7
  have t13 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.safeBM 7 5
  have t15 := hr.safeBM 8 4
  have t16 := hr.word2 8 11 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.word2 9 9 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.safeBM 10 2
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18
  linarith

theorem coarseA30_18_12_12 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 12 12) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 30 by norm_num), sum_support hr.V_zero (show 12 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV13 := hr.V_zero 13 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.boxV 0
  have t2 := hr.contain 3
  have t3 := hr.contain 4
  have t4 := hr.contain 5
  have t5 := hr.contain 10
  have t6 := hr.contain 11
  have t7 := hr.bm 3 3
  have t8 := hr.bm 4 8
  have t9 := hr.bm 6 6
  have t10 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 1 2
  have t12 := hr.safeBM 1 12
  have t13 := hr.safeBM 2 1
  have t14 := hr.safeBM 3 7
  have t15 := hr.safeBM 6 7
  have t16 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.safeBM 7 5
  have t18 := hr.safeBM 8 5
  have t19 := hr.word2 8 11 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t20 := hr.safeBM 9 4
  have t21 := hr.wordk 10 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t22 := hr.safeBM 11 2
  have t23 := hr.word2 12 6 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t24 := hr.word2 12 9 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24
  linarith

theorem coarseA30_18_I12 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 31 d L V 12 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 12 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseA30_18_12_0 hr, coarseA30_18_12_1 hr, coarseA30_18_12_2 hr, coarseA30_18_12_3 hr, coarseA30_18_12_4 hr, coarseA30_18_12_5 hr, coarseA30_18_12_6 hr, coarseA30_18_12_7 hr, coarseA30_18_12_8 hr, coarseA30_18_12_9 hr, coarseA30_18_12_10 hr, coarseA30_18_12_11 hr, coarseA30_18_12_12 hr]

theorem coarseA30_18_13_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 13 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL14 := hr.L_zero 14 (by norm_num)
  have zL16 := hr.L_zero 16 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.Lmon 11
  have t2 := hr.boxL 0
  have t3 := hr.bm 2 12
  have t4 := hr.bm 3 13
  have t5 := hr.bm 4 6
  have t6 := hr.bm 5 9
  have t7 := hr.bm 7 7
  have t8 := hr.safeBM 0 1
  have t9 := hr.safeBM 0 2
  have t10 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem coarseA30_18_13_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 13 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL14 := hr.L_zero 14 (by norm_num)
  have zL15 := hr.L_zero 15 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.Lmon 11
  have t2 := hr.Lmon 12
  have t3 := hr.boxL 0
  have t4 := hr.bm 2 13
  have t5 := hr.bm 3 7
  have t6 := hr.bm 4 6
  have t7 := hr.bm 5 9
  have t8 := hr.safeBM 0 2
  have t9 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem coarseA30_18_13_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 13 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL14 := hr.L_zero 14 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.Lmon 11
  have t2 := hr.Lmon 12
  have t3 := hr.boxL 0
  have t4 := hr.bm 1 13
  have t5 := hr.bm 5 9
  have t6 := hr.safeBM 0 3
  have t7 := hr.safeBM 0 4
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.wordk 0 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 1 2
  have t12 := hr.safeBM 2 1
  have t13 := hr.wordk 2 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.wordk 2 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem coarseA30_18_13_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 13 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 3 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL14 := hr.L_zero 14 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.Lmon 11
  have t2 := hr.Lmon 12
  have t3 := hr.boxL 0
  have t4 := hr.bm 1 13
  have t5 := hr.bm 4 5
  have t6 := hr.bm 5 5
  have t7 := hr.safeBM 0 4
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.wordk 0 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 1 3
  have t12 := hr.safeBM 2 2
  have t13 := hr.safeBM 3 1
  have t14 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.wordk 3 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem coarseA30_18_13_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 13 4) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 4 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.L_nonneg 13
  have t2 := hr.bm 1 12
  have t3 := hr.bm 2 11
  have t4 := hr.safeBM 0 2
  have t5 := hr.safeBM 0 4
  have t6 := hr.safeBM 0 5
  have t7 := hr.safeBM 0 6
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.wordk 0 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 1 3
  have t12 := hr.safeBM 1 4
  have t13 := hr.safeBM 2 3
  have t14 := hr.wordk 2 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.safeBM 3 2
  have t16 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.word2 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17
  linarith

theorem coarseA30_18_13_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 13 5) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 5 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV6 := hr.V_zero 6 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 10
  have t2 := hr.L_nonneg 13
  have t3 := hr.bm 2 11
  have t4 := hr.safeBM 0 3
  have t5 := hr.safeBM 0 4
  have t6 := hr.safeBM 0 6
  have t7 := hr.safeBM 0 7
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 1 5
  have t11 := hr.safeBM 2 2
  have t12 := hr.safeBM 2 4
  have t13 := hr.wordk 2 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.safeBM 3 3
  have t15 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.word2 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.word2 5 12 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17
  linarith

theorem coarseA30_18_13_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 13 6) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 6 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV7 := hr.V_zero 7 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.L_nonneg 13
  have t3 := hr.bm 3 3
  have t4 := hr.bm 3 8
  have t5 := hr.safeBM 0 4
  have t6 := hr.safeBM 0 7
  have t7 := hr.safeBM 0 8
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 1 6
  have t10 := hr.safeBM 2 5
  have t11 := hr.safeBM 3 3
  have t12 := hr.safeBM 3 4
  have t13 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.word2 5 12 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.word2 6 11 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.cut 6 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17
  linarith

theorem coarseA30_18_13_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 13 7) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 7 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV8 := hr.V_zero 8 (by norm_num)
  have zV9 := hr.V_zero 9 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.L_nonneg 13
  have t4 := hr.safeBM 0 4
  have t5 := hr.safeBM 0 5
  have t6 := hr.safeBM 0 8
  have t7 := hr.safeBM 0 9
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 1 7
  have t10 := hr.safeBM 2 6
  have t11 := hr.safeBM 3 3
  have t12 := hr.safeBM 3 5
  have t13 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.safeBM 5 3
  have t16 := hr.word2 5 12 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.word2 6 11 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.word2 7 10 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t20 := hr.word2 7 11 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20
  linarith

theorem coarseA30_18_13_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 13 8) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 8 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV9 := hr.V_zero 9 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.L_nonneg 13
  have t4 := hr.bm 5 5
  have t5 := hr.safeBM 0 4
  have t6 := hr.safeBM 0 7
  have t7 := hr.safeBM 0 9
  have t8 := hr.safeBM 1 8
  have t9 := hr.safeBM 2 2
  have t10 := hr.safeBM 2 7
  have t11 := hr.safeBM 3 6
  have t12 := hr.safeBM 4 5
  have t13 := hr.word2 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 5 12 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.safeBM 6 3
  have t16 := hr.safeBM 7 2
  have t17 := hr.word2 7 10 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.word2 8 9 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.word2 8 11 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19
  linarith

theorem coarseA30_18_13_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 13 9) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 9 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV10 := hr.V_zero 10 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.L_nonneg 13
  have t3 := hr.bm 5 5
  have t4 := hr.bm 6 6
  have t5 := hr.safeBM 0 4
  have t6 := hr.safeBM 0 10
  have t7 := hr.safeBM 1 9
  have t8 := hr.safeBM 2 3
  have t9 := hr.safeBM 2 6
  have t10 := hr.safeBM 2 8
  have t11 := hr.safeBM 3 7
  have t12 := hr.safeBM 4 6
  have t13 := hr.word2 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 5 12 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.safeBM 6 4
  have t16 := hr.word2 6 11 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.safeBM 7 3
  have t18 := hr.word2 7 10 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.safeBM 8 2
  have t20 := hr.word2 8 11 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t21 := hr.safeBM 9 1
  have t22 := hr.word2 9 8 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22
  linarith

theorem coarseA30_18_13_10 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 13 10) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 10 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV11 := hr.V_zero 11 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.L_nonneg 13
  have t3 := hr.bm 3 7
  have t4 := hr.safeBM 0 4
  have t5 := hr.safeBM 0 5
  have t6 := hr.safeBM 0 11
  have t7 := hr.safeBM 1 3
  have t8 := hr.safeBM 1 10
  have t9 := hr.safeBM 2 2
  have t10 := hr.safeBM 2 9
  have t11 := hr.safeBM 3 7
  have t12 := hr.safeBM 3 8
  have t13 := hr.word2 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.safeBM 5 6
  have t15 := hr.word2 5 12 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.safeBM 6 5
  have t17 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.safeBM 7 4
  have t19 := hr.word2 7 10 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t20 := hr.safeBM 8 3
  have t21 := hr.word2 8 9 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t22 := hr.safeBM 9 2
  have t23 := hr.word2 9 8 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t24 := hr.safeBM 10 1
  have t25 := hr.word2 10 7 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25
  linarith

theorem coarseA30_18_13_11 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 13 11) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 11 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV12 := hr.V_zero 12 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.L_nonneg 12
  have t2 := hr.L_nonneg 13
  have t3 := hr.bm 6 6
  have t4 := hr.safeBM 0 12
  have t5 := hr.safeBM 1 3
  have t6 := hr.safeBM 1 11
  have t7 := hr.safeBM 2 10
  have t8 := hr.safeBM 3 9
  have t9 := hr.word2 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 5 7
  have t11 := hr.safeBM 6 6
  have t12 := hr.word2 6 11 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.wordk 6 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.safeBM 7 5
  have t15 := hr.safeBM 8 4
  have t16 := hr.safeBM 9 3
  have t17 := hr.word2 9 8 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.safeBM 10 2
  have t19 := hr.safeBM 11 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19
  linarith

theorem coarseA30_18_13_12 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 13 12) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 12 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV13 := hr.V_zero 13 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.contain 1
  have t2 := hr.contain 2
  have t3 := hr.contain 4
  have t4 := hr.contain 5
  have t5 := hr.contain 7
  have t6 := hr.contain 11
  have t7 := hr.L_nonneg 13
  have t8 := hr.bm 1 11
  have t9 := hr.bm 2 7
  have t10 := hr.bm 4 5
  have t11 := hr.bm 5 6
  have t12 := hr.safeBM 0 3
  have t13 := hr.safeBM 0 13
  have t14 := hr.safeBM 1 9
  have t15 := hr.safeBM 1 12
  have t16 := hr.safeBM 3 10
  have t17 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.word2 6 11 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.safeBM 7 6
  have t20 := hr.safeBM 8 5
  have t21 := hr.word2 8 10 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t22 := hr.safeBM 9 4
  have t23 := hr.safeBM 10 3
  have t24 := hr.word2 10 8 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t25 := hr.safeBM 11 2
  have t26 := hr.safeBM 12 1
  have t27 := hr.word2 12 6 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27
  linarith

theorem coarseA30_18_13_13 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 13 13) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 13 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV14 := hr.V_zero 14 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.boxV 0
  have t2 := hr.contain 1
  have t3 := hr.contain 2
  have t4 := hr.contain 4
  have t5 := hr.contain 7
  have t6 := hr.bm 2 4
  have t7 := hr.bm 6 7
  have t8 := hr.safeBM 2 6
  have t9 := hr.safeBM 3 1
  have t10 := hr.word2 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 5 9
  have t12 := hr.word2 6 11 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.wordk 6 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.safeBM 7 7
  have t15 := hr.safeBM 8 6
  have t16 := hr.word2 8 10 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.safeBM 9 5
  have t18 := hr.safeBM 10 4
  have t19 := hr.safeBM 11 3
  have t20 := hr.safeBM 12 2
  have t21 := hr.word2 12 7 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t22 := hr.safeBM 13 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22
  linarith

theorem coarseA30_18_I13 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 31 d L V 13 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 13 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseA30_18_13_0 hr, coarseA30_18_13_1 hr, coarseA30_18_13_2 hr, coarseA30_18_13_3 hr, coarseA30_18_13_4 hr, coarseA30_18_13_5 hr, coarseA30_18_13_6 hr, coarseA30_18_13_7 hr, coarseA30_18_13_8 hr, coarseA30_18_13_9 hr, coarseA30_18_13_10 hr, coarseA30_18_13_11 hr, coarseA30_18_13_12 hr, coarseA30_18_13_13 hr]

theorem coarseA30_18_14_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 14 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL15 := hr.L_zero 15 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.Lmon 8
  have t1 := hr.Lmon 10
  have t2 := hr.Lmon 11
  have t3 := hr.Lmon 12
  have t4 := hr.Lmon 13
  have t5 := hr.boxL 0
  have t6 := hr.bm 1 14
  have t7 := hr.bm 2 13
  have t8 := hr.bm 3 7
  have t9 := hr.bm 4 6
  have t10 := hr.bm 5 5
  have t11 := hr.safeBM 0 1
  have t12 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem coarseA30_18_14_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 14 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL15 := hr.L_zero 15 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.Lmon 8
  have t1 := hr.Lmon 10
  have t2 := hr.Lmon 11
  have t3 := hr.Lmon 12
  have t4 := hr.bm 1 14
  have t5 := hr.bm 3 7
  have t6 := hr.bm 4 6
  have t7 := hr.bm 5 5
  have t8 := hr.safeBM 0 2
  have t9 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.wordk 1 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem coarseA30_18_14_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 14 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL15 := hr.L_zero 15 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.Lmon 3
  have t1 := hr.Lmon 10
  have t2 := hr.Lmon 11
  have t3 := hr.bm 1 13
  have t4 := hr.bm 2 13
  have t5 := hr.bm 4 6
  have t6 := hr.bm 4 11
  have t7 := hr.bm 5 9
  have t8 := hr.safeBM 0 3
  have t9 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.wordk 0 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 1 1
  have t13 := hr.safeBM 1 2
  have t14 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.cut 2 4 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem coarseA30_18_14_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 14 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 3 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 10
  have t2 := hr.L_nonneg 14
  have t3 := hr.bm 2 12
  have t4 := hr.bm 5 8
  have t5 := hr.bm 7 7
  have t6 := hr.safeBM 0 3
  have t7 := hr.safeBM 0 4
  have t8 := hr.safeBM 0 5
  have t9 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.wordk 0 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.wordk 0 6 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 1 1
  have t14 := hr.safeBM 1 3
  have t15 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.word2 3 13 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.cut 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17
  linarith

theorem coarseA30_18_14_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 14 4) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 4 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 10
  have t3 := hr.L_nonneg 14
  have t4 := hr.bm 3 11
  have t5 := hr.bm 6 7
  have t6 := hr.bm 6 8
  have t7 := hr.bm 7 7
  have t8 := hr.safeBM 0 3
  have t9 := hr.safeBM 0 5
  have t10 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 1 4
  have t13 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 3 13 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.cut 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.word2 4 12 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem coarseA30_18_14_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 14 5) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 5 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV6 := hr.V_zero 6 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.L_nonneg 14
  have t4 := hr.bm 4 8
  have t5 := hr.bm 7 7
  have t6 := hr.safeBM 0 3
  have t7 := hr.safeBM 0 4
  have t8 := hr.safeBM 0 6
  have t9 := hr.safeBM 0 7
  have t10 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.wordk 0 4 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 1 5
  have t13 := hr.safeBM 2 4
  have t14 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.safeBM 3 3
  have t16 := hr.word2 3 13 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.cut 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.word2 4 12 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.word2 5 11 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19
  linarith

theorem coarseA30_18_14_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 14 6) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 6 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV7 := hr.V_zero 7 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.L_nonneg 14
  have t4 := hr.safeBM 0 4
  have t5 := hr.safeBM 0 5
  have t6 := hr.safeBM 0 7
  have t7 := hr.safeBM 0 8
  have t8 := hr.safeBM 1 6
  have t9 := hr.safeBM 2 5
  have t10 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 3 13 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 4 3
  have t14 := hr.word2 4 12 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.word2 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.word2 5 11 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.word2 5 12 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.cut 5 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.word2 6 10 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t20 := hr.cut 6 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20
  linarith

theorem coarseA30_18_14_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 14 7) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 7 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV8 := hr.V_zero 8 (by norm_num)
  have zV9 := hr.V_zero 9 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.L_nonneg 14
  have t4 := hr.safeBM 0 2
  have t5 := hr.safeBM 0 3
  have t6 := hr.safeBM 0 4
  have t7 := hr.safeBM 0 6
  have t8 := hr.safeBM 0 8
  have t9 := hr.safeBM 0 9
  have t10 := hr.safeBM 1 7
  have t11 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 3 5
  have t13 := hr.word2 3 13 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.safeBM 4 4
  have t15 := hr.word2 4 12 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.safeBM 5 3
  have t17 := hr.word2 5 12 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.word2 6 10 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.word2 6 11 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t20 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t21 := hr.word2 7 9 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t22 := hr.word2 7 11 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22
  linarith

theorem coarseA30_18_14_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 14 8) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 8 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV9 := hr.V_zero 9 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.L_nonneg 14
  have t4 := hr.bm 6 6
  have t5 := hr.bm 6 7
  have t6 := hr.safeBM 0 6
  have t7 := hr.safeBM 0 9
  have t8 := hr.safeBM 1 3
  have t9 := hr.safeBM 1 7
  have t10 := hr.safeBM 1 8
  have t11 := hr.safeBM 2 7
  have t12 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 3 13 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.safeBM 4 5
  have t15 := hr.word2 4 12 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.safeBM 5 4
  have t17 := hr.safeBM 6 3
  have t18 := hr.word2 6 10 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t20 := hr.safeBM 7 2
  have t21 := hr.word2 7 10 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t22 := hr.word2 8 8 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t23 := hr.word2 8 11 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23
  linarith

theorem coarseA30_18_14_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 14 9) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 9 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV10 := hr.V_zero 10 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.L_nonneg 14
  have t4 := hr.bm 4 6
  have t5 := hr.safeBM 0 8
  have t6 := hr.safeBM 0 10
  have t7 := hr.safeBM 1 9
  have t8 := hr.safeBM 2 8
  have t9 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 3 13 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 4 6
  have t12 := hr.word2 4 12 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 5 5
  have t14 := hr.safeBM 6 4
  have t15 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.safeBM 7 3
  have t17 := hr.safeBM 8 2
  have t18 := hr.word2 8 8 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.word2 8 11 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t20 := hr.word2 9 7 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20
  linarith

theorem coarseA30_18_14_10 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 14 10) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 10 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV11 := hr.V_zero 11 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.L_nonneg 14
  have t3 := hr.bm 4 8
  have t4 := hr.safeBM 0 2
  have t5 := hr.safeBM 0 4
  have t6 := hr.safeBM 0 8
  have t7 := hr.safeBM 0 11
  have t8 := hr.safeBM 1 10
  have t9 := hr.safeBM 2 9
  have t10 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 3 8
  have t12 := hr.word2 3 13 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 4 12 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.safeBM 5 6
  have t15 := hr.safeBM 6 5
  have t16 := hr.safeBM 7 4
  have t17 := hr.word2 7 9 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.safeBM 8 3
  have t19 := hr.word2 8 8 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t20 := hr.safeBM 9 2
  have t21 := hr.word2 9 7 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t22 := hr.safeBM 10 1
  have t23 := hr.word2 10 7 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23
  linarith

theorem coarseA30_18_14_11 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 14 11) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 11 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV12 := hr.V_zero 12 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.L_nonneg 14
  have t3 := hr.bm 4 8
  have t4 := hr.safeBM 0 2
  have t5 := hr.safeBM 0 12
  have t6 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 1 11
  have t8 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 3 9
  have t10 := hr.word2 3 13 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 4 8
  have t12 := hr.word2 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 5 7
  have t14 := hr.safeBM 6 6
  have t15 := hr.word2 6 10 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.safeBM 7 5
  have t17 := hr.word2 7 9 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.safeBM 8 4
  have t19 := hr.word2 8 8 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t20 := hr.safeBM 9 3
  have t21 := hr.safeBM 10 2
  have t22 := hr.word2 10 6 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t23 := hr.safeBM 11 1
  have t24 := hr.word2 11 5 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24
  linarith

theorem coarseA30_18_14_12 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 14 12) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 12 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV13 := hr.V_zero 13 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.L_nonneg 14
  have t2 := hr.bm 1 7
  have t3 := hr.safeBM 0 2
  have t4 := hr.safeBM 0 13
  have t5 := hr.safeBM 1 12
  have t6 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 3 10
  have t8 := hr.word2 3 13 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 4 9
  have t10 := hr.safeBM 5 8
  have t11 := hr.word2 5 11 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 6 7
  have t13 := hr.word2 6 10 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.safeBM 7 6
  have t15 := hr.safeBM 8 5
  have t16 := hr.word2 8 8 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.word2 8 11 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.safeBM 9 4
  have t19 := hr.word2 9 7 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t20 := hr.safeBM 10 3
  have t21 := hr.safeBM 11 2
  have t22 := hr.word2 11 5 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t23 := hr.safeBM 12 1
  have t24 := hr.word2 12 4 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24
  linarith

theorem coarseA30_18_14_13 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 14 13) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 13 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV14 := hr.V_zero 14 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.contain 1
  have t2 := hr.contain 5
  have t3 := hr.L_nonneg 14
  have t4 := hr.bm 1 6
  have t5 := hr.bm 5 5
  have t6 := hr.safeBM 0 13
  have t7 := hr.safeBM 0 14
  have t8 := hr.safeBM 2 12
  have t9 := hr.safeBM 3 1
  have t10 := hr.safeBM 3 11
  have t11 := hr.word2 3 13 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 4 10
  have t13 := hr.safeBM 6 8
  have t14 := hr.safeBM 7 1
  have t15 := hr.safeBM 7 5
  have t16 := hr.safeBM 8 1
  have t17 := hr.safeBM 8 6
  have t18 := hr.word2 9 7 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.word2 9 10 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t20 := hr.safeBM 10 4
  have t21 := hr.safeBM 11 3
  have t22 := hr.safeBM 12 2
  have t23 := hr.word2 12 7 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t24 := hr.word2 12 9 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t25 := hr.safeBM 13 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25
  linarith

theorem coarseA30_18_14_14 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 14 14) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 14 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 3
  have t4 := hr.contain 4
  have t5 := hr.contain 5
  have t6 := hr.contain 6
  have t7 := hr.contain 10
  have t8 := hr.contain 14
  have t9 := hr.bm 1 3
  have t10 := hr.bm 6 8
  have t11 := hr.safeBM 2 2
  have t12 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 7 10 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.safeBM 8 5
  have t15 := hr.word2 8 8 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.word2 8 11 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.word2 9 7 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.wordk 9 7 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.word2 10 10 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t20 := hr.word2 11 5 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t21 := hr.word2 12 6 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t22 := hr.word2 12 9 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t23 := hr.wordk 12 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t24 := hr.word2 13 5 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t25 := hr.word2 13 7 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t26 := hr.word2 14 5 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t27 := hr.cut 14 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27
  linarith

theorem coarseA30_18_I14 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 31 d L V 14 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 14 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseA30_18_14_0 hr, coarseA30_18_14_1 hr, coarseA30_18_14_2 hr, coarseA30_18_14_3 hr, coarseA30_18_14_4 hr, coarseA30_18_14_5 hr, coarseA30_18_14_6 hr, coarseA30_18_14_7 hr, coarseA30_18_14_8 hr, coarseA30_18_14_9 hr, coarseA30_18_14_10 hr, coarseA30_18_14_11 hr, coarseA30_18_14_12 hr, coarseA30_18_14_13 hr, coarseA30_18_14_14 hr]

theorem coarseA30_18_15_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 15 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL16 := hr.L_zero 16 (by norm_num)
  have t0 := hr.bm 1 14
  have t1 := hr.bm 2 13
  have t2 := hr.bm 3 12
  have t3 := hr.bm 4 11
  have t4 := hr.bm 5 5
  have t5 := hr.bm 6 9
  have t6 := hr.bm 7 8
  have t7 := hr.bm 7 9
  have t8 := hr.bm 8 8
  have t9 := hr.word2 0 15 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.cut 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.cut 0 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem coarseA30_18_15_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 15 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.bm 2 13
  have t2 := hr.bm 3 12
  have t3 := hr.bm 4 11
  have t4 := hr.bm 5 5
  have t5 := hr.bm 6 9
  have t6 := hr.bm 7 8
  have t7 := hr.word2 0 15 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.cut 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 1 14 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem coarseA30_18_15_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 15 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.L_nonneg 15
  have t3 := hr.bm 3 12
  have t4 := hr.bm 4 11
  have t5 := hr.bm 5 5
  have t6 := hr.bm 6 9
  have t7 := hr.bm 7 8
  have t8 := hr.word2 0 15 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 1 14 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 2 13 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem coarseA30_18_15_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 15 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 3 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.Lmon 10
  have t4 := hr.L_nonneg 15
  have t5 := hr.bm 4 11
  have t6 := hr.bm 5 5
  have t7 := hr.bm 7 8
  have t8 := hr.safeBM 0 3
  have t9 := hr.safeBM 0 4
  have t10 := hr.word2 0 15 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.wordk 0 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 1 3
  have t14 := hr.word2 1 14 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.word2 2 13 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.word2 3 12 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.word2 3 13 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.cut 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19
  linarith

theorem coarseA30_18_15_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 15 4) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 4 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.L_nonneg 15
  have t3 := hr.bm 3 6
  have t4 := hr.bm 3 11
  have t5 := hr.bm 6 8
  have t6 := hr.bm 7 7
  have t7 := hr.bm 7 8
  have t8 := hr.safeBM 0 5
  have t9 := hr.word2 0 15 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.wordk 0 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 1 4
  have t13 := hr.word2 2 13 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.word2 3 12 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.cut 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.word2 4 11 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.word2 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18
  linarith

theorem coarseA30_18_15_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 15 5) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 5 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.L_nonneg 15
  have t3 := hr.bm 7 8
  have t4 := hr.safeBM 0 3
  have t5 := hr.safeBM 0 4
  have t6 := hr.safeBM 0 6
  have t7 := hr.word2 0 15 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 1 5
  have t10 := hr.word2 1 14 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 2 3
  have t12 := hr.safeBM 2 4
  have t13 := hr.safeBM 3 3
  have t14 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.cut 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.word2 4 11 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.word2 4 12 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.word2 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.word2 5 11 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t20 := hr.word2 5 12 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t21 := hr.cut 5 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21
  linarith

theorem coarseA30_18_15_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 15 6) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 6 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.L_nonneg 15
  have t3 := hr.bm 4 4
  have t4 := hr.safeBM 0 7
  have t5 := hr.word2 0 15 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 1 6
  have t8 := hr.word2 1 14 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 2 5
  have t10 := hr.safeBM 3 4
  have t11 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 4 3
  have t13 := hr.safeBM 5 2
  have t14 := hr.word2 5 10 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.word2 5 11 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.word2 5 12 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.word2 6 11 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.cut 6 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t20 := hr.cut 6 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20
  linarith

theorem coarseA30_18_15_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 15 7) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 7 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.L_nonneg 15
  have t3 := hr.bm 3 5
  have t4 := hr.bm 4 4
  have t5 := hr.safeBM 0 8
  have t6 := hr.word2 0 15 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 1 7
  have t9 := hr.safeBM 2 6
  have t10 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 3 5
  have t12 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 4 4
  have t14 := hr.word2 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.safeBM 5 3
  have t16 := hr.word2 5 11 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.word2 6 9 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.word2 6 11 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t20 := hr.cut 6 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t21 := hr.cut 6 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t22 := hr.word2 7 9 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t23 := hr.word2 7 11 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23
  linarith

theorem coarseA30_18_15_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 15 8) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 8 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV9 := hr.V_zero 9 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.Lmon 2
  have t3 := hr.L_nonneg 15
  have t4 := hr.safeBM 0 3
  have t5 := hr.safeBM 0 4
  have t6 := hr.safeBM 0 9
  have t7 := hr.word2 0 15 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 1 8
  have t10 := hr.safeBM 2 7
  have t11 := hr.word2 2 13 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 3 3
  have t14 := hr.safeBM 3 6
  have t15 := hr.safeBM 4 5
  have t16 := hr.word2 4 11 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.safeBM 5 3
  have t18 := hr.safeBM 5 4
  have t19 := hr.safeBM 6 3
  have t20 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t21 := hr.word2 7 10 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t22 := hr.word2 7 11 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t23 := hr.word2 8 7 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t24 := hr.word2 8 11 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24
  linarith

theorem coarseA30_18_15_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 15 9) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 9 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV10 := hr.V_zero 10 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.L_nonneg 15
  have t4 := hr.safeBM 0 6
  have t5 := hr.safeBM 0 10
  have t6 := hr.word2 0 15 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 1 9
  have t8 := hr.word2 1 14 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 2 8
  have t10 := hr.word2 2 13 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 3 7
  have t13 := hr.safeBM 4 6
  have t14 := hr.word2 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.safeBM 5 5
  have t16 := hr.safeBM 6 4
  have t17 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.safeBM 7 3
  have t19 := hr.safeBM 8 2
  have t20 := hr.word2 8 9 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t21 := hr.word2 8 11 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t22 := hr.word2 9 8 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t23 := hr.word2 9 9 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23
  linarith

theorem coarseA30_18_15_10 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 15 10) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 10 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV11 := hr.V_zero 11 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Lmon 1
  have t2 := hr.contain 0
  have t3 := hr.L_nonneg 15
  have t4 := hr.safeBM 0 11
  have t5 := hr.word2 0 15 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 1 10
  have t7 := hr.word2 1 14 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 2 9
  have t9 := hr.safeBM 3 8
  have t10 := hr.word2 3 12 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 4 7
  have t12 := hr.word2 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 5 6
  have t14 := hr.word2 5 10 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.word2 5 12 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.safeBM 6 5
  have t17 := hr.safeBM 7 4
  have t18 := hr.safeBM 8 3
  have t19 := hr.safeBM 9 2
  have t20 := hr.word2 9 6 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t21 := hr.word2 10 6 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t22 := hr.word2 10 7 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t23 := hr.word2 10 8 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23
  linarith

theorem coarseA30_18_15_11 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 15 11) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 11 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV12 := hr.V_zero 12 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.L_nonneg 15
  have t3 := hr.safeBM 0 12
  have t4 := hr.word2 0 15 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 11
  have t6 := hr.safeBM 2 10
  have t7 := hr.word2 2 13 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 3 9
  have t9 := hr.word2 3 12 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.word2 3 13 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 4 8
  have t12 := hr.safeBM 5 7
  have t13 := hr.safeBM 6 6
  have t14 := hr.safeBM 7 5
  have t15 := hr.word2 7 9 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.safeBM 8 4
  have t17 := hr.safeBM 9 3
  have t18 := hr.safeBM 10 2
  have t19 := hr.safeBM 11 1
  have t20 := hr.word2 11 5 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t21 := hr.word2 11 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21
  linarith

theorem coarseA30_18_15_12 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 15 12) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 12 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV13 := hr.V_zero 13 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.L_nonneg 15
  have t3 := hr.safeBM 0 13
  have t4 := hr.word2 0 15 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 12
  have t6 := hr.safeBM 2 11
  have t7 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 3 10
  have t9 := hr.word2 3 13 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 4 9
  have t11 := hr.safeBM 5 8
  have t12 := hr.word2 5 10 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 6 7
  have t14 := hr.word2 6 10 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.safeBM 7 6
  have t16 := hr.word2 7 8 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.safeBM 8 5
  have t18 := hr.safeBM 9 4
  have t19 := hr.word2 9 6 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t20 := hr.safeBM 10 3
  have t21 := hr.safeBM 11 2
  have t22 := hr.safeBM 12 1
  have t23 := hr.word2 12 4 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t24 := hr.word2 12 7 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24
  linarith

theorem coarseA30_18_15_13 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 15 13) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 13 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV14 := hr.V_zero 14 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.L_nonneg 15
  have t2 := hr.safeBM 0 14
  have t3 := hr.word2 0 15 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := hr.safeBM 1 13
  have t5 := hr.word2 1 14 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 2 12
  have t7 := hr.word2 2 13 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 3 10
  have t9 := hr.safeBM 3 11
  have t10 := hr.word2 3 12 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 4 10
  have t12 := hr.word2 4 11 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 5 9
  have t14 := hr.safeBM 6 8
  have t15 := hr.safeBM 7 7
  have t16 := hr.safeBM 8 6
  have t17 := hr.safeBM 9 5
  have t18 := hr.word2 9 10 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.safeBM 10 4
  have t20 := hr.safeBM 11 3
  have t21 := hr.safeBM 12 2
  have t22 := hr.word2 12 5 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t23 := hr.safeBM 13 1
  have t24 := hr.word2 13 2 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24
  linarith

theorem coarseA30_18_15_14 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 15 14) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 14 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV15 := hr.V_zero 15 (by norm_num)
  have t0 := hr.Lmon 0
  have t1 := hr.Vmon 0
  have t2 := hr.contain 0
  have t3 := hr.contain 3
  have t4 := hr.contain 4
  have t5 := hr.contain 7
  have t6 := hr.contain 10
  have t7 := hr.contain 11
  have t8 := hr.contain 14
  have t9 := hr.L_nonneg 15
  have t10 := hr.safeBM 2 2
  have t11 := hr.safeBM 3 12
  have t12 := hr.word2 5 10 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 6 9 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 6 11 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.word2 7 8 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.word2 8 9 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.word2 8 10 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.word2 8 11 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.word2 9 7 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t20 := hr.word2 9 8 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t21 := hr.safeBM 10 5
  have t22 := hr.word2 10 6 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t23 := hr.safeBM 12 3
  have t24 := hr.word2 12 5 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t25 := hr.wordk 12 6 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t26 := hr.word2 13 3 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t27 := hr.word2 13 6 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t28 := hr.word2 13 7 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t29 := hr.cut 14 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29
  linarith

theorem coarseA30_18_15_15 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsA 31 d L V 15 15) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 15 < 30 by norm_num)]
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
  have t7 := hr.contain 6
  have t8 := hr.contain 7
  have t9 := hr.contain 8
  have t10 := hr.contain 10
  have t11 := hr.contain 11
  have t12 := hr.contain 12
  have t13 := hr.V_nonneg 15
  have t14 := hr.bm 2 3
  have t15 := hr.word2 4 12 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.word2 6 10 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.word2 6 11 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.word2 8 7 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.word2 9 6 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t20 := hr.word2 9 7 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t21 := hr.word2 9 8 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t22 := hr.word2 10 10 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t23 := hr.word2 11 7 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t24 := hr.word2 11 8 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t25 := hr.word2 13 7 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t26 := hr.word2 14 4 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t27 := hr.cut 14 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t28 := hr.word2 15 6 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t29 := hr.word2 15 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t30 := hr.cut 15 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29 t30
  linarith

theorem coarseA30_18_I15 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsA 31 d L V 15 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - ((8 * d - 1) / 10)) ≤ 30 * ((8 * d - 1) / 10) := by
  have hRI : R ≤ 15 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseA30_18_15_0 hr, coarseA30_18_15_1 hr, coarseA30_18_15_2 hr, coarseA30_18_15_3 hr, coarseA30_18_15_4 hr, coarseA30_18_15_5 hr, coarseA30_18_15_6 hr, coarseA30_18_15_7 hr, coarseA30_18_15_8 hr, coarseA30_18_15_9 hr, coarseA30_18_15_10 hr, coarseA30_18_15_11 hr, coarseA30_18_15_12 hr, coarseA30_18_15_13 hr, coarseA30_18_15_14 hr, coarseA30_18_15_15 hr]

end Leanify.Extension
end

section
-- from `Leanify.Extension.Data.CA`
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

namespace Leanify.Extension

theorem coarseA_30_18 : CoarseA 30 18 := by
  intro d L V I R hr
  have hI : I ≤ 30 := by have := hr.hI; omega
  interval_cases I
  exacts [coarseA30_18_I0 hr, coarseA30_18_I1 hr, coarseA30_18_I2 hr, coarseA30_18_I3 hr, coarseA30_18_I4 hr, coarseA30_18_I5 hr, coarseA30_18_I6 hr, coarseA30_18_I7 hr, coarseA30_18_I8 hr, coarseA30_18_I9 hr, coarseA30_18_I10 hr, coarseA30_18_I11 hr, coarseA30_18_I12 hr, coarseA30_18_I13 hr, coarseA30_18_I14 hr, coarseA30_18_I15 hr, coarseA30_18_I16 hr, coarseA30_18_I17 hr, coarseA30_18_I18 hr, coarseA30_18_I19 hr, coarseA30_18_I20 hr, coarseA30_18_I21 hr, coarseA30_18_I22 hr, coarseA30_18_I23 hr, coarseA30_18_I24 hr, coarseA30_18_I25 hr, coarseA30_18_I26 hr, coarseA30_18_I27 hr, coarseA30_18_I28 hr, coarseA30_18_I29 hr, coarseA30_18_I30 hr]

end Leanify.Extension
end

section
-- from `Leanify.Extension.Data.CB_0`
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

namespace Leanify.Extension

theorem coarseB30_18_0_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 0 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 0 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  norm_num at t0 t1
  linarith

theorem coarseB30_18_I0 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 31 d L V 0 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 0 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseB30_18_0_0 hr]

theorem coarseB30_18_1_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 1 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 1 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV1 := hr.V_zero 1 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.L_nonneg 1
  have t2 := hr.safeBM 0 1
  norm_num at t0 t1 t2
  linarith

theorem coarseB30_18_1_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 1 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 1 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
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

theorem coarseB30_18_I1 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 31 d L V 1 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 1 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseB30_18_1_0 hr, coarseB30_18_1_1 hr]

theorem coarseB30_18_2_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 2 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV1 := hr.V_zero 1 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  have t2 := hr.safeBM 0 1
  have t3 := hr.safeBM 0 2
  norm_num at t0 t1 t2 t3
  linarith

theorem coarseB30_18_2_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 2 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  have t2 := hr.safeBM 0 2
  have t3 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3
  linarith

theorem coarseB30_18_2_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 2 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 2 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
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

theorem coarseB30_18_I2 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 31 d L V 2 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 2 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseB30_18_2_0 hr, coarseB30_18_2_1 hr, coarseB30_18_2_2 hr]

theorem coarseB30_18_3_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 3 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL4 := hr.L_zero 4 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 2
  have t2 := hr.safeBM 0 1
  have t3 := hr.safeBM 0 2
  have t4 := hr.safeBM 0 3
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem coarseB30_18_3_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 3 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  have t2 := hr.safeBM 0 2
  have t3 := hr.safeBM 0 3
  have t4 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem coarseB30_18_3_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 3 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.L_nonneg 3
  have t2 := hr.safeBM 0 3
  have t3 := hr.safeBM 1 2
  have t4 := hr.safeBM 2 1
  norm_num at t0 t1 t2 t3 t4
  linarith

theorem coarseB30_18_3_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 3 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 3 < 30 by norm_num), sum_support hr.V_zero (show 3 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL4 := hr.L_zero 4 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.contain 2
  have t2 := hr.contain 3
  have t3 := hr.bm 1 3
  have t4 := hr.safeBM 0 2
  have t5 := hr.safeBM 1 3
  have t6 := hr.safeBM 2 2
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem coarseB30_18_I3 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 31 d L V 3 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 3 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseB30_18_3_0 hr, coarseB30_18_3_1 hr, coarseB30_18_3_2 hr, coarseB30_18_3_3 hr]

theorem coarseB30_18_4_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 4 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL5 := hr.L_zero 5 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.Lmon 3
  have t1 := hr.boxL 0
  have t2 := hr.bm 1 4
  have t3 := hr.safeBM 0 1
  have t4 := hr.safeBM 0 2
  have t5 := hr.safeBM 0 3
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem coarseB30_18_4_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 4 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL6 := hr.L_zero 6 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 2
  have t1 := hr.boxL 0
  have t2 := hr.bm 3 3
  have t3 := hr.safeBM 0 2
  have t4 := hr.safeBM 0 4
  have t5 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem coarseB30_18_4_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 4 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  have t2 := hr.safeBM 0 3
  have t3 := hr.safeBM 0 4
  have t4 := hr.safeBM 1 2
  have t5 := hr.safeBM 2 1
  norm_num at t0 t1 t2 t3 t4 t5
  linarith

theorem coarseB30_18_4_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 4 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 30 by norm_num), sum_support hr.V_zero (show 3 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.contain 1
  have t2 := hr.L_nonneg 4
  have t3 := hr.safeBM 0 3
  have t4 := hr.safeBM 0 4
  have t5 := hr.safeBM 2 2
  have t6 := hr.safeBM 3 1
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem coarseB30_18_4_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 4 4) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 4 < 30 by norm_num), sum_support hr.V_zero (show 4 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL5 := hr.L_zero 5 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  have t2 := hr.contain 1
  have t3 := hr.contain 3
  have t4 := hr.bm 1 4
  have t5 := hr.bm 2 3
  have t6 := hr.safeBM 2 3
  have t7 := hr.safeBM 4 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem coarseB30_18_I4 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 31 d L V 4 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 4 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseB30_18_4_0 hr, coarseB30_18_4_1 hr, coarseB30_18_4_2 hr, coarseB30_18_4_3 hr, coarseB30_18_4_4 hr]

theorem coarseB30_18_5_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 5 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL6 := hr.L_zero 6 (by norm_num)
  have zL10 := hr.L_zero 10 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 1
  have t1 := hr.boxL 0
  have t2 := hr.bm 2 4
  have t3 := hr.bm 3 3
  have t4 := hr.bm 5 5
  have t5 := hr.safeBM 0 1
  have t6 := hr.safeBM 0 4
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem coarseB30_18_5_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 5 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL6 := hr.L_zero 6 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 5
  have t2 := hr.safeBM 0 2
  have t3 := hr.safeBM 0 3
  have t4 := hr.safeBM 0 4
  have t5 := hr.safeBM 0 5
  have t6 := hr.safeBM 1 1
  have t7 := hr.safeBM 1 2
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem coarseB30_18_5_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 5 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL6 := hr.L_zero 6 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.Lmon 3
  have t1 := hr.boxL 0
  have t2 := hr.bm 1 5
  have t3 := hr.safeBM 0 3
  have t4 := hr.safeBM 0 5
  have t5 := hr.safeBM 1 2
  have t6 := hr.safeBM 2 1
  have t7 := hr.safeBM 2 5
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem coarseB30_18_5_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 5 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 30 by norm_num), sum_support hr.V_zero (show 3 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 4
  have t1 := hr.boxL 0
  have t2 := hr.L_nonneg 4
  have t3 := hr.safeBM 0 4
  have t4 := hr.safeBM 1 3
  have t5 := hr.safeBM 2 2
  have t6 := hr.safeBM 3 1
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem coarseB30_18_5_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 5 4) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 30 by norm_num), sum_support hr.V_zero (show 4 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  have t2 := hr.safeBM 0 5
  have t3 := hr.safeBM 1 4
  have t4 := hr.safeBM 2 3
  have t5 := hr.safeBM 3 2
  have t6 := hr.safeBM 4 1
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem coarseB30_18_5_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 5 5) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 5 < 30 by norm_num), sum_support hr.V_zero (show 5 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL6 := hr.L_zero 6 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  have t2 := hr.contain 5
  have t3 := hr.bm 1 5
  have t4 := hr.safeBM 1 5
  have t5 := hr.safeBM 2 4
  have t6 := hr.safeBM 3 3
  have t7 := hr.safeBM 4 2
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem coarseB30_18_I5 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 31 d L V 5 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 5 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseB30_18_5_0 hr, coarseB30_18_5_1 hr, coarseB30_18_5_2 hr, coarseB30_18_5_3 hr, coarseB30_18_5_4 hr, coarseB30_18_5_5 hr]

theorem coarseB30_18_6_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 6 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL7 := hr.L_zero 7 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 1
  have t1 := hr.boxL 0
  have t2 := hr.bm 2 5
  have t3 := hr.bm 3 4
  have t4 := hr.safeBM 0 1
  have t5 := hr.safeBM 0 5
  have t6 := hr.safeBM 0 6
  norm_num at t0 t1 t2 t3 t4 t5 t6
  linarith

theorem coarseB30_18_6_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 6 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL7 := hr.L_zero 7 (by norm_num)
  have zL10 := hr.L_zero 10 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.Lmon 2
  have t1 := hr.Lmon 3
  have t2 := hr.boxL 0
  have t3 := hr.contain 1
  have t4 := hr.bm 1 6
  have t5 := hr.bm 3 4
  have t6 := hr.bm 5 5
  have t7 := hr.safeBM 0 2
  have t8 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem coarseB30_18_6_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 6 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL7 := hr.L_zero 7 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 6
  have t2 := hr.safeBM 0 3
  have t3 := hr.safeBM 0 4
  have t4 := hr.safeBM 0 5
  have t5 := hr.safeBM 0 6
  have t6 := hr.safeBM 1 2
  have t7 := hr.safeBM 2 1
  have t8 := hr.safeBM 2 5
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem coarseB30_18_6_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 6 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 30 by norm_num), sum_support hr.V_zero (show 3 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL7 := hr.L_zero 7 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 5
  have t2 := hr.safeBM 0 4
  have t3 := hr.safeBM 0 5
  have t4 := hr.safeBM 0 6
  have t5 := hr.safeBM 1 3
  have t6 := hr.safeBM 2 2
  have t7 := hr.safeBM 2 5
  have t8 := hr.safeBM 3 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem coarseB30_18_6_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 6 4) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 30 by norm_num), sum_support hr.V_zero (show 4 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  have t2 := hr.safeBM 0 5
  have t3 := hr.safeBM 0 6
  have t4 := hr.safeBM 1 4
  have t5 := hr.safeBM 2 3
  have t6 := hr.safeBM 3 2
  have t7 := hr.safeBM 4 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem coarseB30_18_6_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 6 5) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 30 by norm_num), sum_support hr.V_zero (show 5 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  have t2 := hr.contain 1
  have t3 := hr.bm 1 5
  have t4 := hr.safeBM 0 6
  have t5 := hr.safeBM 2 4
  have t6 := hr.safeBM 3 3
  have t7 := hr.safeBM 4 2
  have t8 := hr.safeBM 5 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem coarseB30_18_6_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 6 6) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 6 < 30 by norm_num), sum_support hr.V_zero (show 6 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL7 := hr.L_zero 7 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.contain 3
  have t3 := hr.contain 5
  have t4 := hr.bm 2 5
  have t5 := hr.bm 3 4
  have t6 := hr.safeBM 1 6
  have t7 := hr.safeBM 2 5
  have t8 := hr.safeBM 4 3
  have t9 := hr.safeBM 6 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem coarseB30_18_I6 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 31 d L V 6 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 6 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseB30_18_6_0 hr, coarseB30_18_6_1 hr, coarseB30_18_6_2 hr, coarseB30_18_6_3 hr, coarseB30_18_6_4 hr, coarseB30_18_6_5 hr, coarseB30_18_6_6 hr]

theorem coarseB30_18_7_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 7 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL8 := hr.L_zero 8 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 2
  have t1 := hr.boxL 0
  have t2 := hr.bm 1 7
  have t3 := hr.bm 3 5
  have t4 := hr.bm 4 4
  have t5 := hr.safeBM 0 2
  have t6 := hr.safeBM 0 5
  have t7 := hr.safeBM 0 6
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem coarseB30_18_7_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 7 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL8 := hr.L_zero 8 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 7
  have t2 := hr.bm 2 6
  have t3 := hr.bm 4 4
  have t4 := hr.safeBM 0 2
  have t5 := hr.safeBM 0 3
  have t6 := hr.safeBM 0 6
  have t7 := hr.safeBM 1 5
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem coarseB30_18_7_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 7 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL8 := hr.L_zero 8 (by norm_num)
  have zL12 := hr.L_zero 12 (by norm_num)
  have zL14 := hr.L_zero 14 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 4
  have t1 := hr.boxL 0
  have t2 := hr.bm 3 5
  have t3 := hr.bm 6 6
  have t4 := hr.bm 7 7
  have t5 := hr.safeBM 0 3
  have t6 := hr.safeBM 0 4
  have t7 := hr.safeBM 1 2
  have t8 := hr.safeBM 2 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem coarseB30_18_7_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 7 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 30 by norm_num), sum_support hr.V_zero (show 3 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL12 := hr.L_zero 12 (by norm_num)
  have zL14 := hr.L_zero 14 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 6 6
  have t2 := hr.bm 7 7
  have t3 := hr.safeBM 0 4
  have t4 := hr.safeBM 0 5
  have t5 := hr.safeBM 0 6
  have t6 := hr.safeBM 1 3
  have t7 := hr.safeBM 2 2
  have t8 := hr.safeBM 3 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem coarseB30_18_7_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 7 4) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 30 by norm_num), sum_support hr.V_zero (show 4 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL14 := hr.L_zero 14 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 7 7
  have t2 := hr.safeBM 0 5
  have t3 := hr.safeBM 0 6
  have t4 := hr.safeBM 0 7
  have t5 := hr.safeBM 1 4
  have t6 := hr.safeBM 2 3
  have t7 := hr.safeBM 3 2
  have t8 := hr.safeBM 4 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem coarseB30_18_7_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 7 5) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 30 by norm_num), sum_support hr.V_zero (show 5 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV6 := hr.V_zero 6 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.contain 1
  have t2 := hr.safeBM 0 5
  have t3 := hr.safeBM 0 6
  have t4 := hr.safeBM 0 7
  have t5 := hr.safeBM 1 5
  have t6 := hr.safeBM 2 4
  have t7 := hr.safeBM 3 3
  have t8 := hr.safeBM 4 2
  have t9 := hr.safeBM 5 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem coarseB30_18_7_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 7 6) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 30 by norm_num), sum_support hr.V_zero (show 6 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.safeBM 0 7
  have t3 := hr.safeBM 1 6
  have t4 := hr.safeBM 2 5
  have t5 := hr.safeBM 3 4
  have t6 := hr.safeBM 4 3
  have t7 := hr.safeBM 5 2
  have t8 := hr.safeBM 6 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem coarseB30_18_7_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 7 7) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 7 < 30 by norm_num), sum_support hr.V_zero (show 7 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL8 := hr.L_zero 8 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.contain 1
  have t3 := hr.bm 1 7
  have t4 := hr.safeBM 2 6
  have t5 := hr.safeBM 3 5
  have t6 := hr.safeBM 4 4
  have t7 := hr.safeBM 5 3
  have t8 := hr.safeBM 6 2
  have t9 := hr.safeBM 7 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem coarseB30_18_I7 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 31 d L V 7 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 7 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseB30_18_7_0 hr, coarseB30_18_7_1 hr, coarseB30_18_7_2 hr, coarseB30_18_7_3 hr, coarseB30_18_7_4 hr, coarseB30_18_7_5 hr, coarseB30_18_7_6 hr, coarseB30_18_7_7 hr]

theorem coarseB30_18_8_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 8 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL9 := hr.L_zero 9 (by norm_num)
  have zL16 := hr.L_zero 16 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.Lmon 1
  have t1 := hr.boxL 0
  have t2 := hr.bm 2 7
  have t3 := hr.bm 3 6
  have t4 := hr.bm 4 5
  have t5 := hr.bm 8 8
  have t6 := hr.safeBM 0 1
  have t7 := hr.safeBM 0 7
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7
  linarith

theorem coarseB30_18_8_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 8 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL9 := hr.L_zero 9 (by norm_num)
  have zL14 := hr.L_zero 14 (by norm_num)
  have zL16 := hr.L_zero 16 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 2
  have t1 := hr.boxL 0
  have t2 := hr.bm 3 6
  have t3 := hr.bm 4 5
  have t4 := hr.bm 7 7
  have t5 := hr.bm 8 8
  have t6 := hr.safeBM 0 2
  have t7 := hr.safeBM 0 6
  have t8 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem coarseB30_18_8_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 8 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have zL14 := hr.L_zero 14 (by norm_num)
  have zL16 := hr.L_zero 16 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 4 6
  have t2 := hr.bm 7 7
  have t3 := hr.bm 8 8
  have t4 := hr.safeBM 0 3
  have t5 := hr.safeBM 0 4
  have t6 := hr.safeBM 0 5
  have t7 := hr.safeBM 0 6
  have t8 := hr.safeBM 1 2
  have t9 := hr.safeBM 2 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem coarseB30_18_8_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 8 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 30 by norm_num), sum_support hr.V_zero (show 3 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL12 := hr.L_zero 12 (by norm_num)
  have zL14 := hr.L_zero 14 (by norm_num)
  have zL16 := hr.L_zero 16 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 6 6
  have t2 := hr.bm 7 7
  have t3 := hr.bm 8 8
  have t4 := hr.safeBM 0 4
  have t5 := hr.safeBM 0 5
  have t6 := hr.safeBM 0 6
  have t7 := hr.safeBM 1 3
  have t8 := hr.safeBM 2 2
  have t9 := hr.safeBM 3 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem coarseB30_18_8_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 8 4) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 30 by norm_num), sum_support hr.V_zero (show 4 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL14 := hr.L_zero 14 (by norm_num)
  have zL16 := hr.L_zero 16 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 7 7
  have t2 := hr.bm 8 8
  have t3 := hr.safeBM 0 5
  have t4 := hr.safeBM 0 6
  have t5 := hr.safeBM 0 7
  have t6 := hr.safeBM 1 4
  have t7 := hr.safeBM 2 3
  have t8 := hr.safeBM 3 2
  have t9 := hr.safeBM 4 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem coarseB30_18_8_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 8 5) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 30 by norm_num), sum_support hr.V_zero (show 5 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL16 := hr.L_zero 16 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 8 8
  have t2 := hr.safeBM 0 6
  have t3 := hr.safeBM 0 7
  have t4 := hr.safeBM 0 8
  have t5 := hr.safeBM 1 5
  have t6 := hr.safeBM 2 4
  have t7 := hr.safeBM 3 3
  have t8 := hr.safeBM 4 2
  have t9 := hr.safeBM 5 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem coarseB30_18_8_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 8 6) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 30 by norm_num), sum_support hr.V_zero (show 6 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV7 := hr.V_zero 7 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.safeBM 0 7
  have t3 := hr.safeBM 0 8
  have t4 := hr.safeBM 1 6
  have t5 := hr.safeBM 2 5
  have t6 := hr.safeBM 3 4
  have t7 := hr.safeBM 4 3
  have t8 := hr.safeBM 5 2
  have t9 := hr.safeBM 6 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem coarseB30_18_8_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 8 7) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 30 by norm_num), sum_support hr.V_zero (show 7 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  have t2 := hr.safeBM 0 8
  have t3 := hr.safeBM 1 7
  have t4 := hr.safeBM 2 6
  have t5 := hr.safeBM 3 5
  have t6 := hr.safeBM 4 4
  have t7 := hr.safeBM 5 3
  have t8 := hr.safeBM 6 2
  have t9 := hr.safeBM 7 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem coarseB30_18_8_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 8 8) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 8 < 30 by norm_num), sum_support hr.V_zero (show 8 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL9 := hr.L_zero 9 (by norm_num)
  have zV9 := hr.V_zero 9 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.contain 1
  have t3 := hr.contain 3
  have t4 := hr.contain 4
  have t5 := hr.bm 1 8
  have t6 := hr.bm 3 6
  have t7 := hr.safeBM 0 5
  have t8 := hr.safeBM 2 7
  have t9 := hr.safeBM 5 4
  have t10 := hr.safeBM 6 3
  have t11 := hr.safeBM 7 2
  have t12 := hr.safeBM 8 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem coarseB30_18_I8 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 31 d L V 8 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 8 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseB30_18_8_0 hr, coarseB30_18_8_1 hr, coarseB30_18_8_2 hr, coarseB30_18_8_3 hr, coarseB30_18_8_4 hr, coarseB30_18_8_5 hr, coarseB30_18_8_6 hr, coarseB30_18_8_7 hr, coarseB30_18_8_8 hr]

theorem coarseB30_18_9_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 9 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have zL16 := hr.L_zero 16 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.Lmon 2
  have t1 := hr.boxL 0
  have t2 := hr.bm 1 9
  have t3 := hr.bm 3 7
  have t4 := hr.bm 4 6
  have t5 := hr.bm 5 5
  have t6 := hr.bm 8 8
  have t7 := hr.safeBM 0 2
  have t8 := hr.safeBM 0 7
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem coarseB30_18_9_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 9 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have zL16 := hr.L_zero 16 (by norm_num)
  have zL18 := hr.L_zero 18 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.Lmon 2
  have t1 := hr.boxL 0
  have t2 := hr.bm 3 7
  have t3 := hr.bm 4 6
  have t4 := hr.bm 5 5
  have t5 := hr.bm 8 8
  have t6 := hr.bm 9 9
  have t7 := hr.safeBM 0 2
  have t8 := hr.safeBM 0 7
  have t9 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem coarseB30_18_9_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 9 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have zL14 := hr.L_zero 14 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have zV10 := hr.V_zero 10 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 8
  have t2 := hr.bm 4 6
  have t3 := hr.bm 7 7
  have t4 := hr.safeBM 0 3
  have t5 := hr.safeBM 0 4
  have t6 := hr.safeBM 0 5
  have t7 := hr.safeBM 0 6
  have t8 := hr.safeBM 1 9
  have t9 := hr.safeBM 2 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem coarseB30_18_9_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 9 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 30 by norm_num), sum_support hr.V_zero (show 3 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have zL12 := hr.L_zero 12 (by norm_num)
  have zL16 := hr.L_zero 16 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 9
  have t2 := hr.bm 5 5
  have t3 := hr.bm 6 6
  have t4 := hr.bm 8 8
  have t5 := hr.safeBM 0 4
  have t6 := hr.safeBM 0 6
  have t7 := hr.safeBM 0 7
  have t8 := hr.safeBM 1 3
  have t9 := hr.safeBM 2 2
  have t10 := hr.safeBM 3 1
  have t11 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem coarseB30_18_9_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 9 4) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 30 by norm_num), sum_support hr.V_zero (show 4 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have zL12 := hr.L_zero 12 (by norm_num)
  have zL16 := hr.L_zero 16 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 8
  have t2 := hr.bm 6 6
  have t3 := hr.bm 8 8
  have t4 := hr.safeBM 0 5
  have t5 := hr.safeBM 0 6
  have t6 := hr.safeBM 0 7
  have t7 := hr.safeBM 1 4
  have t8 := hr.safeBM 2 3
  have t9 := hr.safeBM 3 2
  have t10 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 4 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem coarseB30_18_9_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 9 5) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 30 by norm_num), sum_support hr.V_zero (show 5 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 8
  have t2 := hr.safeBM 0 6
  have t3 := hr.safeBM 0 7
  have t4 := hr.safeBM 0 8
  have t5 := hr.safeBM 1 5
  have t6 := hr.safeBM 2 4
  have t7 := hr.safeBM 3 3
  have t8 := hr.safeBM 4 2
  have t9 := hr.wordk 4 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 5 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem coarseB30_18_9_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 9 6) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 30 by norm_num), sum_support hr.V_zero (show 6 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have zV9 := hr.V_zero 9 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 9
  have t2 := hr.safeBM 0 7
  have t3 := hr.safeBM 0 8
  have t4 := hr.safeBM 0 9
  have t5 := hr.safeBM 1 6
  have t6 := hr.safeBM 2 5
  have t7 := hr.safeBM 3 4
  have t8 := hr.safeBM 4 3
  have t9 := hr.safeBM 5 2
  have t10 := hr.safeBM 6 1
  have t11 := hr.wordk 6 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem coarseB30_18_9_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 9 7) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 30 by norm_num), sum_support hr.V_zero (show 7 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.Lmon 8
  have t1 := hr.boxL 0
  have t2 := hr.contain 7
  have t3 := hr.safeBM 0 1
  have t4 := hr.safeBM 0 8
  have t5 := hr.safeBM 1 7
  have t6 := hr.safeBM 2 6
  have t7 := hr.safeBM 3 5
  have t8 := hr.safeBM 4 4
  have t9 := hr.safeBM 5 3
  have t10 := hr.safeBM 6 2
  have t11 := hr.safeBM 7 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem coarseB30_18_9_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 9 8) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 30 by norm_num), sum_support hr.V_zero (show 8 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV9 := hr.V_zero 9 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.safeBM 0 9
  have t3 := hr.safeBM 1 8
  have t4 := hr.safeBM 2 7
  have t5 := hr.safeBM 3 6
  have t6 := hr.safeBM 4 5
  have t7 := hr.safeBM 5 4
  have t8 := hr.safeBM 6 3
  have t9 := hr.safeBM 7 2
  have t10 := hr.safeBM 8 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem coarseB30_18_9_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 9 9) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 9 < 30 by norm_num), sum_support hr.V_zero (show 9 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL10 := hr.L_zero 10 (by norm_num)
  have zV10 := hr.V_zero 10 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.contain 1
  have t3 := hr.bm 1 9
  have t4 := hr.safeBM 2 8
  have t5 := hr.safeBM 3 7
  have t6 := hr.safeBM 4 6
  have t7 := hr.safeBM 5 5
  have t8 := hr.safeBM 6 4
  have t9 := hr.safeBM 7 3
  have t10 := hr.safeBM 8 2
  have t11 := hr.safeBM 9 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem coarseB30_18_I9 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 31 d L V 9 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 9 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseB30_18_9_0 hr, coarseB30_18_9_1 hr, coarseB30_18_9_2 hr, coarseB30_18_9_3 hr, coarseB30_18_9_4 hr, coarseB30_18_9_5 hr, coarseB30_18_9_6 hr, coarseB30_18_9_7 hr, coarseB30_18_9_8 hr, coarseB30_18_9_9 hr]

theorem coarseB30_18_10_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 10 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL11 := hr.L_zero 11 (by norm_num)
  have zL13 := hr.L_zero 13 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 9
  have t2 := hr.bm 3 8
  have t3 := hr.bm 4 7
  have t4 := hr.bm 5 6
  have t5 := hr.bm 5 8
  have t6 := hr.safeBM 0 1
  have t7 := hr.safeBM 0 3
  have t8 := hr.safeBM 0 6
  have t9 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem coarseB30_18_10_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 10 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL11 := hr.L_zero 11 (by norm_num)
  have zL12 := hr.L_zero 12 (by norm_num)
  have zL15 := hr.L_zero 15 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 7
  have t1 := hr.boxL 0
  have t2 := hr.bm 3 9
  have t3 := hr.bm 4 7
  have t4 := hr.bm 6 6
  have t5 := hr.bm 7 8
  have t6 := hr.safeBM 0 2
  have t7 := hr.safeBM 0 4
  have t8 := hr.safeBM 0 5
  have t9 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem coarseB30_18_10_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 10 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL11 := hr.L_zero 11 (by norm_num)
  have zL12 := hr.L_zero 12 (by norm_num)
  have zL17 := hr.L_zero 17 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 3 8
  have t2 := hr.bm 3 9
  have t3 := hr.bm 5 6
  have t4 := hr.bm 8 9
  have t5 := hr.safeBM 0 4
  have t6 := hr.safeBM 0 7
  have t7 := hr.safeBM 0 8
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 1 2
  have t10 := hr.safeBM 2 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem coarseB30_18_10_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 10 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 30 by norm_num), sum_support hr.V_zero (show 3 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL11 := hr.L_zero 11 (by norm_num)
  have zL12 := hr.L_zero 12 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.Lmon 5
  have t1 := hr.boxL 0
  have t2 := hr.bm 1 10
  have t3 := hr.bm 3 8
  have t4 := hr.bm 6 6
  have t5 := hr.safeBM 0 5
  have t6 := hr.safeBM 0 7
  have t7 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 1 4
  have t9 := hr.safeBM 2 2
  have t10 := hr.safeBM 3 1
  have t11 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem coarseB30_18_10_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 10 4) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 30 by norm_num), sum_support hr.V_zero (show 4 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL11 := hr.L_zero 11 (by norm_num)
  have zL16 := hr.L_zero 16 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 9
  have t2 := hr.bm 3 8
  have t3 := hr.bm 8 8
  have t4 := hr.safeBM 0 5
  have t5 := hr.safeBM 0 6
  have t6 := hr.safeBM 0 7
  have t7 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 1 4
  have t9 := hr.safeBM 2 3
  have t10 := hr.safeBM 2 6
  have t11 := hr.safeBM 3 2
  have t12 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 4 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem coarseB30_18_10_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 10 5) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 30 by norm_num), sum_support hr.V_zero (show 5 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL11 := hr.L_zero 11 (by norm_num)
  have zL13 := hr.L_zero 13 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.Lmon 6
  have t1 := hr.boxL 0
  have t2 := hr.bm 3 8
  have t3 := hr.bm 5 8
  have t4 := hr.safeBM 0 6
  have t5 := hr.safeBM 0 8
  have t6 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 1 5
  have t8 := hr.safeBM 1 7
  have t9 := hr.safeBM 2 4
  have t10 := hr.safeBM 3 3
  have t11 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 4 2
  have t13 := hr.safeBM 5 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem coarseB30_18_10_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 10 6) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 30 by norm_num), sum_support hr.V_zero (show 6 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL11 := hr.L_zero 11 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have zV9 := hr.V_zero 9 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 9
  have t2 := hr.safeBM 0 7
  have t3 := hr.safeBM 0 8
  have t4 := hr.safeBM 0 9
  have t5 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 1 6
  have t7 := hr.safeBM 2 5
  have t8 := hr.safeBM 3 4
  have t9 := hr.safeBM 4 3
  have t10 := hr.safeBM 5 2
  have t11 := hr.wordk 5 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 6 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem coarseB30_18_10_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 10 7) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 30 by norm_num), sum_support hr.V_zero (show 7 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV8 := hr.V_zero 8 (by norm_num)
  have zV9 := hr.V_zero 9 (by norm_num)
  have t0 := hr.Lmon 9
  have t1 := hr.boxL 0
  have t2 := hr.safeBM 0 8
  have t3 := hr.safeBM 0 9
  have t4 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 7
  have t6 := hr.safeBM 2 6
  have t7 := hr.safeBM 3 5
  have t8 := hr.safeBM 4 4
  have t9 := hr.safeBM 5 3
  have t10 := hr.safeBM 6 2
  have t11 := hr.safeBM 7 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem coarseB30_18_10_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 10 8) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 30 by norm_num), sum_support hr.V_zero (show 8 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV9 := hr.V_zero 9 (by norm_num)
  have t0 := hr.Lmon 9
  have t1 := hr.boxL 0
  have t2 := hr.L_nonneg 9
  have t3 := hr.safeBM 0 9
  have t4 := hr.safeBM 1 8
  have t5 := hr.safeBM 2 7
  have t6 := hr.safeBM 3 6
  have t7 := hr.safeBM 4 5
  have t8 := hr.safeBM 5 4
  have t9 := hr.safeBM 6 3
  have t10 := hr.safeBM 7 2
  have t11 := hr.safeBM 8 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem coarseB30_18_10_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 10 9) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 30 by norm_num), sum_support hr.V_zero (show 9 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV10 := hr.V_zero 10 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.contain 3
  have t3 := hr.safeBM 0 7
  have t4 := hr.safeBM 0 10
  have t5 := hr.safeBM 1 9
  have t6 := hr.safeBM 2 8
  have t7 := hr.safeBM 4 6
  have t8 := hr.safeBM 5 5
  have t9 := hr.safeBM 6 4
  have t10 := hr.safeBM 7 3
  have t11 := hr.safeBM 8 2
  have t12 := hr.safeBM 9 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem coarseB30_18_10_10 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 10 10) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 10 < 30 by norm_num), sum_support hr.V_zero (show 10 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL11 := hr.L_zero 11 (by norm_num)
  have zV11 := hr.V_zero 11 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.contain 1
  have t3 := hr.contain 9
  have t4 := hr.bm 1 10
  have t5 := hr.safeBM 0 2
  have t6 := hr.safeBM 2 9
  have t7 := hr.safeBM 3 8
  have t8 := hr.safeBM 4 7
  have t9 := hr.safeBM 5 6
  have t10 := hr.safeBM 6 5
  have t11 := hr.safeBM 7 4
  have t12 := hr.safeBM 8 3
  have t13 := hr.safeBM 10 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem coarseB30_18_I10 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 31 d L V 10 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 10 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseB30_18_10_0 hr, coarseB30_18_10_1 hr, coarseB30_18_10_2 hr, coarseB30_18_10_3 hr, coarseB30_18_10_4 hr, coarseB30_18_10_5 hr, coarseB30_18_10_6 hr, coarseB30_18_10_7 hr, coarseB30_18_10_8 hr, coarseB30_18_10_9 hr, coarseB30_18_10_10 hr]

end Leanify.Extension
end

section
-- from `Leanify.Extension.Data.CB_1`
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

namespace Leanify.Extension

theorem coarseB30_18_11_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 11 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL12 := hr.L_zero 12 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.boxL 0
  have t2 := hr.bm 3 9
  have t3 := hr.bm 4 8
  have t4 := hr.bm 5 7
  have t5 := hr.bm 6 6
  have t6 := hr.safeBM 0 1
  have t7 := hr.safeBM 0 2
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8
  linarith

theorem coarseB30_18_11_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 11 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL12 := hr.L_zero 12 (by norm_num)
  have zL13 := hr.L_zero 13 (by norm_num)
  have zL14 := hr.L_zero 14 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.boxL 0
  have t2 := hr.bm 3 9
  have t3 := hr.bm 5 8
  have t4 := hr.bm 6 6
  have t5 := hr.bm 7 7
  have t6 := hr.safeBM 0 2
  have t7 := hr.safeBM 0 4
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem coarseB30_18_11_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 11 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL12 := hr.L_zero 12 (by norm_num)
  have zL16 := hr.L_zero 16 (by norm_num)
  have zL18 := hr.L_zero 18 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.boxL 0
  have t2 := hr.bm 5 7
  have t3 := hr.bm 6 6
  have t4 := hr.bm 8 8
  have t5 := hr.bm 9 9
  have t6 := hr.safeBM 0 3
  have t7 := hr.safeBM 0 4
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 1 2
  have t10 := hr.safeBM 2 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem coarseB30_18_11_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 11 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 30 by norm_num), sum_support hr.V_zero (show 3 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL12 := hr.L_zero 12 (by norm_num)
  have zL14 := hr.L_zero 14 (by norm_num)
  have zL16 := hr.L_zero 16 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.boxL 0
  have t2 := hr.bm 1 11
  have t3 := hr.bm 6 6
  have t4 := hr.bm 7 7
  have t5 := hr.bm 8 8
  have t6 := hr.safeBM 0 4
  have t7 := hr.safeBM 0 5
  have t8 := hr.safeBM 0 7
  have t9 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 1 3
  have t11 := hr.safeBM 2 2
  have t12 := hr.safeBM 3 1
  have t13 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem coarseB30_18_11_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 11 4) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 30 by norm_num), sum_support hr.V_zero (show 4 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL12 := hr.L_zero 12 (by norm_num)
  have zL14 := hr.L_zero 14 (by norm_num)
  have zL16 := hr.L_zero 16 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.boxL 0
  have t2 := hr.bm 2 10
  have t3 := hr.bm 7 7
  have t4 := hr.bm 8 8
  have t5 := hr.safeBM 0 5
  have t6 := hr.safeBM 0 6
  have t7 := hr.safeBM 0 7
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 1 4
  have t10 := hr.safeBM 2 3
  have t11 := hr.safeBM 3 2
  have t12 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 4 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem coarseB30_18_11_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 11 5) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 30 by norm_num), sum_support hr.V_zero (show 5 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL12 := hr.L_zero 12 (by norm_num)
  have zL16 := hr.L_zero 16 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.boxL 0
  have t2 := hr.bm 3 9
  have t3 := hr.bm 8 8
  have t4 := hr.safeBM 0 6
  have t5 := hr.safeBM 0 7
  have t6 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 1 5
  have t8 := hr.safeBM 2 4
  have t9 := hr.safeBM 3 3
  have t10 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 4 2
  have t12 := hr.safeBM 5 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem coarseB30_18_11_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 11 6) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 30 by norm_num), sum_support hr.V_zero (show 6 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL13 := hr.L_zero 13 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.boxL 0
  have t2 := hr.bm 4 9
  have t3 := hr.safeBM 0 7
  have t4 := hr.safeBM 0 8
  have t5 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 1 6
  have t7 := hr.safeBM 2 5
  have t8 := hr.safeBM 3 4
  have t9 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 4 3
  have t11 := hr.safeBM 5 2
  have t12 := hr.safeBM 6 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem coarseB30_18_11_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 11 7) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 30 by norm_num), sum_support hr.V_zero (show 7 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV8 := hr.V_zero 8 (by norm_num)
  have zV9 := hr.V_zero 9 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.boxL 0
  have t2 := hr.safeBM 0 8
  have t3 := hr.safeBM 0 9
  have t4 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 7
  have t6 := hr.safeBM 2 6
  have t7 := hr.safeBM 3 5
  have t8 := hr.safeBM 4 4
  have t9 := hr.safeBM 5 3
  have t10 := hr.safeBM 6 2
  have t11 := hr.safeBM 7 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem coarseB30_18_11_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 11 8) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 30 by norm_num), sum_support hr.V_zero (show 8 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL12 := hr.L_zero 12 (by norm_num)
  have zV9 := hr.V_zero 9 (by norm_num)
  have zV10 := hr.V_zero 10 (by norm_num)
  have zV11 := hr.V_zero 11 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 11
  have t2 := hr.safeBM 0 9
  have t3 := hr.safeBM 0 10
  have t4 := hr.safeBM 0 11
  have t5 := hr.safeBM 1 8
  have t6 := hr.safeBM 2 7
  have t7 := hr.safeBM 3 6
  have t8 := hr.safeBM 4 5
  have t9 := hr.safeBM 5 4
  have t10 := hr.safeBM 6 3
  have t11 := hr.safeBM 7 2
  have t12 := hr.safeBM 8 1
  have t13 := hr.word2 8 11 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem coarseB30_18_11_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 11 9) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 30 by norm_num), sum_support hr.V_zero (show 9 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV10 := hr.V_zero 10 (by norm_num)
  have zV11 := hr.V_zero 11 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.contain 4
  have t2 := hr.safeBM 0 6
  have t3 := hr.safeBM 0 10
  have t4 := hr.safeBM 0 11
  have t5 := hr.safeBM 1 9
  have t6 := hr.safeBM 2 8
  have t7 := hr.safeBM 3 7
  have t8 := hr.safeBM 4 6
  have t9 := hr.safeBM 5 5
  have t10 := hr.safeBM 6 4
  have t11 := hr.safeBM 7 3
  have t12 := hr.safeBM 8 2
  have t13 := hr.safeBM 9 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem coarseB30_18_11_10 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 11 10) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 30 by norm_num), sum_support hr.V_zero (show 10 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV11 := hr.V_zero 11 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.contain 1
  have t2 := hr.L_nonneg 11
  have t3 := hr.bm 1 10
  have t4 := hr.safeBM 0 11
  have t5 := hr.safeBM 2 9
  have t6 := hr.safeBM 3 8
  have t7 := hr.safeBM 4 7
  have t8 := hr.safeBM 5 6
  have t9 := hr.safeBM 6 5
  have t10 := hr.safeBM 7 4
  have t11 := hr.safeBM 8 3
  have t12 := hr.safeBM 9 2
  have t13 := hr.safeBM 10 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem coarseB30_18_11_11 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 11 11) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 11 < 30 by norm_num), sum_support hr.V_zero (show 11 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL12 := hr.L_zero 12 (by norm_num)
  have zV12 := hr.V_zero 12 (by norm_num)
  have t0 := hr.contain 0
  have t1 := hr.boxL 0
  have t2 := hr.contain 2
  have t3 := hr.contain 5
  have t4 := hr.bm 5 7
  have t5 := hr.safeBM 0 10
  have t6 := hr.safeBM 1 11
  have t7 := hr.safeBM 3 9
  have t8 := hr.safeBM 4 8
  have t9 := hr.safeBM 6 6
  have t10 := hr.safeBM 7 5
  have t11 := hr.safeBM 8 4
  have t12 := hr.safeBM 9 3
  have t13 := hr.safeBM 10 2
  have t14 := hr.safeBM 11 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem coarseB30_18_I11 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 31 d L V 11 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 11 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseB30_18_11_0 hr, coarseB30_18_11_1 hr, coarseB30_18_11_2 hr, coarseB30_18_11_3 hr, coarseB30_18_11_4 hr, coarseB30_18_11_5 hr, coarseB30_18_11_6 hr, coarseB30_18_11_7 hr, coarseB30_18_11_8 hr, coarseB30_18_11_9 hr, coarseB30_18_11_10 hr, coarseB30_18_11_11 hr]

theorem coarseB30_18_12_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 12 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL13 := hr.L_zero 13 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.Lmon 11
  have t2 := hr.boxL 0
  have t3 := hr.bm 2 11
  have t4 := hr.bm 4 9
  have t5 := hr.bm 5 8
  have t6 := hr.bm 6 7
  have t7 := hr.safeBM 0 1
  have t8 := hr.safeBM 0 3
  have t9 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem coarseB30_18_12_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 12 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL13 := hr.L_zero 13 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.Lmon 11
  have t2 := hr.boxL 0
  have t3 := hr.bm 1 12
  have t4 := hr.bm 4 9
  have t5 := hr.bm 5 8
  have t6 := hr.bm 6 7
  have t7 := hr.safeBM 0 2
  have t8 := hr.safeBM 0 3
  have t9 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 1 1
  have t11 := hr.safeBM 1 3
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem coarseB30_18_12_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 12 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL13 := hr.L_zero 13 (by norm_num)
  have zL14 := hr.L_zero 14 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.Lmon 11
  have t2 := hr.boxL 0
  have t3 := hr.bm 4 9
  have t4 := hr.bm 5 8
  have t5 := hr.bm 6 7
  have t6 := hr.bm 7 7
  have t7 := hr.safeBM 0 3
  have t8 := hr.safeBM 0 6
  have t9 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 1 2
  have t11 := hr.safeBM 2 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem coarseB30_18_12_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 12 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 30 by norm_num), sum_support hr.V_zero (show 3 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL13 := hr.L_zero 13 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.Lmon 11
  have t2 := hr.boxL 0
  have t3 := hr.bm 1 12
  have t4 := hr.bm 5 8
  have t5 := hr.bm 6 7
  have t6 := hr.safeBM 0 4
  have t7 := hr.safeBM 0 5
  have t8 := hr.safeBM 0 8
  have t9 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 1 3
  have t11 := hr.safeBM 2 2
  have t12 := hr.safeBM 3 1
  have t13 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem coarseB30_18_12_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 12 4) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 30 by norm_num), sum_support hr.V_zero (show 4 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL13 := hr.L_zero 13 (by norm_num)
  have zL14 := hr.L_zero 14 (by norm_num)
  have zL16 := hr.L_zero 16 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 5
  have t1 := hr.Lmon 6
  have t2 := hr.Lmon 10
  have t3 := hr.Lmon 11
  have t4 := hr.boxL 0
  have t5 := hr.bm 2 12
  have t6 := hr.bm 6 7
  have t7 := hr.bm 8 8
  have t8 := hr.safeBM 0 5
  have t9 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 1 4
  have t11 := hr.safeBM 2 3
  have t12 := hr.safeBM 3 2
  have t13 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.safeBM 4 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem coarseB30_18_12_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 12 5) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 30 by norm_num), sum_support hr.V_zero (show 5 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL13 := hr.L_zero 13 (by norm_num)
  have zL16 := hr.L_zero 16 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 6
  have t1 := hr.Lmon 10
  have t2 := hr.Lmon 11
  have t3 := hr.boxL 0
  have t4 := hr.bm 2 11
  have t5 := hr.bm 6 7
  have t6 := hr.bm 8 8
  have t7 := hr.safeBM 0 6
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 1 5
  have t10 := hr.safeBM 2 4
  have t11 := hr.safeBM 3 3
  have t12 := hr.safeBM 4 2
  have t13 := hr.wordk 4 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.safeBM 5 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem coarseB30_18_12_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 12 6) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 30 by norm_num), sum_support hr.V_zero (show 6 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL13 := hr.L_zero 13 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.boxL 0
  have t2 := hr.bm 1 12
  have t3 := hr.bm 4 9
  have t4 := hr.safeBM 0 7
  have t5 := hr.safeBM 0 8
  have t6 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 1 6
  have t8 := hr.safeBM 2 5
  have t9 := hr.safeBM 3 4
  have t10 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 4 3
  have t12 := hr.safeBM 5 2
  have t13 := hr.safeBM 6 1
  have t14 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem coarseB30_18_12_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 12 7) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 30 by norm_num), sum_support hr.V_zero (show 7 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL13 := hr.L_zero 13 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have zV9 := hr.V_zero 9 (by norm_num)
  have zV10 := hr.V_zero 10 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.boxL 0
  have t2 := hr.bm 2 11
  have t3 := hr.safeBM 0 8
  have t4 := hr.safeBM 0 9
  have t5 := hr.safeBM 0 10
  have t6 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 1 7
  have t8 := hr.safeBM 2 6
  have t9 := hr.safeBM 3 5
  have t10 := hr.safeBM 4 4
  have t11 := hr.safeBM 5 3
  have t12 := hr.safeBM 6 2
  have t13 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.safeBM 7 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem coarseB30_18_12_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 12 8) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 30 by norm_num), sum_support hr.V_zero (show 8 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL14 := hr.L_zero 14 (by norm_num)
  have zL15 := hr.L_zero 15 (by norm_num)
  have zV9 := hr.V_zero 9 (by norm_num)
  have zV10 := hr.V_zero 10 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.boxL 0
  have t2 := hr.bm 2 12
  have t3 := hr.bm 3 12
  have t4 := hr.safeBM 0 9
  have t5 := hr.safeBM 0 10
  have t6 := hr.safeBM 1 8
  have t7 := hr.safeBM 2 7
  have t8 := hr.safeBM 3 6
  have t9 := hr.safeBM 4 5
  have t10 := hr.safeBM 5 4
  have t11 := hr.safeBM 6 3
  have t12 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 7 2
  have t14 := hr.word2 7 11 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.safeBM 8 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem coarseB30_18_12_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 12 9) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 30 by norm_num), sum_support hr.V_zero (show 9 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL16 := hr.L_zero 16 (by norm_num)
  have zV10 := hr.V_zero 10 (by norm_num)
  have zV11 := hr.V_zero 11 (by norm_num)
  have t0 := hr.Lmon 11
  have t1 := hr.boxL 0
  have t2 := hr.bm 4 12
  have t3 := hr.safeBM 0 10
  have t4 := hr.safeBM 0 11
  have t5 := hr.safeBM 1 9
  have t6 := hr.safeBM 2 8
  have t7 := hr.safeBM 3 7
  have t8 := hr.safeBM 4 6
  have t9 := hr.safeBM 5 5
  have t10 := hr.safeBM 6 4
  have t11 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 7 3
  have t13 := hr.safeBM 8 2
  have t14 := hr.safeBM 9 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem coarseB30_18_12_10 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 12 10) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 30 by norm_num), sum_support hr.V_zero (show 10 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV11 := hr.V_zero 11 (by norm_num)
  have zV12 := hr.V_zero 12 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.contain 2
  have t2 := hr.safeBM 0 9
  have t3 := hr.safeBM 0 11
  have t4 := hr.safeBM 0 12
  have t5 := hr.safeBM 1 10
  have t6 := hr.safeBM 2 9
  have t7 := hr.safeBM 3 8
  have t8 := hr.safeBM 4 7
  have t9 := hr.safeBM 5 6
  have t10 := hr.safeBM 6 5
  have t11 := hr.safeBM 7 4
  have t12 := hr.safeBM 8 3
  have t13 := hr.safeBM 9 2
  have t14 := hr.safeBM 10 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem coarseB30_18_12_11 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 12 11) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 30 by norm_num), sum_support hr.V_zero (show 11 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV12 := hr.V_zero 12 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.contain 1
  have t2 := hr.L_nonneg 12
  have t3 := hr.bm 1 11
  have t4 := hr.safeBM 0 12
  have t5 := hr.safeBM 2 10
  have t6 := hr.safeBM 3 9
  have t7 := hr.safeBM 4 8
  have t8 := hr.safeBM 5 7
  have t9 := hr.safeBM 6 6
  have t10 := hr.safeBM 7 5
  have t11 := hr.safeBM 8 4
  have t12 := hr.safeBM 9 3
  have t13 := hr.safeBM 10 2
  have t14 := hr.safeBM 11 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem coarseB30_18_12_12 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 12 12) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 12 < 30 by norm_num), sum_support hr.V_zero (show 12 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL13 := hr.L_zero 13 (by norm_num)
  have zV13 := hr.V_zero 13 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.contain 5
  have t3 := hr.bm 5 8
  have t4 := hr.safeBM 1 12
  have t5 := hr.safeBM 2 11
  have t6 := hr.safeBM 3 10
  have t7 := hr.safeBM 4 9
  have t8 := hr.safeBM 6 7
  have t9 := hr.safeBM 7 6
  have t10 := hr.safeBM 8 5
  have t11 := hr.safeBM 9 4
  have t12 := hr.safeBM 10 3
  have t13 := hr.safeBM 11 2
  have t14 := hr.safeBM 12 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem coarseB30_18_I12 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 31 d L V 12 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 12 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseB30_18_12_0 hr, coarseB30_18_12_1 hr, coarseB30_18_12_2 hr, coarseB30_18_12_3 hr, coarseB30_18_12_4 hr, coarseB30_18_12_5 hr, coarseB30_18_12_6 hr, coarseB30_18_12_7 hr, coarseB30_18_12_8 hr, coarseB30_18_12_9 hr, coarseB30_18_12_10 hr, coarseB30_18_12_11 hr, coarseB30_18_12_12 hr]

theorem coarseB30_18_13_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 13 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL14 := hr.L_zero 14 (by norm_num)
  have zL17 := hr.L_zero 17 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.Lmon 11
  have t2 := hr.boxL 0
  have t3 := hr.bm 3 11
  have t4 := hr.bm 4 13
  have t5 := hr.bm 5 9
  have t6 := hr.bm 6 8
  have t7 := hr.bm 7 7
  have t8 := hr.safeBM 0 1
  have t9 := hr.safeBM 0 2
  have t10 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  linarith

theorem coarseB30_18_13_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 13 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL14 := hr.L_zero 14 (by norm_num)
  have zL15 := hr.L_zero 15 (by norm_num)
  have zL16 := hr.L_zero 16 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.Lmon 11
  have t2 := hr.boxL 0
  have t3 := hr.bm 2 13
  have t4 := hr.bm 4 12
  have t5 := hr.bm 5 9
  have t6 := hr.bm 6 8
  have t7 := hr.bm 7 7
  have t8 := hr.safeBM 0 3
  have t9 := hr.safeBM 0 4
  have t10 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem coarseB30_18_13_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 13 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL14 := hr.L_zero 14 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have t0 := hr.Lmon 3
  have t1 := hr.Lmon 10
  have t2 := hr.Lmon 11
  have t3 := hr.Lmon 12
  have t4 := hr.boxL 0
  have t5 := hr.bm 1 13
  have t6 := hr.bm 5 9
  have t7 := hr.bm 6 8
  have t8 := hr.bm 7 7
  have t9 := hr.safeBM 0 3
  have t10 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 1 2
  have t12 := hr.safeBM 2 1
  have t13 := hr.wordk 2 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem coarseB30_18_13_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 13 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 3 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL14 := hr.L_zero 14 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.Lmon 11
  have t2 := hr.Lmon 12
  have t3 := hr.boxL 0
  have t4 := hr.bm 1 13
  have t5 := hr.bm 5 9
  have t6 := hr.bm 6 8
  have t7 := hr.bm 7 7
  have t8 := hr.safeBM 0 4
  have t9 := hr.safeBM 0 5
  have t10 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 1 3
  have t12 := hr.safeBM 2 2
  have t13 := hr.safeBM 3 1
  have t14 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem coarseB30_18_13_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 13 4) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 4 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL14 := hr.L_zero 14 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.Lmon 11
  have t2 := hr.boxL 0
  have t3 := hr.bm 1 13
  have t4 := hr.bm 2 12
  have t5 := hr.bm 6 8
  have t6 := hr.bm 7 7
  have t7 := hr.safeBM 0 5
  have t8 := hr.safeBM 0 6
  have t9 := hr.safeBM 0 8
  have t10 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 1 4
  have t12 := hr.safeBM 2 3
  have t13 := hr.safeBM 3 2
  have t14 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.safeBM 4 1
  have t16 := hr.word2 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem coarseB30_18_13_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 13 5) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 5 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL14 := hr.L_zero 14 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.boxL 0
  have t2 := hr.bm 1 12
  have t3 := hr.bm 2 12
  have t4 := hr.bm 3 11
  have t5 := hr.bm 7 7
  have t6 := hr.safeBM 0 6
  have t7 := hr.safeBM 0 7
  have t8 := hr.safeBM 0 8
  have t9 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 1 5
  have t11 := hr.safeBM 2 4
  have t12 := hr.safeBM 3 3
  have t13 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.safeBM 4 2
  have t15 := hr.word2 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.safeBM 5 1
  have t17 := hr.word2 5 12 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17
  linarith

theorem coarseB30_18_13_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 13 6) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 6 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL14 := hr.L_zero 14 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have zV9 := hr.V_zero 9 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.boxL 0
  have t2 := hr.bm 1 13
  have t3 := hr.bm 2 12
  have t4 := hr.bm 3 11
  have t5 := hr.safeBM 0 7
  have t6 := hr.safeBM 0 8
  have t7 := hr.safeBM 0 9
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 1 6
  have t10 := hr.safeBM 2 5
  have t11 := hr.safeBM 3 4
  have t12 := hr.safeBM 4 3
  have t13 := hr.wordk 4 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.safeBM 5 2
  have t15 := hr.word2 5 12 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.safeBM 6 1
  have t17 := hr.word2 6 11 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17
  linarith

theorem coarseB30_18_13_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 13 7) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 7 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL14 := hr.L_zero 14 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have zV9 := hr.V_zero 9 (by norm_num)
  have zV10 := hr.V_zero 10 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 12
  have t2 := hr.safeBM 0 8
  have t3 := hr.safeBM 0 9
  have t4 := hr.safeBM 0 10
  have t5 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 1 7
  have t7 := hr.safeBM 2 6
  have t8 := hr.safeBM 3 5
  have t9 := hr.safeBM 4 4
  have t10 := hr.safeBM 5 3
  have t11 := hr.word2 6 11 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 7 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem coarseB30_18_13_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 13 8) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 8 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL14 := hr.L_zero 14 (by norm_num)
  have zV9 := hr.V_zero 9 (by norm_num)
  have zV10 := hr.V_zero 10 (by norm_num)
  have zV11 := hr.V_zero 11 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 13
  have t2 := hr.bm 3 11
  have t3 := hr.safeBM 0 4
  have t4 := hr.safeBM 0 9
  have t5 := hr.safeBM 0 10
  have t6 := hr.safeBM 0 11
  have t7 := hr.safeBM 1 8
  have t8 := hr.safeBM 2 7
  have t9 := hr.safeBM 3 6
  have t10 := hr.safeBM 4 5
  have t11 := hr.word2 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 5 4
  have t13 := hr.word2 5 12 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.safeBM 6 3
  have t15 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.safeBM 7 2
  have t17 := hr.safeBM 8 1
  have t18 := hr.word2 8 11 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18
  linarith

theorem coarseB30_18_13_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 13 9) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 9 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV10 := hr.V_zero 10 (by norm_num)
  have zV11 := hr.V_zero 11 (by norm_num)
  have zV12 := hr.V_zero 12 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 4
  have t2 := hr.safeBM 0 10
  have t3 := hr.safeBM 0 11
  have t4 := hr.safeBM 0 12
  have t5 := hr.safeBM 1 9
  have t6 := hr.safeBM 2 8
  have t7 := hr.safeBM 3 7
  have t8 := hr.safeBM 4 6
  have t9 := hr.word2 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 5 5
  have t11 := hr.safeBM 6 4
  have t12 := hr.word2 6 11 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.safeBM 7 3
  have t15 := hr.safeBM 8 2
  have t16 := hr.safeBM 9 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem coarseB30_18_13_10 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 13 10) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 10 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL14 := hr.L_zero 14 (by norm_num)
  have zV11 := hr.V_zero 11 (by norm_num)
  have zV12 := hr.V_zero 12 (by norm_num)
  have zV13 := hr.V_zero 13 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 13
  have t2 := hr.safeBM 0 11
  have t3 := hr.safeBM 0 12
  have t4 := hr.safeBM 0 13
  have t5 := hr.safeBM 1 10
  have t6 := hr.safeBM 2 9
  have t7 := hr.safeBM 3 8
  have t8 := hr.safeBM 4 7
  have t9 := hr.word2 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 5 6
  have t11 := hr.safeBM 6 5
  have t12 := hr.safeBM 7 4
  have t13 := hr.safeBM 8 3
  have t14 := hr.safeBM 9 2
  have t15 := hr.safeBM 10 1
  have t16 := hr.word2 10 7 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem coarseB30_18_13_11 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 13 11) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 11 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV12 := hr.V_zero 12 (by norm_num)
  have t0 := hr.Lmon 12
  have t1 := hr.boxL 0
  have t2 := hr.contain 5
  have t3 := hr.safeBM 0 7
  have t4 := hr.safeBM 0 12
  have t5 := hr.safeBM 1 11
  have t6 := hr.safeBM 2 10
  have t7 := hr.safeBM 3 9
  have t8 := hr.safeBM 4 8
  have t9 := hr.safeBM 5 7
  have t10 := hr.safeBM 6 6
  have t11 := hr.safeBM 7 5
  have t12 := hr.safeBM 8 4
  have t13 := hr.safeBM 9 3
  have t14 := hr.safeBM 10 2
  have t15 := hr.safeBM 11 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem coarseB30_18_13_12 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 13 12) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 12 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV13 := hr.V_zero 13 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.L_nonneg 13
  have t2 := hr.safeBM 0 13
  have t3 := hr.safeBM 1 12
  have t4 := hr.safeBM 2 11
  have t5 := hr.safeBM 3 10
  have t6 := hr.safeBM 4 9
  have t7 := hr.safeBM 5 8
  have t8 := hr.safeBM 6 7
  have t9 := hr.safeBM 7 6
  have t10 := hr.safeBM 8 5
  have t11 := hr.safeBM 9 4
  have t12 := hr.safeBM 10 3
  have t13 := hr.safeBM 11 2
  have t14 := hr.safeBM 12 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem coarseB30_18_13_13 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 13 13) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 13 < 30 by norm_num), sum_support hr.V_zero (show 13 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL14 := hr.L_zero 14 (by norm_num)
  have zV14 := hr.V_zero 14 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.contain 2
  have t2 := hr.contain 6
  have t3 := hr.bm 6 8
  have t4 := hr.safeBM 0 2
  have t5 := hr.safeBM 1 13
  have t6 := hr.safeBM 2 12
  have t7 := hr.safeBM 3 11
  have t8 := hr.safeBM 4 10
  have t9 := hr.safeBM 5 9
  have t10 := hr.safeBM 7 7
  have t11 := hr.safeBM 8 6
  have t12 := hr.safeBM 9 5
  have t13 := hr.safeBM 10 4
  have t14 := hr.safeBM 11 3
  have t15 := hr.safeBM 12 2
  have t16 := hr.safeBM 13 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem coarseB30_18_I13 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 31 d L V 13 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 13 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseB30_18_13_0 hr, coarseB30_18_13_1 hr, coarseB30_18_13_2 hr, coarseB30_18_13_3 hr, coarseB30_18_13_4 hr, coarseB30_18_13_5 hr, coarseB30_18_13_6 hr, coarseB30_18_13_7 hr, coarseB30_18_13_8 hr, coarseB30_18_13_9 hr, coarseB30_18_13_10 hr, coarseB30_18_13_11 hr, coarseB30_18_13_12 hr, coarseB30_18_13_13 hr]

theorem coarseB30_18_14_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 14 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL15 := hr.L_zero 15 (by norm_num)
  have zL19 := hr.L_zero 19 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.boxL 0
  have t2 := hr.bm 2 13
  have t3 := hr.bm 3 12
  have t4 := hr.bm 5 14
  have t5 := hr.bm 6 9
  have t6 := hr.bm 7 8
  have t7 := hr.safeBM 0 1
  have t8 := hr.safeBM 0 4
  have t9 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9
  linarith

theorem coarseB30_18_14_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 14 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL15 := hr.L_zero 15 (by norm_num)
  have zL16 := hr.L_zero 16 (by norm_num)
  have zL17 := hr.L_zero 17 (by norm_num)
  have zL18 := hr.L_zero 18 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.Lmon 11
  have t2 := hr.boxL 0
  have t3 := hr.bm 2 14
  have t4 := hr.bm 3 13
  have t5 := hr.bm 5 12
  have t6 := hr.bm 5 13
  have t7 := hr.bm 6 9
  have t8 := hr.bm 7 8
  have t9 := hr.safeBM 0 3
  have t10 := hr.safeBM 0 4
  have t11 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 1 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem coarseB30_18_14_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 14 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL15 := hr.L_zero 15 (by norm_num)
  have zL18 := hr.L_zero 18 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.Lmon 11
  have t2 := hr.Lmon 12
  have t3 := hr.boxL 0
  have t4 := hr.bm 1 14
  have t5 := hr.bm 3 12
  have t6 := hr.bm 5 13
  have t7 := hr.bm 6 9
  have t8 := hr.bm 7 8
  have t9 := hr.safeBM 0 4
  have t10 := hr.safeBM 0 5
  have t11 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 1 2
  have t13 := hr.safeBM 2 1
  have t14 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
  linarith

theorem coarseB30_18_14_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 14 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 3 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL15 := hr.L_zero 15 (by norm_num)
  have zL17 := hr.L_zero 17 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.Lmon 11
  have t2 := hr.boxL 0
  have t3 := hr.bm 1 1
  have t4 := hr.bm 1 14
  have t5 := hr.bm 2 13
  have t6 := hr.bm 5 12
  have t7 := hr.bm 6 9
  have t8 := hr.bm 7 8
  have t9 := hr.safeBM 0 4
  have t10 := hr.safeBM 0 5
  have t11 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 1 3
  have t13 := hr.safeBM 2 2
  have t14 := hr.safeBM 3 1
  have t15 := hr.word2 3 13 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem coarseB30_18_14_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 14 4) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 4 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL15 := hr.L_zero 15 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have zV9 := hr.V_zero 9 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.Lmon 11
  have t2 := hr.boxL 0
  have t3 := hr.bm 2 13
  have t4 := hr.bm 3 12
  have t5 := hr.bm 6 9
  have t6 := hr.bm 7 8
  have t7 := hr.safeBM 0 5
  have t8 := hr.safeBM 0 6
  have t9 := hr.safeBM 0 9
  have t10 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 1 4
  have t12 := hr.safeBM 2 3
  have t13 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.safeBM 3 2
  have t15 := hr.word2 3 13 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.safeBM 4 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem coarseB30_18_14_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 14 5) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 5 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL15 := hr.L_zero 15 (by norm_num)
  have zL18 := hr.L_zero 18 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.boxL 0
  have t2 := hr.bm 3 12
  have t3 := hr.bm 7 8
  have t4 := hr.bm 9 9
  have t5 := hr.safeBM 0 6
  have t6 := hr.safeBM 0 7
  have t7 := hr.safeBM 0 8
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 1 5
  have t10 := hr.safeBM 2 4
  have t11 := hr.word2 3 13 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 4 2
  have t13 := hr.safeBM 5 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem coarseB30_18_14_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 14 6) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 6 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL15 := hr.L_zero 15 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have zV9 := hr.V_zero 9 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.boxL 0
  have t2 := hr.bm 3 12
  have t3 := hr.bm 4 11
  have t4 := hr.safeBM 0 7
  have t5 := hr.safeBM 0 8
  have t6 := hr.safeBM 0 9
  have t7 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 1 6
  have t9 := hr.safeBM 2 5
  have t10 := hr.safeBM 3 4
  have t11 := hr.word2 3 13 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.wordk 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 4 3
  have t14 := hr.word2 4 12 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.word2 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.safeBM 5 2
  have t17 := hr.safeBM 6 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17
  linarith

theorem coarseB30_18_14_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 14 7) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 7 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL15 := hr.L_zero 15 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have zV9 := hr.V_zero 9 (by norm_num)
  have zV10 := hr.V_zero 10 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 13
  have t2 := hr.bm 3 12
  have t3 := hr.safeBM 0 8
  have t4 := hr.safeBM 0 9
  have t5 := hr.safeBM 0 10
  have t6 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 1 7
  have t8 := hr.safeBM 2 6
  have t9 := hr.safeBM 3 5
  have t10 := hr.safeBM 4 4
  have t11 := hr.safeBM 5 3
  have t12 := hr.word2 5 11 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 6 2
  have t14 := hr.word2 6 10 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.word2 6 11 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.safeBM 7 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17
  linarith

theorem coarseB30_18_14_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 14 8) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 8 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL15 := hr.L_zero 15 (by norm_num)
  have zV9 := hr.V_zero 9 (by norm_num)
  have zV10 := hr.V_zero 10 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 3 12
  have t2 := hr.bm 4 11
  have t3 := hr.safeBM 0 3
  have t4 := hr.safeBM 0 9
  have t5 := hr.safeBM 0 10
  have t6 := hr.safeBM 1 8
  have t7 := hr.safeBM 2 7
  have t8 := hr.safeBM 3 6
  have t9 := hr.word2 3 13 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 4 5
  have t11 := hr.safeBM 5 4
  have t12 := hr.word2 5 11 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 6 3
  have t14 := hr.word2 6 11 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.safeBM 7 2
  have t17 := hr.safeBM 8 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17
  linarith

theorem coarseB30_18_14_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 14 9) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 9 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL15 := hr.L_zero 15 (by norm_num)
  have zV10 := hr.V_zero 10 (by norm_num)
  have zV12 := hr.V_zero 12 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.boxL 0
  have t2 := hr.bm 2 13
  have t3 := hr.bm 4 6
  have t4 := hr.safeBM 0 10
  have t5 := hr.safeBM 0 12
  have t6 := hr.safeBM 1 9
  have t7 := hr.safeBM 2 8
  have t8 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 3 7
  have t10 := hr.safeBM 4 6
  have t11 := hr.word2 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 5 5
  have t13 := hr.safeBM 6 4
  have t14 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.safeBM 7 3
  have t16 := hr.safeBM 8 2
  have t17 := hr.word2 8 8 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.safeBM 9 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18
  linarith

theorem coarseB30_18_14_10 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 14 10) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 10 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV11 := hr.V_zero 11 (by norm_num)
  have zV13 := hr.V_zero 13 (by norm_num)
  have t0 := hr.Lmon 11
  have t1 := hr.boxL 0
  have t2 := hr.safeBM 0 7
  have t3 := hr.safeBM 0 11
  have t4 := hr.safeBM 0 13
  have t5 := hr.safeBM 1 10
  have t6 := hr.safeBM 2 9
  have t7 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 3 8
  have t9 := hr.safeBM 4 7
  have t10 := hr.word2 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 5 6
  have t12 := hr.safeBM 6 5
  have t13 := hr.safeBM 7 4
  have t14 := hr.word2 7 9 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.safeBM 8 3
  have t16 := hr.safeBM 9 2
  have t17 := hr.safeBM 10 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17
  linarith

theorem coarseB30_18_14_11 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 14 11) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 11 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV12 := hr.V_zero 12 (by norm_num)
  have zV13 := hr.V_zero 13 (by norm_num)
  have zV14 := hr.V_zero 14 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 12
  have t2 := hr.safeBM 0 13
  have t3 := hr.safeBM 0 14
  have t4 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 11
  have t6 := hr.safeBM 2 10
  have t7 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 3 9
  have t9 := hr.safeBM 4 8
  have t10 := hr.safeBM 5 7
  have t11 := hr.safeBM 6 6
  have t12 := hr.safeBM 7 5
  have t13 := hr.safeBM 8 4
  have t14 := hr.safeBM 9 3
  have t15 := hr.safeBM 10 2
  have t16 := hr.safeBM 11 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem coarseB30_18_14_12 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 14 12) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 12 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV13 := hr.V_zero 13 (by norm_num)
  have t0 := hr.Lmon 13
  have t1 := hr.boxL 0
  have t2 := hr.contain 3
  have t3 := hr.safeBM 0 10
  have t4 := hr.safeBM 0 13
  have t5 := hr.safeBM 1 12
  have t6 := hr.safeBM 2 11
  have t7 := hr.safeBM 3 10
  have t8 := hr.safeBM 4 9
  have t9 := hr.safeBM 5 8
  have t10 := hr.safeBM 6 7
  have t11 := hr.safeBM 7 6
  have t12 := hr.safeBM 8 5
  have t13 := hr.safeBM 9 4
  have t14 := hr.safeBM 10 3
  have t15 := hr.safeBM 11 2
  have t16 := hr.safeBM 12 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem coarseB30_18_14_13 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 14 13) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 13 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV14 := hr.V_zero 14 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.boxV 0
  have t2 := hr.safeBM 0 14
  have t3 := hr.safeBM 1 13
  have t4 := hr.safeBM 2 12
  have t5 := hr.safeBM 3 11
  have t6 := hr.safeBM 4 10
  have t7 := hr.safeBM 5 9
  have t8 := hr.safeBM 6 8
  have t9 := hr.safeBM 7 7
  have t10 := hr.safeBM 8 6
  have t11 := hr.safeBM 9 5
  have t12 := hr.safeBM 10 4
  have t13 := hr.safeBM 11 3
  have t14 := hr.safeBM 12 2
  have t15 := hr.safeBM 13 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem coarseB30_18_14_14 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 14 14) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 14 < 30 by norm_num), sum_support hr.V_zero (show 14 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.contain 0
  have t2 := hr.contain 1
  have t3 := hr.contain 3
  have t4 := hr.contain 4
  have t5 := hr.contain 7
  have t6 := hr.contain 9
  have t7 := hr.contain 11
  have t8 := hr.contain 12
  have t9 := hr.bm 1 3
  have t10 := hr.bm 3 5
  have t11 := hr.bm 6 8
  have t12 := hr.safeBM 2 2
  have t13 := hr.safeBM 5 6
  have t14 := hr.safeBM 5 7
  have t15 := hr.safeBM 5 8
  have t16 := hr.safeBM 6 6
  have t17 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.wordk 6 3 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.word2 8 11 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t20 := hr.word2 9 9 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t21 := hr.word2 10 7 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t22 := hr.word2 10 10 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t23 := hr.word2 11 5 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t24 := hr.word2 12 5 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t25 := hr.word2 13 3 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t26 := hr.word2 14 7 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t27 := hr.cut 14 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27
  linarith

theorem coarseB30_18_I14 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 31 d L V 14 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 14 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseB30_18_14_0 hr, coarseB30_18_14_1 hr, coarseB30_18_14_2 hr, coarseB30_18_14_3 hr, coarseB30_18_14_4 hr, coarseB30_18_14_5 hr, coarseB30_18_14_6 hr, coarseB30_18_14_7 hr, coarseB30_18_14_8 hr, coarseB30_18_14_9 hr, coarseB30_18_14_10 hr, coarseB30_18_14_11 hr, coarseB30_18_14_12 hr, coarseB30_18_14_13 hr, coarseB30_18_14_14 hr]

theorem coarseB30_18_15_0 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 15 0) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 0 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL16 := hr.L_zero 16 (by norm_num)
  have zL19 := hr.L_zero 19 (by norm_num)
  have zV1 := hr.V_zero 1 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.boxL 0
  have t2 := hr.bm 2 14
  have t3 := hr.bm 3 13
  have t4 := hr.bm 4 12
  have t5 := hr.bm 5 11
  have t6 := hr.bm 5 14
  have t7 := hr.bm 6 10
  have t8 := hr.bm 7 9
  have t9 := hr.bm 8 8
  have t10 := hr.safeBM 0 1
  have t11 := hr.safeBM 0 2
  have t12 := hr.word2 0 15 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
  linarith

theorem coarseB30_18_15_1 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 15 1) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 1 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL16 := hr.L_zero 16 (by norm_num)
  have zL17 := hr.L_zero 17 (by norm_num)
  have zV2 := hr.V_zero 2 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 1
  have t2 := hr.bm 3 13
  have t3 := hr.bm 4 12
  have t4 := hr.bm 5 11
  have t5 := hr.bm 6 10
  have t6 := hr.bm 6 11
  have t7 := hr.bm 7 9
  have t8 := hr.bm 8 8
  have t9 := hr.safeBM 0 2
  have t10 := hr.safeBM 0 5
  have t11 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.word2 1 14 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12
  linarith

theorem coarseB30_18_15_2 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 15 2) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 2 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL16 := hr.L_zero 16 (by norm_num)
  have zL17 := hr.L_zero 17 (by norm_num)
  have zL19 := hr.L_zero 19 (by norm_num)
  have zV3 := hr.V_zero 3 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.boxL 0
  have t2 := hr.bm 1 15
  have t3 := hr.bm 5 12
  have t4 := hr.bm 6 10
  have t5 := hr.bm 6 13
  have t6 := hr.bm 7 9
  have t7 := hr.bm 8 8
  have t8 := hr.safeBM 0 3
  have t9 := hr.safeBM 0 4
  have t10 := hr.safeBM 0 6
  have t11 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 1 2
  have t13 := hr.safeBM 2 1
  have t14 := hr.word2 2 13 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15
  linarith

theorem coarseB30_18_15_3 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 15 3) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 3 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL16 := hr.L_zero 16 (by norm_num)
  have zL17 := hr.L_zero 17 (by norm_num)
  have zV4 := hr.V_zero 4 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.boxL 0
  have t2 := hr.bm 1 15
  have t3 := hr.bm 5 12
  have t4 := hr.bm 7 9
  have t5 := hr.bm 8 8
  have t6 := hr.safeBM 0 4
  have t7 := hr.safeBM 0 6
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 1 3
  have t10 := hr.safeBM 2 2
  have t11 := hr.word2 3 13 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
  linarith

theorem coarseB30_18_15_4 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 15 4) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 4 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL16 := hr.L_zero 16 (by norm_num)
  have zL17 := hr.L_zero 17 (by norm_num)
  have zV5 := hr.V_zero 5 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.Lmon 11
  have t2 := hr.boxL 0
  have t3 := hr.bm 1 15
  have t4 := hr.bm 3 13
  have t5 := hr.bm 5 12
  have t6 := hr.bm 7 9
  have t7 := hr.bm 8 8
  have t8 := hr.safeBM 0 5
  have t9 := hr.safeBM 0 6
  have t10 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 1 4
  have t12 := hr.safeBM 2 3
  have t13 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.safeBM 3 2
  have t15 := hr.word2 4 12 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.word2 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16
  linarith

theorem coarseB30_18_15_5 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 15 5) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 5 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL16 := hr.L_zero 16 (by norm_num)
  have zL18 := hr.L_zero 18 (by norm_num)
  have zV6 := hr.V_zero 6 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have zV9 := hr.V_zero 9 (by norm_num)
  have t0 := hr.Lmon 10
  have t1 := hr.boxL 0
  have t2 := hr.bm 1 15
  have t3 := hr.bm 2 14
  have t4 := hr.bm 3 13
  have t5 := hr.bm 8 8
  have t6 := hr.bm 9 9
  have t7 := hr.safeBM 0 6
  have t8 := hr.safeBM 0 7
  have t9 := hr.safeBM 0 9
  have t10 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 1 5
  have t12 := hr.safeBM 2 4
  have t13 := hr.safeBM 3 3
  have t14 := hr.word2 3 13 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.safeBM 4 2
  have t16 := hr.word2 4 11 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.word2 4 12 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.safeBM 5 1
  have t19 := hr.word2 5 12 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19
  linarith

theorem coarseB30_18_15_6 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 15 6) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 6 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL16 := hr.L_zero 16 (by norm_num)
  have zV7 := hr.V_zero 7 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have zV9 := hr.V_zero 9 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 14
  have t2 := hr.bm 3 13
  have t3 := hr.bm 4 12
  have t4 := hr.bm 8 8
  have t5 := hr.safeBM 0 7
  have t6 := hr.safeBM 0 8
  have t7 := hr.safeBM 0 9
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 1 6
  have t10 := hr.safeBM 2 5
  have t11 := hr.safeBM 3 4
  have t12 := hr.word2 3 12 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 4 3
  have t14 := hr.word2 4 11 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.safeBM 5 2
  have t16 := hr.word2 5 11 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.word2 5 12 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.safeBM 6 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18
  linarith

theorem coarseB30_18_15_7 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 15 7) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 7 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL16 := hr.L_zero 16 (by norm_num)
  have zV8 := hr.V_zero 8 (by norm_num)
  have zV9 := hr.V_zero 9 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 1 15
  have t2 := hr.bm 2 14
  have t3 := hr.bm 3 13
  have t4 := hr.bm 6 10
  have t5 := hr.safeBM 0 8
  have t6 := hr.safeBM 0 9
  have t7 := hr.word2 0 15 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.wordk 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 1 7
  have t10 := hr.safeBM 2 6
  have t11 := hr.word2 2 13 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 3 5
  have t13 := hr.safeBM 4 4
  have t14 := hr.safeBM 5 3
  have t15 := hr.word2 5 12 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.word2 6 11 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.safeBM 7 1
  have t19 := hr.word2 7 11 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19
  linarith

theorem coarseB30_18_15_8 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 15 8) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 8 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL16 := hr.L_zero 16 (by norm_num)
  have zV9 := hr.V_zero 9 (by norm_num)
  have zV10 := hr.V_zero 10 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 14
  have t2 := hr.bm 3 13
  have t3 := hr.safeBM 0 3
  have t4 := hr.safeBM 0 9
  have t5 := hr.safeBM 0 10
  have t6 := hr.word2 0 15 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 1 8
  have t8 := hr.safeBM 2 7
  have t9 := hr.safeBM 3 6
  have t10 := hr.word2 3 13 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 4 5
  have t12 := hr.safeBM 5 4
  have t13 := hr.safeBM 6 3
  have t14 := hr.word2 6 10 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.word2 6 11 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.safeBM 7 2
  have t18 := hr.word2 7 11 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.safeBM 8 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19
  linarith

theorem coarseB30_18_15_9 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 15 9) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 9 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zL16 := hr.L_zero 16 (by norm_num)
  have zV10 := hr.V_zero 10 (by norm_num)
  have zV11 := hr.V_zero 11 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.bm 2 14
  have t2 := hr.bm 4 12
  have t3 := hr.bm 5 5
  have t4 := hr.safeBM 0 10
  have t5 := hr.safeBM 0 11
  have t6 := hr.word2 0 15 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t7 := hr.safeBM 1 9
  have t8 := hr.safeBM 2 8
  have t9 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 3 7
  have t11 := hr.safeBM 4 6
  have t12 := hr.safeBM 5 5
  have t13 := hr.word2 5 12 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.safeBM 6 4
  have t15 := hr.word2 6 11 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.safeBM 7 3
  have t17 := hr.safeBM 8 2
  have t18 := hr.word2 8 8 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.safeBM 9 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19
  linarith

theorem coarseB30_18_15_10 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 15 10) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 10 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV11 := hr.V_zero 11 (by norm_num)
  have zV12 := hr.V_zero 12 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.safeBM 0 4
  have t2 := hr.safeBM 0 5
  have t3 := hr.safeBM 0 11
  have t4 := hr.safeBM 0 12
  have t5 := hr.word2 0 15 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t6 := hr.safeBM 1 10
  have t7 := hr.safeBM 2 9
  have t8 := hr.word2 2 13 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t10 := hr.safeBM 3 8
  have t11 := hr.safeBM 4 7
  have t12 := hr.word2 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.safeBM 5 6
  have t14 := hr.word2 5 12 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.safeBM 6 5
  have t16 := hr.word2 6 12 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.safeBM 7 4
  have t18 := hr.word2 7 9 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.safeBM 8 3
  have t20 := hr.safeBM 9 2
  have t21 := hr.safeBM 10 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21
  linarith

theorem coarseB30_18_15_11 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 15 11) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 11 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV12 := hr.V_zero 12 (by norm_num)
  have t0 := hr.Lmon 12
  have t1 := hr.boxL 0
  have t2 := hr.safeBM 0 2
  have t3 := hr.safeBM 0 12
  have t4 := hr.word2 0 15 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 11
  have t6 := hr.safeBM 2 10
  have t7 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 3 9
  have t9 := hr.safeBM 4 8
  have t10 := hr.safeBM 5 7
  have t11 := hr.safeBM 6 6
  have t12 := hr.safeBM 7 5
  have t13 := hr.safeBM 8 4
  have t14 := hr.safeBM 9 3
  have t15 := hr.safeBM 10 2
  have t16 := hr.word2 10 10 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.safeBM 11 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17
  linarith

theorem coarseB30_18_15_12 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 15 12) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 12 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV13 := hr.V_zero 13 (by norm_num)
  have t0 := hr.boxL 0
  have t1 := hr.L_nonneg 15
  have t2 := hr.safeBM 0 2
  have t3 := hr.safeBM 0 13
  have t4 := hr.word2 0 15 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 1 12
  have t6 := hr.safeBM 2 11
  have t7 := hr.word2 2 14 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t8 := hr.safeBM 3 10
  have t9 := hr.safeBM 4 9
  have t10 := hr.safeBM 5 8
  have t11 := hr.word2 5 11 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t12 := hr.safeBM 6 7
  have t13 := hr.safeBM 7 6
  have t14 := hr.safeBM 8 5
  have t15 := hr.word2 8 8 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.safeBM 9 4
  have t17 := hr.safeBM 10 3
  have t18 := hr.safeBM 11 2
  have t19 := hr.word2 11 5 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t20 := hr.safeBM 12 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20
  linarith

theorem coarseB30_18_15_13 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 15 13) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 13 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have zV14 := hr.V_zero 14 (by norm_num)
  have t0 := hr.L_nonneg 15
  have t1 := hr.safeBM 0 14
  have t2 := hr.word2 0 15 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := hr.safeBM 1 13
  have t4 := hr.word2 1 14 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t5 := hr.safeBM 2 12
  have t6 := hr.safeBM 3 11
  have t7 := hr.safeBM 4 10
  have t8 := hr.word2 4 13 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t9 := hr.safeBM 5 9
  have t10 := hr.word2 5 10 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t11 := hr.safeBM 6 8
  have t12 := hr.safeBM 7 2
  have t13 := hr.safeBM 7 7
  have t14 := hr.word2 7 9 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.safeBM 8 6
  have t16 := hr.word2 8 7 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.safeBM 9 5
  have t18 := hr.word2 9 6 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.safeBM 10 4
  have t20 := hr.safeBM 11 3
  have t21 := hr.safeBM 12 2
  have t22 := hr.wordk 12 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t23 := hr.safeBM 13 1
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23
  linarith

theorem coarseB30_18_15_14 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 15 14) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 14 < 30 by norm_num)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have w1 := hr.w1
  have w2 := hr.w2
  have t0 := hr.Lmon 0
  have t1 := hr.Vmon 0
  have t2 := hr.contain 0
  have t3 := hr.contain 4
  have t4 := hr.contain 5
  have t5 := hr.contain 6
  have t6 := hr.contain 8
  have t7 := hr.contain 13
  have t8 := hr.contain 14
  have t9 := hr.L_nonneg 15
  have t10 := hr.bm 3 5
  have t11 := hr.safeBM 2 2
  have t12 := hr.word2 3 13 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t13 := hr.word2 5 10 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 6 9 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.word2 6 10 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.word2 7 9 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.word2 7 10 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.word2 7 11 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.word2 9 6 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t20 := hr.word2 10 5 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t21 := hr.word2 11 5 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t22 := hr.word2 11 7 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t23 := hr.word2 11 9 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t24 := hr.word2 12 3 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t25 := hr.word2 12 7 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t26 := hr.word2 13 5 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t27 := hr.word2 13 6 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t28 := hr.half 14 8 (by norm_num) (by norm_num)
  have t29 := hr.cut 14 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29
  linarith

theorem coarseB30_18_15_15 {d : ℝ} {L V : ℕ → ℝ} (hr : RowsB 31 d L V 15 15) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  rw [Finset.sum_add_distrib, sum_support hr.L_zero (show 15 < 30 by norm_num), sum_support hr.V_zero (show 15 < 30 by norm_num)]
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
  have t7 := hr.contain 6
  have t8 := hr.contain 8
  have t9 := hr.contain 9
  have t10 := hr.contain 10
  have t11 := hr.L_nonneg 15
  have t12 := hr.bm 2 3
  have t13 := hr.word2 4 11 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t14 := hr.word2 4 12 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t15 := hr.word2 6 10 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t16 := hr.word2 7 10 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t17 := hr.word2 8 8 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t18 := hr.word2 10 10 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t19 := hr.word2 11 4 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t20 := hr.word2 11 8 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t21 := hr.word2 12 4 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t22 := hr.word2 12 6 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t23 := hr.word2 13 8 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t24 := hr.word2 14 6 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t25 := hr.word2 14 7 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t26 := hr.cut 14 4 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t27 := hr.word2 15 6 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t28 := hr.word2 15 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t29 := hr.cut 15 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25 t26 t27 t28 t29
  linarith

theorem coarseB30_18_I15 {d : ℝ} {L V : ℕ → ℝ} {R : ℕ} (hr : RowsB 31 d L V 15 R) :
    ∑ a ∈ Finset.range 30, (L a + V a) + (30 / (18 : ℝ)) * (L 0 + V 0 - (2 * d - 2 / 3)) ≤ 30 * (2 * d - 2 / 3) := by
  have hRI : R ≤ 15 := hr.hRI
  have hRm : R < 30 := hr.hRm
  interval_cases R
  exacts [coarseB30_18_15_0 hr, coarseB30_18_15_1 hr, coarseB30_18_15_2 hr, coarseB30_18_15_3 hr, coarseB30_18_15_4 hr, coarseB30_18_15_5 hr, coarseB30_18_15_6 hr, coarseB30_18_15_7 hr, coarseB30_18_15_8 hr, coarseB30_18_15_9 hr, coarseB30_18_15_10 hr, coarseB30_18_15_11 hr, coarseB30_18_15_12 hr, coarseB30_18_15_13 hr, coarseB30_18_15_14 hr, coarseB30_18_15_15 hr]

end Leanify.Extension
end

section
-- from `Leanify.Extension.Data.CB`
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false

namespace Leanify.Extension

theorem coarseB_30_18 : CoarseB 30 18 := by
  intro d L V I R hr
  have hI : I ≤ 30 := by have := hr.hI; omega
  interval_cases I
  exacts [coarseB30_18_I0 hr, coarseB30_18_I1 hr, coarseB30_18_I2 hr, coarseB30_18_I3 hr, coarseB30_18_I4 hr, coarseB30_18_I5 hr, coarseB30_18_I6 hr, coarseB30_18_I7 hr, coarseB30_18_I8 hr, coarseB30_18_I9 hr, coarseB30_18_I10 hr, coarseB30_18_I11 hr, coarseB30_18_I12 hr, coarseB30_18_I13 hr, coarseB30_18_I14 hr, coarseB30_18_I15 hr, coarseB30_18_I16 hr, coarseB30_18_I17 hr, coarseB30_18_I18 hr, coarseB30_18_I19 hr, coarseB30_18_I20 hr, coarseB30_18_I21 hr, coarseB30_18_I22 hr, coarseB30_18_I23 hr, coarseB30_18_I24 hr, coarseB30_18_I25 hr, coarseB30_18_I26 hr, coarseB30_18_I27 hr, coarseB30_18_I28 hr, coarseB30_18_I29 hr, coarseB30_18_I30 hr]

end Leanify.Extension
end
