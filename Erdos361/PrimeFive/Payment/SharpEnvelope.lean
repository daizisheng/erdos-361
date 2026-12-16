import Erdos361.PrimeFive.Payment.ScalarThird
import Erdos361.W0.Corners
set_option autoImplicit false
noncomputable section
namespace Erdos361.A5Payment
open Erdos361.W0Contract Erdos361.W0Foundations
theorem gamma_sharp_quarter_0 {d : ℝ} (hd : (0/1:ℝ)≤d) (hdmax : d≤(4/9:ℝ)) :
    intervalMass (gamma 0) d≤d/4 := by
  by_cases hb : d≤(0/1:ℝ)
  · have hm := intervalMass_gamma_le_sum 0 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum 0 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_quarter_1 {d : ℝ} (hd : (0/1:ℝ)≤d) (hdmax : d≤(4/9:ℝ)) :
    intervalMass (gamma 1) d≤d/4 := by
  by_cases hb : d≤(0/1:ℝ)
  · have hm := intervalMass_gamma_le_sum 1 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(1/3:ℝ)
  · have hm := intervalMass_gamma_le_sum 1 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum_trunc 1 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_quarter_2 {d : ℝ} (hd : (0/1:ℝ)≤d) (hdmax : d≤(4/9:ℝ)) :
    intervalMass (gamma 2) d≤d/4 := by
  by_cases hb : d≤(0/1:ℝ)
  · have hm := intervalMass_gamma_le_sum 2 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(1/4:ℝ)
  · have hm := intervalMass_gamma_le_sum 2 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(1/3:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 2 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum 2 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_quarter_3 {d : ℝ} (hd : (0/1:ℝ)≤d) (hdmax : d≤(4/9:ℝ)) :
    intervalMass (gamma 3) d≤d/4 := by
  by_cases hb : d≤(0/1:ℝ)
  · have hm := intervalMass_gamma_le_sum 3 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(1/5:ℝ)
  · have hm := intervalMass_gamma_le_sum 3 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(1/4:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 3 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h2 : d≤(2/5:ℝ)
  · have hm := intervalMass_gamma_le_sum 3 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum_trunc 3 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_quarter_4 {d : ℝ} (hd : (0/1:ℝ)≤d) (hdmax : d≤(4/9:ℝ)) :
    intervalMass (gamma 4) d≤d/4 := by
  by_cases hb : d≤(0/1:ℝ)
  · have hm := intervalMass_gamma_le_sum 4 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(1/6:ℝ)
  · have hm := intervalMass_gamma_le_sum 4 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(1/5:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 4 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h2 : d≤(1/3:ℝ)
  · have hm := intervalMass_gamma_le_sum 4 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h3 : d≤(2/5:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 4 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum 4 2 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_quarter_5 {d : ℝ} (hd : (0/1:ℝ)≤d) (hdmax : d≤(4/9:ℝ)) :
    intervalMass (gamma 5) d≤d/4 := by
  by_cases hb : d≤(0/1:ℝ)
  · have hm := intervalMass_gamma_le_sum 5 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(1/7:ℝ)
  · have hm := intervalMass_gamma_le_sum 5 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(1/6:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 5 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h2 : d≤(2/7:ℝ)
  · have hm := intervalMass_gamma_le_sum 5 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h3 : d≤(1/3:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 5 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h4 : d≤(3/7:ℝ)
  · have hm := intervalMass_gamma_le_sum 5 2 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum_trunc 5 (j0 := 3) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_quarter_6 {d : ℝ} (hd : (0/1:ℝ)≤d) (hdmax : d≤(4/9:ℝ)) :
    intervalMass (gamma 6) d≤d/4 := by
  by_cases hb : d≤(0/1:ℝ)
  · have hm := intervalMass_gamma_le_sum 6 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(1/8:ℝ)
  · have hm := intervalMass_gamma_le_sum 6 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(1/7:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 6 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h2 : d≤(1/4:ℝ)
  · have hm := intervalMass_gamma_le_sum 6 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h3 : d≤(2/7:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 6 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h4 : d≤(3/8:ℝ)
  · have hm := intervalMass_gamma_le_sum 6 2 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h5 : d≤(3/7:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 6 (j0 := 3) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum 6 3 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_quarter_7 {d : ℝ} (hd : (0/1:ℝ)≤d) (hdmax : d≤(4/9:ℝ)) :
    intervalMass (gamma 7) d≤d/4 := by
  by_cases hb : d≤(0/1:ℝ)
  · have hm := intervalMass_gamma_le_sum 7 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(1/9:ℝ)
  · have hm := intervalMass_gamma_le_sum 7 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(1/8:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 7 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h2 : d≤(2/9:ℝ)
  · have hm := intervalMass_gamma_le_sum 7 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h3 : d≤(1/4:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 7 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h4 : d≤(1/3:ℝ)
  · have hm := intervalMass_gamma_le_sum 7 2 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h5 : d≤(3/8:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 7 (j0 := 3) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum 7 3 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_quarter_8 {d : ℝ} (hd : (0/1:ℝ)≤d) (hdmax : d≤(4/9:ℝ)) :
    intervalMass (gamma 8) d≤d/4 := by
  by_cases hb : d≤(0/1:ℝ)
  · have hm := intervalMass_gamma_le_sum 8 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(1/10:ℝ)
  · have hm := intervalMass_gamma_le_sum 8 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(1/9:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 8 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h2 : d≤(1/5:ℝ)
  · have hm := intervalMass_gamma_le_sum 8 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h3 : d≤(2/9:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 8 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h4 : d≤(3/10:ℝ)
  · have hm := intervalMass_gamma_le_sum 8 2 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h5 : d≤(1/3:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 8 (j0 := 3) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h6 : d≤(2/5:ℝ)
  · have hm := intervalMass_gamma_le_sum 8 3 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum_trunc 8 (j0 := 4) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_quarter_9 {d : ℝ} (hd : (0/1:ℝ)≤d) (hdmax : d≤(4/9:ℝ)) :
    intervalMass (gamma 9) d≤d/4 := by
  by_cases hb : d≤(0/1:ℝ)
  · have hm := intervalMass_gamma_le_sum 9 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(1/11:ℝ)
  · have hm := intervalMass_gamma_le_sum 9 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(1/10:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 9 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h2 : d≤(2/11:ℝ)
  · have hm := intervalMass_gamma_le_sum 9 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h3 : d≤(1/5:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 9 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h4 : d≤(3/11:ℝ)
  · have hm := intervalMass_gamma_le_sum 9 2 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h5 : d≤(3/10:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 9 (j0 := 3) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h6 : d≤(4/11:ℝ)
  · have hm := intervalMass_gamma_le_sum 9 3 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h7 : d≤(2/5:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 9 (j0 := 4) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum 9 4 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_quarter_10 {d : ℝ} (hd : (0/1:ℝ)≤d) (hdmax : d≤(4/9:ℝ)) :
    intervalMass (gamma 10) d≤d/4 := by
  by_cases hb : d≤(0/1:ℝ)
  · have hm := intervalMass_gamma_le_sum 10 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(1/12:ℝ)
  · have hm := intervalMass_gamma_le_sum 10 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(1/11:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 10 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h2 : d≤(1/6:ℝ)
  · have hm := intervalMass_gamma_le_sum 10 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h3 : d≤(2/11:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 10 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h4 : d≤(1/4:ℝ)
  · have hm := intervalMass_gamma_le_sum 10 2 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h5 : d≤(3/11:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 10 (j0 := 3) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h6 : d≤(1/3:ℝ)
  · have hm := intervalMass_gamma_le_sum 10 3 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h7 : d≤(4/11:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 10 (j0 := 4) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h8 : d≤(5/12:ℝ)
  · have hm := intervalMass_gamma_le_sum 10 4 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum_trunc 10 (j0 := 5) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_quarter_11 {d : ℝ} (hd : (0/1:ℝ)≤d) (hdmax : d≤(4/9:ℝ)) :
    intervalMass (gamma 11) d≤d/4 := by
  by_cases hb : d≤(0/1:ℝ)
  · have hm := intervalMass_gamma_le_sum 11 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(1/13:ℝ)
  · have hm := intervalMass_gamma_le_sum 11 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(1/12:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 11 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h2 : d≤(2/13:ℝ)
  · have hm := intervalMass_gamma_le_sum 11 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h3 : d≤(1/6:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 11 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h4 : d≤(3/13:ℝ)
  · have hm := intervalMass_gamma_le_sum 11 2 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h5 : d≤(1/4:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 11 (j0 := 3) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h6 : d≤(4/13:ℝ)
  · have hm := intervalMass_gamma_le_sum 11 3 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h7 : d≤(1/3:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 11 (j0 := 4) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h8 : d≤(5/13:ℝ)
  · have hm := intervalMass_gamma_le_sum 11 4 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h9 : d≤(5/12:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 11 (j0 := 5) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum 11 5 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_quarter_12 {d : ℝ} (hd : (0/1:ℝ)≤d) (hdmax : d≤(4/9:ℝ)) :
    intervalMass (gamma 12) d≤d/4 := by
  by_cases hb : d≤(0/1:ℝ)
  · have hm := intervalMass_gamma_le_sum 12 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(1/14:ℝ)
  · have hm := intervalMass_gamma_le_sum 12 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(1/13:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 12 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h2 : d≤(1/7:ℝ)
  · have hm := intervalMass_gamma_le_sum 12 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h3 : d≤(2/13:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 12 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h4 : d≤(3/14:ℝ)
  · have hm := intervalMass_gamma_le_sum 12 2 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h5 : d≤(3/13:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 12 (j0 := 3) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h6 : d≤(2/7:ℝ)
  · have hm := intervalMass_gamma_le_sum 12 3 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h7 : d≤(4/13:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 12 (j0 := 4) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h8 : d≤(5/14:ℝ)
  · have hm := intervalMass_gamma_le_sum 12 4 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h9 : d≤(5/13:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 12 (j0 := 5) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h10 : d≤(3/7:ℝ)
  · have hm := intervalMass_gamma_le_sum 12 5 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum_trunc 12 (j0 := 6) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_quarter_13 {d : ℝ} (hd : (0/1:ℝ)≤d) (hdmax : d≤(4/9:ℝ)) :
    intervalMass (gamma 13) d≤d/4 := by
  by_cases hb : d≤(0/1:ℝ)
  · have hm := intervalMass_gamma_le_sum 13 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(1/15:ℝ)
  · have hm := intervalMass_gamma_le_sum 13 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(1/14:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 13 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h2 : d≤(2/15:ℝ)
  · have hm := intervalMass_gamma_le_sum 13 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h3 : d≤(1/7:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 13 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h4 : d≤(1/5:ℝ)
  · have hm := intervalMass_gamma_le_sum 13 2 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h5 : d≤(3/14:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 13 (j0 := 3) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h6 : d≤(4/15:ℝ)
  · have hm := intervalMass_gamma_le_sum 13 3 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h7 : d≤(2/7:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 13 (j0 := 4) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h8 : d≤(1/3:ℝ)
  · have hm := intervalMass_gamma_le_sum 13 4 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h9 : d≤(5/14:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 13 (j0 := 5) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h10 : d≤(2/5:ℝ)
  · have hm := intervalMass_gamma_le_sum 13 5 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h11 : d≤(3/7:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 13 (j0 := 6) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum 13 6 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_quarter_14 {d : ℝ} (hd : (0/1:ℝ)≤d) (hdmax : d≤(4/9:ℝ)) :
    intervalMass (gamma 14) d≤d/4 := by
  by_cases hb : d≤(0/1:ℝ)
  · have hm := intervalMass_gamma_le_sum 14 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(1/16:ℝ)
  · have hm := intervalMass_gamma_le_sum 14 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(1/15:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 14 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h2 : d≤(1/8:ℝ)
  · have hm := intervalMass_gamma_le_sum 14 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h3 : d≤(2/15:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 14 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h4 : d≤(3/16:ℝ)
  · have hm := intervalMass_gamma_le_sum 14 2 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h5 : d≤(1/5:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 14 (j0 := 3) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h6 : d≤(1/4:ℝ)
  · have hm := intervalMass_gamma_le_sum 14 3 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h7 : d≤(4/15:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 14 (j0 := 4) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h8 : d≤(5/16:ℝ)
  · have hm := intervalMass_gamma_le_sum 14 4 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h9 : d≤(1/3:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 14 (j0 := 5) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h10 : d≤(3/8:ℝ)
  · have hm := intervalMass_gamma_le_sum 14 5 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h11 : d≤(2/5:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 14 (j0 := 6) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h12 : d≤(7/16:ℝ)
  · have hm := intervalMass_gamma_le_sum 14 6 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum_trunc 14 (j0 := 7) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_quarter_15 {d : ℝ} (hd : (0/1:ℝ)≤d) (hdmax : d≤(4/9:ℝ)) :
    intervalMass (gamma 15) d≤d/4 := by
  by_cases hb : d≤(0/1:ℝ)
  · have hm := intervalMass_gamma_le_sum 15 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(1/17:ℝ)
  · have hm := intervalMass_gamma_le_sum 15 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(1/16:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 15 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h2 : d≤(2/17:ℝ)
  · have hm := intervalMass_gamma_le_sum 15 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h3 : d≤(1/8:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 15 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h4 : d≤(3/17:ℝ)
  · have hm := intervalMass_gamma_le_sum 15 2 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h5 : d≤(3/16:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 15 (j0 := 3) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h6 : d≤(4/17:ℝ)
  · have hm := intervalMass_gamma_le_sum 15 3 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h7 : d≤(1/4:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 15 (j0 := 4) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h8 : d≤(5/17:ℝ)
  · have hm := intervalMass_gamma_le_sum 15 4 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h9 : d≤(5/16:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 15 (j0 := 5) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h10 : d≤(6/17:ℝ)
  · have hm := intervalMass_gamma_le_sum 15 5 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h11 : d≤(3/8:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 15 (j0 := 6) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h12 : d≤(7/17:ℝ)
  · have hm := intervalMass_gamma_le_sum 15 6 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h13 : d≤(7/16:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 15 (j0 := 7) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum 15 7 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_quarter_16 {d : ℝ} (hd : (0/1:ℝ)≤d) (hdmax : d≤(4/9:ℝ)) :
    intervalMass (gamma 16) d≤d/4 := by
  by_cases hb : d≤(0/1:ℝ)
  · have hm := intervalMass_gamma_le_sum 16 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(1/18:ℝ)
  · have hm := intervalMass_gamma_le_sum 16 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(1/17:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 16 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h2 : d≤(1/9:ℝ)
  · have hm := intervalMass_gamma_le_sum 16 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h3 : d≤(2/17:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 16 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h4 : d≤(1/6:ℝ)
  · have hm := intervalMass_gamma_le_sum 16 2 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h5 : d≤(3/17:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 16 (j0 := 3) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h6 : d≤(2/9:ℝ)
  · have hm := intervalMass_gamma_le_sum 16 3 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h7 : d≤(4/17:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 16 (j0 := 4) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h8 : d≤(5/18:ℝ)
  · have hm := intervalMass_gamma_le_sum 16 4 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h9 : d≤(5/17:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 16 (j0 := 5) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h10 : d≤(1/3:ℝ)
  · have hm := intervalMass_gamma_le_sum 16 5 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h11 : d≤(6/17:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 16 (j0 := 6) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h12 : d≤(7/18:ℝ)
  · have hm := intervalMass_gamma_le_sum 16 6 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h13 : d≤(7/17:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 16 (j0 := 7) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum 16 7 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_quarter_17 {d : ℝ} (hd : (0/1:ℝ)≤d) (hdmax : d≤(4/9:ℝ)) :
    intervalMass (gamma 17) d≤d/4 := by
  by_cases hb : d≤(0/1:ℝ)
  · have hm := intervalMass_gamma_le_sum 17 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(1/19:ℝ)
  · have hm := intervalMass_gamma_le_sum 17 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(1/18:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 17 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h2 : d≤(2/19:ℝ)
  · have hm := intervalMass_gamma_le_sum 17 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h3 : d≤(1/9:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 17 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h4 : d≤(3/19:ℝ)
  · have hm := intervalMass_gamma_le_sum 17 2 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h5 : d≤(1/6:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 17 (j0 := 3) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h6 : d≤(4/19:ℝ)
  · have hm := intervalMass_gamma_le_sum 17 3 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h7 : d≤(2/9:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 17 (j0 := 4) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h8 : d≤(5/19:ℝ)
  · have hm := intervalMass_gamma_le_sum 17 4 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h9 : d≤(5/18:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 17 (j0 := 5) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h10 : d≤(6/19:ℝ)
  · have hm := intervalMass_gamma_le_sum 17 5 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h11 : d≤(1/3:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 17 (j0 := 6) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h12 : d≤(7/19:ℝ)
  · have hm := intervalMass_gamma_le_sum 17 6 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h13 : d≤(7/18:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 17 (j0 := 7) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h14 : d≤(8/19:ℝ)
  · have hm := intervalMass_gamma_le_sum 17 7 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum_trunc 17 (j0 := 8) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_quarter_18 {d : ℝ} (hd : (0/1:ℝ)≤d) (hdmax : d≤(4/9:ℝ)) :
    intervalMass (gamma 18) d≤d/4 := by
  by_cases hb : d≤(0/1:ℝ)
  · have hm := intervalMass_gamma_le_sum 18 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(1/20:ℝ)
  · have hm := intervalMass_gamma_le_sum 18 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(1/19:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 18 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h2 : d≤(1/10:ℝ)
  · have hm := intervalMass_gamma_le_sum 18 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h3 : d≤(2/19:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 18 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h4 : d≤(3/20:ℝ)
  · have hm := intervalMass_gamma_le_sum 18 2 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h5 : d≤(3/19:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 18 (j0 := 3) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h6 : d≤(1/5:ℝ)
  · have hm := intervalMass_gamma_le_sum 18 3 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h7 : d≤(4/19:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 18 (j0 := 4) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h8 : d≤(1/4:ℝ)
  · have hm := intervalMass_gamma_le_sum 18 4 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h9 : d≤(5/19:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 18 (j0 := 5) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h10 : d≤(3/10:ℝ)
  · have hm := intervalMass_gamma_le_sum 18 5 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h11 : d≤(6/19:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 18 (j0 := 6) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h12 : d≤(7/20:ℝ)
  · have hm := intervalMass_gamma_le_sum 18 6 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h13 : d≤(7/19:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 18 (j0 := 7) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h14 : d≤(2/5:ℝ)
  · have hm := intervalMass_gamma_le_sum 18 7 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h15 : d≤(8/19:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 18 (j0 := 8) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum 18 8 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_quarter_19 {d : ℝ} (hd : (0/1:ℝ)≤d) (hdmax : d≤(4/9:ℝ)) :
    intervalMass (gamma 19) d≤d/4 := by
  by_cases hb : d≤(0/1:ℝ)
  · have hm := intervalMass_gamma_le_sum 19 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(1/21:ℝ)
  · have hm := intervalMass_gamma_le_sum 19 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(1/20:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 19 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h2 : d≤(2/21:ℝ)
  · have hm := intervalMass_gamma_le_sum 19 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h3 : d≤(1/10:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 19 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h4 : d≤(1/7:ℝ)
  · have hm := intervalMass_gamma_le_sum 19 2 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h5 : d≤(3/20:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 19 (j0 := 3) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h6 : d≤(4/21:ℝ)
  · have hm := intervalMass_gamma_le_sum 19 3 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h7 : d≤(1/5:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 19 (j0 := 4) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h8 : d≤(5/21:ℝ)
  · have hm := intervalMass_gamma_le_sum 19 4 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h9 : d≤(1/4:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 19 (j0 := 5) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h10 : d≤(2/7:ℝ)
  · have hm := intervalMass_gamma_le_sum 19 5 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h11 : d≤(3/10:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 19 (j0 := 6) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h12 : d≤(1/3:ℝ)
  · have hm := intervalMass_gamma_le_sum 19 6 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h13 : d≤(7/20:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 19 (j0 := 7) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h14 : d≤(8/21:ℝ)
  · have hm := intervalMass_gamma_le_sum 19 7 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h15 : d≤(2/5:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 19 (j0 := 8) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h16 : d≤(3/7:ℝ)
  · have hm := intervalMass_gamma_le_sum 19 8 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum_trunc 19 (j0 := 9) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_quarter_20 {d : ℝ} (hd : (0/1:ℝ)≤d) (hdmax : d≤(4/9:ℝ)) :
    intervalMass (gamma 20) d≤d/4 := by
  by_cases hb : d≤(0/1:ℝ)
  · have hm := intervalMass_gamma_le_sum 20 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(1/22:ℝ)
  · have hm := intervalMass_gamma_le_sum 20 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(1/21:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 20 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h2 : d≤(1/11:ℝ)
  · have hm := intervalMass_gamma_le_sum 20 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h3 : d≤(2/21:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 20 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h4 : d≤(3/22:ℝ)
  · have hm := intervalMass_gamma_le_sum 20 2 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h5 : d≤(1/7:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 20 (j0 := 3) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h6 : d≤(2/11:ℝ)
  · have hm := intervalMass_gamma_le_sum 20 3 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h7 : d≤(4/21:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 20 (j0 := 4) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h8 : d≤(5/22:ℝ)
  · have hm := intervalMass_gamma_le_sum 20 4 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h9 : d≤(5/21:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 20 (j0 := 5) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h10 : d≤(3/11:ℝ)
  · have hm := intervalMass_gamma_le_sum 20 5 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h11 : d≤(2/7:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 20 (j0 := 6) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h12 : d≤(7/22:ℝ)
  · have hm := intervalMass_gamma_le_sum 20 6 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h13 : d≤(1/3:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 20 (j0 := 7) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h14 : d≤(4/11:ℝ)
  · have hm := intervalMass_gamma_le_sum 20 7 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h15 : d≤(8/21:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 20 (j0 := 8) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h16 : d≤(9/22:ℝ)
  · have hm := intervalMass_gamma_le_sum 20 8 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h17 : d≤(3/7:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 20 (j0 := 9) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum 20 9 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_quarter_21 {d : ℝ} (hd : (0/1:ℝ)≤d) (hdmax : d≤(4/9:ℝ)) :
    intervalMass (gamma 21) d≤d/4 := by
  by_cases hb : d≤(0/1:ℝ)
  · have hm := intervalMass_gamma_le_sum 21 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(1/23:ℝ)
  · have hm := intervalMass_gamma_le_sum 21 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(1/22:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 21 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h2 : d≤(2/23:ℝ)
  · have hm := intervalMass_gamma_le_sum 21 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h3 : d≤(1/11:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 21 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h4 : d≤(3/23:ℝ)
  · have hm := intervalMass_gamma_le_sum 21 2 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h5 : d≤(3/22:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 21 (j0 := 3) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h6 : d≤(4/23:ℝ)
  · have hm := intervalMass_gamma_le_sum 21 3 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h7 : d≤(2/11:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 21 (j0 := 4) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h8 : d≤(5/23:ℝ)
  · have hm := intervalMass_gamma_le_sum 21 4 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h9 : d≤(5/22:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 21 (j0 := 5) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h10 : d≤(6/23:ℝ)
  · have hm := intervalMass_gamma_le_sum 21 5 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h11 : d≤(3/11:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 21 (j0 := 6) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h12 : d≤(7/23:ℝ)
  · have hm := intervalMass_gamma_le_sum 21 6 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h13 : d≤(7/22:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 21 (j0 := 7) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h14 : d≤(8/23:ℝ)
  · have hm := intervalMass_gamma_le_sum 21 7 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h15 : d≤(4/11:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 21 (j0 := 8) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h16 : d≤(9/23:ℝ)
  · have hm := intervalMass_gamma_le_sum 21 8 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h17 : d≤(9/22:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 21 (j0 := 9) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h18 : d≤(10/23:ℝ)
  · have hm := intervalMass_gamma_le_sum 21 9 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum_trunc 21 (j0 := 10) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_quarter_22 {d : ℝ} (hd : (0/1:ℝ)≤d) (hdmax : d≤(4/9:ℝ)) :
    intervalMass (gamma 22) d≤d/4 := by
  by_cases hb : d≤(0/1:ℝ)
  · have hm := intervalMass_gamma_le_sum 22 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(1/24:ℝ)
  · have hm := intervalMass_gamma_le_sum 22 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(1/23:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 22 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h2 : d≤(1/12:ℝ)
  · have hm := intervalMass_gamma_le_sum 22 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h3 : d≤(2/23:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 22 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h4 : d≤(1/8:ℝ)
  · have hm := intervalMass_gamma_le_sum 22 2 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h5 : d≤(3/23:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 22 (j0 := 3) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h6 : d≤(1/6:ℝ)
  · have hm := intervalMass_gamma_le_sum 22 3 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h7 : d≤(4/23:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 22 (j0 := 4) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h8 : d≤(5/24:ℝ)
  · have hm := intervalMass_gamma_le_sum 22 4 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h9 : d≤(5/23:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 22 (j0 := 5) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h10 : d≤(1/4:ℝ)
  · have hm := intervalMass_gamma_le_sum 22 5 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h11 : d≤(6/23:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 22 (j0 := 6) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h12 : d≤(7/24:ℝ)
  · have hm := intervalMass_gamma_le_sum 22 6 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h13 : d≤(7/23:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 22 (j0 := 7) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h14 : d≤(1/3:ℝ)
  · have hm := intervalMass_gamma_le_sum 22 7 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h15 : d≤(8/23:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 22 (j0 := 8) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h16 : d≤(3/8:ℝ)
  · have hm := intervalMass_gamma_le_sum 22 8 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h17 : d≤(9/23:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 22 (j0 := 9) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h18 : d≤(5/12:ℝ)
  · have hm := intervalMass_gamma_le_sum 22 9 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h19 : d≤(10/23:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 22 (j0 := 10) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum 22 10 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_quarter_23 {d : ℝ} (hd : (0/1:ℝ)≤d) (hdmax : d≤(4/9:ℝ)) :
    intervalMass (gamma 23) d≤d/4 := by
  by_cases hb : d≤(0/1:ℝ)
  · have hm := intervalMass_gamma_le_sum 23 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(1/25:ℝ)
  · have hm := intervalMass_gamma_le_sum 23 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(1/24:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 23 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h2 : d≤(2/25:ℝ)
  · have hm := intervalMass_gamma_le_sum 23 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h3 : d≤(1/12:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 23 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h4 : d≤(3/25:ℝ)
  · have hm := intervalMass_gamma_le_sum 23 2 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h5 : d≤(1/8:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 23 (j0 := 3) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h6 : d≤(4/25:ℝ)
  · have hm := intervalMass_gamma_le_sum 23 3 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h7 : d≤(1/6:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 23 (j0 := 4) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h8 : d≤(1/5:ℝ)
  · have hm := intervalMass_gamma_le_sum 23 4 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h9 : d≤(5/24:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 23 (j0 := 5) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h10 : d≤(6/25:ℝ)
  · have hm := intervalMass_gamma_le_sum 23 5 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h11 : d≤(1/4:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 23 (j0 := 6) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h12 : d≤(7/25:ℝ)
  · have hm := intervalMass_gamma_le_sum 23 6 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h13 : d≤(7/24:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 23 (j0 := 7) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h14 : d≤(8/25:ℝ)
  · have hm := intervalMass_gamma_le_sum 23 7 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h15 : d≤(1/3:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 23 (j0 := 8) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h16 : d≤(9/25:ℝ)
  · have hm := intervalMass_gamma_le_sum 23 8 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h17 : d≤(3/8:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 23 (j0 := 9) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h18 : d≤(2/5:ℝ)
  · have hm := intervalMass_gamma_le_sum 23 9 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h19 : d≤(5/12:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 23 (j0 := 10) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h20 : d≤(11/25:ℝ)
  · have hm := intervalMass_gamma_le_sum 23 10 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum_trunc 23 (j0 := 11) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_quarter_24 {d : ℝ} (hd : (0/1:ℝ)≤d) (hdmax : d≤(4/9:ℝ)) :
    intervalMass (gamma 24) d≤d/4 := by
  by_cases hb : d≤(0/1:ℝ)
  · have hm := intervalMass_gamma_le_sum 24 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(1/26:ℝ)
  · have hm := intervalMass_gamma_le_sum 24 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(1/25:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 24 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h2 : d≤(1/13:ℝ)
  · have hm := intervalMass_gamma_le_sum 24 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h3 : d≤(2/25:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 24 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h4 : d≤(3/26:ℝ)
  · have hm := intervalMass_gamma_le_sum 24 2 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h5 : d≤(3/25:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 24 (j0 := 3) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h6 : d≤(2/13:ℝ)
  · have hm := intervalMass_gamma_le_sum 24 3 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h7 : d≤(4/25:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 24 (j0 := 4) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h8 : d≤(5/26:ℝ)
  · have hm := intervalMass_gamma_le_sum 24 4 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h9 : d≤(1/5:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 24 (j0 := 5) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h10 : d≤(3/13:ℝ)
  · have hm := intervalMass_gamma_le_sum 24 5 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h11 : d≤(6/25:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 24 (j0 := 6) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h12 : d≤(7/26:ℝ)
  · have hm := intervalMass_gamma_le_sum 24 6 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h13 : d≤(7/25:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 24 (j0 := 7) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h14 : d≤(4/13:ℝ)
  · have hm := intervalMass_gamma_le_sum 24 7 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h15 : d≤(8/25:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 24 (j0 := 8) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h16 : d≤(9/26:ℝ)
  · have hm := intervalMass_gamma_le_sum 24 8 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h17 : d≤(9/25:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 24 (j0 := 9) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h18 : d≤(5/13:ℝ)
  · have hm := intervalMass_gamma_le_sum 24 9 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h19 : d≤(2/5:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 24 (j0 := 10) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h20 : d≤(11/26:ℝ)
  · have hm := intervalMass_gamma_le_sum 24 10 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h21 : d≤(11/25:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 24 (j0 := 11) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum 24 11 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem envelope_sharp_quarter {d : ℝ} (hd : (0/1:ℝ)≤d) (hdmax : d≤(4/9:ℝ)) : envelope d≤d/4 := by
  apply csSup_le (Set.range_nonempty _)
  rintro y ⟨k,rfl⟩
  by_cases hk : k<25
  · interval_cases k
    · exact gamma_sharp_quarter_0 hd hdmax
    · exact gamma_sharp_quarter_1 hd hdmax
    · exact gamma_sharp_quarter_2 hd hdmax
    · exact gamma_sharp_quarter_3 hd hdmax
    · exact gamma_sharp_quarter_4 hd hdmax
    · exact gamma_sharp_quarter_5 hd hdmax
    · exact gamma_sharp_quarter_6 hd hdmax
    · exact gamma_sharp_quarter_7 hd hdmax
    · exact gamma_sharp_quarter_8 hd hdmax
    · exact gamma_sharp_quarter_9 hd hdmax
    · exact gamma_sharp_quarter_10 hd hdmax
    · exact gamma_sharp_quarter_11 hd hdmax
    · exact gamma_sharp_quarter_12 hd hdmax
    · exact gamma_sharp_quarter_13 hd hdmax
    · exact gamma_sharp_quarter_14 hd hdmax
    · exact gamma_sharp_quarter_15 hd hdmax
    · exact gamma_sharp_quarter_16 hd hdmax
    · exact gamma_sharp_quarter_17 hd hdmax
    · exact gamma_sharp_quarter_18 hd hdmax
    · exact gamma_sharp_quarter_19 hd hdmax
    · exact gamma_sharp_quarter_20 hd hdmax
    · exact gamma_sharp_quarter_21 hd hdmax
    · exact gamma_sharp_quarter_22 hd hdmax
    · exact gamma_sharp_quarter_23 hd hdmax
    · exact gamma_sharp_quarter_24 hd hdmax
  · have hk25 : (25:ℝ)≤k := by exact_mod_cast (Nat.le_of_not_gt hk)
    have hd0 : 0≤d := by linarith
    have hm := intervalMass_gamma_le_quadratic k hd0
    have hh : (d*d+d)/(2*((k:ℝ)+1))≤(d*d+d)/52 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
      linarith
    have hp := mul_nonneg hd0 (show 0≤(4:ℝ)/9-d by linarith)
    nlinarith
theorem gamma_sharp_upper_0 {d : ℝ} (hd : (4/9:ℝ)≤d) (hdmax : d≤(1/2:ℝ)) :
    intervalMass (gamma 0) d≤d-1/3 := by
  by_cases hb : d≤(4/9:ℝ)
  · have hm := intervalMass_gamma_le_sum 0 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum 0 0 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_upper_1 {d : ℝ} (hd : (4/9:ℝ)≤d) (hdmax : d≤(1/2:ℝ)) :
    intervalMass (gamma 1) d≤d-1/3 := by
  by_cases hb : d≤(4/9:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 1 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum_trunc 1 (j0 := 1) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_upper_2 {d : ℝ} (hd : (4/9:ℝ)≤d) (hdmax : d≤(1/2:ℝ)) :
    intervalMass (gamma 2) d≤d-1/3 := by
  by_cases hb : d≤(4/9:ℝ)
  · have hm := intervalMass_gamma_le_sum 2 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum 2 1 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_upper_3 {d : ℝ} (hd : (4/9:ℝ)≤d) (hdmax : d≤(1/2:ℝ)) :
    intervalMass (gamma 3) d≤d-1/3 := by
  by_cases hb : d≤(4/9:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 3 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum_trunc 3 (j0 := 2) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_upper_4 {d : ℝ} (hd : (4/9:ℝ)≤d) (hdmax : d≤(1/2:ℝ)) :
    intervalMass (gamma 4) d≤d-1/3 := by
  by_cases hb : d≤(4/9:ℝ)
  · have hm := intervalMass_gamma_le_sum 4 2 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum 4 2 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_upper_5 {d : ℝ} (hd : (4/9:ℝ)≤d) (hdmax : d≤(1/2:ℝ)) :
    intervalMass (gamma 5) d≤d-1/3 := by
  by_cases hb : d≤(4/9:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 5 (j0 := 3) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum_trunc 5 (j0 := 3) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_upper_6 {d : ℝ} (hd : (4/9:ℝ)≤d) (hdmax : d≤(1/2:ℝ)) :
    intervalMass (gamma 6) d≤d-1/3 := by
  by_cases hb : d≤(4/9:ℝ)
  · have hm := intervalMass_gamma_le_sum 6 3 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum 6 3 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_upper_7 {d : ℝ} (hd : (4/9:ℝ)≤d) (hdmax : d≤(1/2:ℝ)) :
    intervalMass (gamma 7) d≤d-1/3 := by
  by_cases hb : d≤(4/9:ℝ)
  · have hm := intervalMass_gamma_le_sum 7 3 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum_trunc 7 (j0 := 4) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_upper_8 {d : ℝ} (hd : (4/9:ℝ)≤d) (hdmax : d≤(1/2:ℝ)) :
    intervalMass (gamma 8) d≤d-1/3 := by
  by_cases hb : d≤(4/9:ℝ)
  · have hm := intervalMass_gamma_le_sum 8 4 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum 8 4 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_upper_9 {d : ℝ} (hd : (4/9:ℝ)≤d) (hdmax : d≤(1/2:ℝ)) :
    intervalMass (gamma 9) d≤d-1/3 := by
  by_cases hb : d≤(4/9:ℝ)
  · have hm := intervalMass_gamma_le_sum 9 4 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(5/11:ℝ)
  · have hm := intervalMass_gamma_le_sum 9 4 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum_trunc 9 (j0 := 5) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_upper_10 {d : ℝ} (hd : (4/9:ℝ)≤d) (hdmax : d≤(1/2:ℝ)) :
    intervalMass (gamma 10) d≤d-1/3 := by
  by_cases hb : d≤(4/9:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 10 (j0 := 5) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(5/11:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 10 (j0 := 5) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum 10 5 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_upper_11 {d : ℝ} (hd : (4/9:ℝ)≤d) (hdmax : d≤(1/2:ℝ)) :
    intervalMass (gamma 11) d≤d-1/3 := by
  by_cases hb : d≤(4/9:ℝ)
  · have hm := intervalMass_gamma_le_sum 11 5 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(6/13:ℝ)
  · have hm := intervalMass_gamma_le_sum 11 5 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum_trunc 11 (j0 := 6) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_upper_12 {d : ℝ} (hd : (4/9:ℝ)≤d) (hdmax : d≤(1/2:ℝ)) :
    intervalMass (gamma 12) d≤d-1/3 := by
  by_cases hb : d≤(4/9:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 12 (j0 := 6) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(6/13:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 12 (j0 := 6) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum 12 6 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_upper_13 {d : ℝ} (hd : (4/9:ℝ)≤d) (hdmax : d≤(1/2:ℝ)) :
    intervalMass (gamma 13) d≤d-1/3 := by
  by_cases hb : d≤(4/9:ℝ)
  · have hm := intervalMass_gamma_le_sum 13 6 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(7/15:ℝ)
  · have hm := intervalMass_gamma_le_sum 13 6 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum_trunc 13 (j0 := 7) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_upper_14 {d : ℝ} (hd : (4/9:ℝ)≤d) (hdmax : d≤(1/2:ℝ)) :
    intervalMass (gamma 14) d≤d-1/3 := by
  by_cases hb : d≤(4/9:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 14 (j0 := 7) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(7/15:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 14 (j0 := 7) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum 14 7 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_upper_15 {d : ℝ} (hd : (4/9:ℝ)≤d) (hdmax : d≤(1/2:ℝ)) :
    intervalMass (gamma 15) d≤d-1/3 := by
  by_cases hb : d≤(4/9:ℝ)
  · have hm := intervalMass_gamma_le_sum 15 7 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(8/17:ℝ)
  · have hm := intervalMass_gamma_le_sum 15 7 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum_trunc 15 (j0 := 8) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_upper_16 {d : ℝ} (hd : (4/9:ℝ)≤d) (hdmax : d≤(1/2:ℝ)) :
    intervalMass (gamma 16) d≤d-1/3 := by
  by_cases hb : d≤(4/9:ℝ)
  · have hm := intervalMass_gamma_le_sum 16 7 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(8/17:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 16 (j0 := 8) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum 16 8 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_upper_17 {d : ℝ} (hd : (4/9:ℝ)≤d) (hdmax : d≤(1/2:ℝ)) :
    intervalMass (gamma 17) d≤d-1/3 := by
  by_cases hb : d≤(4/9:ℝ)
  · have hm := intervalMass_gamma_le_sum 17 8 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(9/19:ℝ)
  · have hm := intervalMass_gamma_le_sum 17 8 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum_trunc 17 (j0 := 9) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_upper_18 {d : ℝ} (hd : (4/9:ℝ)≤d) (hdmax : d≤(1/2:ℝ)) :
    intervalMass (gamma 18) d≤d-1/3 := by
  by_cases hb : d≤(4/9:ℝ)
  · have hm := intervalMass_gamma_le_sum 18 8 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(9/20:ℝ)
  · have hm := intervalMass_gamma_le_sum 18 8 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(9/19:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 18 (j0 := 9) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum 18 9 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_upper_19 {d : ℝ} (hd : (4/9:ℝ)≤d) (hdmax : d≤(1/2:ℝ)) :
    intervalMass (gamma 19) d≤d-1/3 := by
  by_cases hb : d≤(4/9:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 19 (j0 := 9) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(9/20:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 19 (j0 := 9) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(10/21:ℝ)
  · have hm := intervalMass_gamma_le_sum 19 9 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum_trunc 19 (j0 := 10) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_upper_20 {d : ℝ} (hd : (4/9:ℝ)≤d) (hdmax : d≤(1/2:ℝ)) :
    intervalMass (gamma 20) d≤d-1/3 := by
  by_cases hb : d≤(4/9:ℝ)
  · have hm := intervalMass_gamma_le_sum 20 9 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(5/11:ℝ)
  · have hm := intervalMass_gamma_le_sum 20 9 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(10/21:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 20 (j0 := 10) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum 20 10 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_upper_21 {d : ℝ} (hd : (4/9:ℝ)≤d) (hdmax : d≤(1/2:ℝ)) :
    intervalMass (gamma 21) d≤d-1/3 := by
  by_cases hb : d≤(4/9:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 21 (j0 := 10) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(5/11:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 21 (j0 := 10) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(11/23:ℝ)
  · have hm := intervalMass_gamma_le_sum 21 10 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum_trunc 21 (j0 := 11) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_upper_22 {d : ℝ} (hd : (4/9:ℝ)≤d) (hdmax : d≤(1/2:ℝ)) :
    intervalMass (gamma 22) d≤d-1/3 := by
  by_cases hb : d≤(4/9:ℝ)
  · have hm := intervalMass_gamma_le_sum 22 10 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(11/24:ℝ)
  · have hm := intervalMass_gamma_le_sum 22 10 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(11/23:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 22 (j0 := 11) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum 22 11 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_upper_23 {d : ℝ} (hd : (4/9:ℝ)≤d) (hdmax : d≤(1/2:ℝ)) :
    intervalMass (gamma 23) d≤d-1/3 := by
  by_cases hb : d≤(4/9:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 23 (j0 := 11) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(11/24:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 23 (j0 := 11) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(12/25:ℝ)
  · have hm := intervalMass_gamma_le_sum 23 11 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum_trunc 23 (j0 := 12) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem gamma_sharp_upper_24 {d : ℝ} (hd : (4/9:ℝ)≤d) (hdmax : d≤(1/2:ℝ)) :
    intervalMass (gamma 24) d≤d-1/3 := by
  by_cases hb : d≤(4/9:ℝ)
  · have hm := intervalMass_gamma_le_sum 24 11 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h0 : d≤(6/13:ℝ)
  · have hm := intervalMass_gamma_le_sum 24 11 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
    norm_num [Finset.sum_range_succ] at hm
    linarith
  by_cases h1 : d≤(12/25:ℝ)
  · have hm := intervalMass_gamma_le_sum_trunc 24 (j0 := 12) (d := d) (by norm_num) (hj0_of_le (d := d) (by norm_num <;> linarith)) (by norm_num <;> linarith)
    norm_num [Finset.sum_range_succ] at hm
    linarith
  have hm := intervalMass_gamma_le_sum 24 12 (d := d) (hj0_of_le (d := d) (by norm_num <;> linarith))
  norm_num [Finset.sum_range_succ] at hm
  linarith
theorem envelope_sharp_upper {d : ℝ} (hd : (4/9:ℝ)≤d) (hdmax : d≤(1/2:ℝ)) : envelope d≤d-1/3 := by
  apply csSup_le (Set.range_nonempty _)
  rintro y ⟨k,rfl⟩
  by_cases hk : k<25
  · interval_cases k
    · exact gamma_sharp_upper_0 hd hdmax
    · exact gamma_sharp_upper_1 hd hdmax
    · exact gamma_sharp_upper_2 hd hdmax
    · exact gamma_sharp_upper_3 hd hdmax
    · exact gamma_sharp_upper_4 hd hdmax
    · exact gamma_sharp_upper_5 hd hdmax
    · exact gamma_sharp_upper_6 hd hdmax
    · exact gamma_sharp_upper_7 hd hdmax
    · exact gamma_sharp_upper_8 hd hdmax
    · exact gamma_sharp_upper_9 hd hdmax
    · exact gamma_sharp_upper_10 hd hdmax
    · exact gamma_sharp_upper_11 hd hdmax
    · exact gamma_sharp_upper_12 hd hdmax
    · exact gamma_sharp_upper_13 hd hdmax
    · exact gamma_sharp_upper_14 hd hdmax
    · exact gamma_sharp_upper_15 hd hdmax
    · exact gamma_sharp_upper_16 hd hdmax
    · exact gamma_sharp_upper_17 hd hdmax
    · exact gamma_sharp_upper_18 hd hdmax
    · exact gamma_sharp_upper_19 hd hdmax
    · exact gamma_sharp_upper_20 hd hdmax
    · exact gamma_sharp_upper_21 hd hdmax
    · exact gamma_sharp_upper_22 hd hdmax
    · exact gamma_sharp_upper_23 hd hdmax
    · exact gamma_sharp_upper_24 hd hdmax
  · have hk25 : (25:ℝ)≤k := by exact_mod_cast (Nat.le_of_not_gt hk)
    have hd0 : 0≤d := by linarith
    have hm := intervalMass_gamma_le_quadratic k hd0
    have hh : (d*d+d)/(2*((k:ℝ)+1))≤(d*d+d)/52 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
      linarith
    have hp := mul_nonneg (show 0≤d-(4:ℝ)/9 by linarith) (show 0≤(13:ℝ)/9-d by linarith)
    nlinarith
theorem envelope_left_plateau_upper {d : ℝ} (hd : d≤3/8) : envelope d≤1/12 := by
  have hh := envelope_mono (d₁ := d) (d₂ := 23/60) (by linarith)
  rw [Erdos361.W0Corners.envelope_23_60] at hh
  exact hh
#print axioms envelope_sharp_quarter
#print axioms envelope_sharp_upper
#print axioms envelope_left_plateau_upper
end Erdos361.A5Payment
