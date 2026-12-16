import Erdos361.Paper.BasicLower

/-!
# The piecewise linear formula for `S(d)` (`prop:S-formula`, `cor:S-middle`)

`SFormula e f D B` says that `S(d) = B + (d - D)₊` on `[e,f]`.
-/

set_option autoImplicit false
noncomputable section
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations
namespace Erdos361.Paper

/-- `eq:S-piecewise` on the interval `[e,f]`. -/
def SFormula (e f D B : ℝ) : Prop :=
  ∀ d, e ≤ d → d ≤ f → envelope d = B + max 0 (d - D)

private theorem seg {e f D B : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ D) (he : B ≤ envelope e)
    (hf : B + (f - D) ≤ envelope f) (hD : envelope D ≤ B) : SFormula e f D B := by
  intro d hd hdf
  rcases le_total d D with h | h
  · rw [max_eq_left (by linarith), add_zero]
    exact le_antisymm ((envelope_mono h).trans hD) (he.trans (envelope_mono hd))
  · rw [max_eq_right (by linarith)]
    refine le_antisymm ?_ ?_
    · linarith [Num.envelope_lip (h0.trans h1) h]
    · linarith [Num.envelope_lip (h0.trans hd) hdf]

/-- `prop:S-formula`, the intervals `[1/(m+1), 1/m]`, `m ≥ 4`. -/
theorem S_formula_low {m : ℕ} (hm : 4 ≤ m) :
    SFormula (1 / (m + 1)) (1 / m) (1 / (m + 1) + 1 / ((m + 1) * (m + 2)))
      (1 / ((m + 1) * (m + 2))) := by
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hB : (0 : ℝ) ≤ 1 / ((m + 1) * (m + 2)) := by positivity
  have hc := Window.corners_envelope.low (m + 3) (by omega)
  have e1 : ((m + 3 : ℕ) : ℝ) - 1 = m + 2 := by push_cast; ring
  have e2 : ((m + 3 : ℕ) : ℝ) - 2 = m + 1 := by push_cast; ring
  rw [e1, e2] at hc
  refine seg (by positivity) (by linarith) ?_ ?_ ?_
  · have h := Num.envelope_bands (m + 1) 1 (by omega) (by omega)
    push_cast at h
    refine le_trans (le_of_eq ?_) h
    field_simp; ring
  · have h := Num.envelope_bands m 1 (by omega) (by omega)
    push_cast at h
    refine le_trans (le_of_eq ?_) h
    field_simp; ring
  · have e3 : (1 : ℝ) / (m + 1) + 1 / ((m + 1) * (m + 2)) =
        ((m + 3 : ℕ) : ℝ) / ((m + 2) * (m + 1)) := by push_cast; field_simp; ring
    rw [e3, mul_comm ((m : ℝ) + 1)]
    exact hc

/-- `prop:S-formula`, the six rows of `tab:S-intervals`. -/
theorem S_formula_rows :
    SFormula (1 / 4) (2 / 7) (79 / 280) (1 / 20) ∧
    SFormula (2 / 7) (3 / 10) (921 / 3080) (3 / 56) ∧
    SFormula (3 / 10) (1 / 3) (67 / 220) (3 / 55) ∧
    SFormula (1 / 3) (2 / 5) (23 / 60) (1 / 12) ∧
    SFormula (2 / 5) (3 / 7) (59 / 140) (1 / 10) ∧
    SFormula (3 / 7) (1 / 2) (37 / 84) (3 / 28) := by
  have C := Window.corners_envelope
  have s1 := Num.S_one_four
  have s2 := Num.S_two_seven
  have s3 := Num.S_three_ten
  have s4 := Num.S_one_three
  have s5 := Num.S_two_five
  have s6 := Num.S_three_seven
  have s7 := Num.S_one_two
  refine ⟨seg ?_ ?_ s1 ?_ C.c1, seg ?_ ?_ s2 ?_ C.c2, seg ?_ ?_ s3 ?_ C.c3, seg ?_ ?_ s4 ?_ C.c4,
    seg ?_ ?_ s5 ?_ C.c5, seg ?_ ?_ s6 ?_ C.c6⟩ <;> linarith

/-- `cor:S-middle`. -/
theorem S_middle {v : ℝ} (h1 : 1 / 3 ≤ v) (h2 : v ≤ 1 / 2) :
    envelope v = max (1 / 12) (max (min v (2 / 5) - 3 / 10)
      (max (min v (3 / 7) - 9 / 28) (v - 1 / 3))) := by
  obtain ⟨-, -, -, r4, r5, r6⟩ := S_formula_rows
  have key : ∀ {a b c d x : ℝ}, (x = a ∨ x = b ∨ x = c ∨ x = d) → a ≤ x → b ≤ x → c ≤ x →
      d ≤ x → x = max a (max b (max c d)) := by
    intro a b c d x hx ha hb hc hd
    refine le_antisymm ?_ (max_le ha (max_le hb (max_le hc hd)))
    rcases hx with h | h | h | h <;> rw [h] <;> simp
  rcases le_total v (2 / 5) with h | h
  · rw [r4 v h1 h, min_eq_left h, min_eq_left (by linarith)]
    rcases le_total v (23 / 60) with h3 | h3
    · rw [max_eq_left (by linarith)]
      exact key (.inl (by norm_num)) (by linarith) (by linarith) (by linarith) (by linarith)
    · rw [max_eq_right (by linarith)]
      exact key (.inr (.inl (by ring))) (by linarith) (by linarith) (by linarith) (by linarith)
  rcases le_total v (3 / 7) with h' | h'
  · rw [r5 v h h', min_eq_right h, min_eq_left h']
    rcases le_total v (59 / 140) with h3 | h3
    · rw [max_eq_left (by linarith)]
      exact key (.inr (.inl (by norm_num))) (by linarith) (by linarith) (by linarith)
        (by linarith)
    · rw [max_eq_right (by linarith)]
      exact key (.inr (.inr (.inl (by ring)))) (by linarith) (by linarith) (by linarith)
        (by linarith)
  · rw [r6 v h' h2, min_eq_right h, min_eq_right h']
    rcases le_total v (37 / 84) with h3 | h3
    · rw [max_eq_left (by linarith)]
      exact key (.inr (.inr (.inl (by norm_num)))) (by linarith) (by linarith) (by linarith)
        (by linarith)
    · rw [max_eq_right (by linarith)]
      exact key (.inr (.inr (.inr (by ring)))) (by linarith) (by linarith) (by linarith)
        (by linarith)

end Erdos361.Paper
end

run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Paper.S_formula_low
run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Paper.S_formula_rows
run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Paper.S_middle
