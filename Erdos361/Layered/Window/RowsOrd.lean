import Erdos361.Layered.Window.Third
import Erdos361.Layered.Window.ThreeQuotOrd
import Erdos361.Layered.Low.Low.UnirecModel

/-! # P8 (part): ordinary 8.58 (`prop:cj-unirec`), the five parameter groups

For ordinary input only the rows of W8LOW's `rowsR` without an `ℓ`-condition are used (`x.2.2.2 = 0`); they are
exactly the five groups of E361_Window §4:
`[252/73,7/2]`, `[7/2,4]` (`Q_0 = 22`), `[4,5]` (`H = 30/7, L = 17, Q_0 = 24`), `[5,6]` (`Q_0 = 24`),
`[r,r+1], r = 6,7` (`Q_0 = 25`).  The budget inputs are envelope bounds only (`row_norm_ord`, a copy of the
ℓ-free cases of W8LOW `Low.row_norm` with the window budget `b` in place of the model bound); "relabelling below
`H`" is W8LOW's class-level `Low.normalise` (`U = u(1-h/(r+1))/B`).  The class-level recursion
`Low.unirec_model` with its finite certificates is reused unchanged. -/

set_option autoImplicit false

noncomputable section

open scoped Pointwise Classical
open Finset MeasureTheory Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.Low Shortcut.W8LOW.P8
namespace Shortcut.WIN

/-- the ℓ-free cases of `Low.row_norm` for any budget `b ≥ envelope` that is exceeded -/
theorem row_norm_ord {x : (ℕ × ℚ × ℚ × ℕ) × (ℚ × ℚ) × (ℕ × ℕ)} (hx : x ∈ rowsR) (hfree : x.2.2.2 = 0)
    {d b F : ℝ} (hd : 0 < d) (hd1 : (x.2.1.1 : ℝ) ≤ d) (hd2 : d ≤ (x.2.1.2 : ℝ)) (hE : envelope d ≤ b)
    (hu : b < F) : NormHyp d F (x.1.2.1 : ℝ) (x.1.2.2.1 : ℝ) := by
  simp only [rowsR, List.mem_cons, List.not_mem_nil, or_false] at hx
  unfold NormHyp
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only at hd1 hd2 hfree ⊢ <;> push_cast at hd1 hd2 ⊢ <;> (try norm_num at hfree)
  · have h7 := env_ge_U7 (d := d) (by linarith)
    rw [min_eq_right (by linarith)] at h7
    left
    exact ⟨le_inv_of hd (by linarith), by linarith⟩
  · have h7 := env_ge_U7 (d := d) (by linarith)
    rw [min_eq_left hd2] at h7
    have hb := env_ge_band 3 (d := d) (by norm_num; linarith)
    norm_num at hb
    left
    refine ⟨le_inv_of hd (by linarith), ?_⟩
    rcases le_total d (79 / 280) with h | h <;> linarith
  · have hb := env_ge_band 4 (d := d) (by norm_num; linarith)
    have hg := env_ge_gap (N := 4) (by norm_num) (d := d) (by norm_num; linarith) (by norm_num; linarith)
    norm_num at hb hg
    have hfl : ⌊(30 / 7 : ℝ)⌋₊ = 4 := floor_eq' (by norm_num) (by norm_num)
    rcases le_or_gt (d * (30 / 7)) 1 with h | h
    · left
      exact ⟨le_inv_of hd h, by linarith⟩
    · right
      rw [hfl]
      exact ⟨inv_lt_of hd h, by norm_num, by push_cast; linarith⟩
  · have hb := env_ge_band 5 (d := d) (by norm_num; linarith)
    have hg := env_ge_gap (N := 5) (by norm_num) (d := d) (by norm_num; linarith) (by norm_num; linarith)
    norm_num at hb hg
    have hfl : ⌊(42 / 8 : ℝ)⌋₊ = 5 := floor_eq' (by norm_num) (by norm_num)
    rcases le_or_gt (d * (42 / 8)) 1 with h | h
    · left
      exact ⟨le_inv_of hd h, by linarith⟩
    · right
      rw [hfl]
      exact ⟨inv_lt_of hd h, by norm_num, by push_cast; linarith⟩
  · have hb := env_ge_band 6 (d := d) (by norm_num; linarith)
    have hg := env_ge_gap (N := 6) (by norm_num) (d := d) (by norm_num; linarith) (by norm_num; linarith)
    norm_num at hb hg
    have hfl : ⌊(56 / 9 : ℝ)⌋₊ = 6 := floor_eq' (by norm_num) (by norm_num)
    rcases le_or_gt (d * (56 / 9)) 1 with h | h
    · left
      exact ⟨le_inv_of hd h, by linarith⟩
    · right
      rw [hfl]
      exact ⟨inv_lt_of hd h, by norm_num, by push_cast; linarith⟩
  · have hb := env_ge_band 7 (d := d) (by norm_num; linarith)
    have hg := env_ge_gap (N := 7) (by norm_num) (d := d) (by norm_num; linarith) (by norm_num; linarith)
    norm_num at hb hg
    have hfl : ⌊(72 / 10 : ℝ)⌋₊ = 7 := floor_eq' (by norm_num) (by norm_num)
    rcases le_or_gt (d * (72 / 10)) 1 with h | h
    · left
      exact ⟨le_inv_of hd h, by linarith⟩
    · right
      rw [hfl]
      exact ⟨inv_lt_of hd h, by norm_num, by push_cast; linarith⟩

/-- `⌊H⌋ ≤ h` on the range of each row (copy of `Low.row_floor` for a plain `d`) -/
theorem row_floor_ord {x : (ℕ × ℚ × ℚ × ℕ) × (ℚ × ℚ) × (ℕ × ℕ)} (hx : x ∈ rowsR) {d : ℝ} (hd : 0 < d)
    (hd2 : d ≤ (x.2.1.2 : ℝ)) : (⌊((x.1.2.1 : ℚ) : ℝ)⌋₊ : ℝ) ≤ 1 / d := by
  simp only [rowsR, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only at hd2 ⊢ <;> push_cast at hd2 ⊢
  · rw [floor_eq' (n := 3) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 3) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 3) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 4) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 4) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 4) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 4) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 4) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 5) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 6) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)
  · rw [floor_eq' (n := 7) (by norm_num) (by norm_num)]; exact le_inv_of hd (by push_cast; linarith)

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] [IsAddCyclic Q]

namespace WindowInput

variable {Ω : Q → Set ℝ} {ν σ : Q} {a d b : ℝ} {n : ℕ}

/-- `IdxHyp` for a window input: `idx` from the prime-power factor, `half` from the row's `Q_0` hypothesis -/
theorem idxHyp (W : WindowInput Ω ν σ a d b n) {M L h' : ℕ} (hh : h' ≤ n)
    (hM : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → K.index < M → ∀ y, ¬ HalfFull Ω a d K y)
    (hE : ∀ H : AddSubgroup Q, σ ∈ H → ν ∉ H → exception M H.index = true →
      (Finset.univ.filter (HalfFull Ω a d H)).card ≤ 2) :
    IdxHyp Ω a d σ ν M L h' where
  idx H _ hνH := by
    obtain ⟨p, e, hp, he, hpI, hn⟩ := W.ppow H hνH
    have := W.idx H hνH
    have := W.n3
    exact allowed_of_ppow hp he (by omega) hpI (Nat.pos_of_ne_zero H.index_ne_zero_of_finite) (by omega)
  half H hσH hνH hc y hy := by
    rcases hc with h | h
    · exact hM H hσH hνH h y hy
    · exact W.not_prime H hνH (isPrimeI_prime h)
  exc := hE

/-- **8.58, one ℓ-free row, ordinary**: an `IdxHyp` for the row contradicts the window input -/
theorem row (W : WindowInput Ω ν σ a d b n) {x : (ℕ × ℚ × ℚ × ℕ) × (ℚ × ℚ) × (ℕ × ℕ)} (hx : x ∈ rowsR)
    (hfree : x.2.2.2 = 0) (hd1 : (x.2.1.1 : ℝ) ≤ d) (hd2 : d ≤ (x.2.1.2 : ℝ))
    (hX : IdxHyp Ω a d σ ν x.1.1 x.1.2.2.2 (floorN x.1.2.1)) : False := by
  have C := W.clock
  have ha := C.ha
  have hd := W.d_pos
  have hr := rowsR_mem hx
  obtain ⟨Cf, hC⟩ := rows_coef hr
  obtain ⟨μ, hμ⟩ := W.even
  have hd3 : 3 * d ≤ 1 + 2 * a := by
    have : d ≤ 73 / 252 := by
      refine hd2.trans ?_
      simp only [rowsR, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    linarith
  have hM : 1 ≤ x.1.1 := by
    simp only [rowsR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hN := row_norm_ord hx hfree hd hd1 hd2 W.env W.ex
  have hB : (0 : ℝ) < (x.1.2.2.1 : ℝ) := by
    simp only [rowsR, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨U, hU, hrelax, hmass⟩ := normalise hd ha hB hN
  have hsum := unirec_model hr hC C.adm ha C.root C.least hμ C.had hd3 hM hX W.fam
    (row_floor_ord hx hd hd2) hU hrelax
  rw [sum_wq_eq C.adm ha C.least hd.le hU] at hsum
  linarith

end WindowInput
end Shortcut.WIN
end
