import Erdos361.Layered.Window.RowsOrd

/-! # P9: the window merge (E361_Window §4) — `Radical` from the ordinary 8.56

For an ordinary window input with `n = ⌊1/d⌋`:
* `n = 3`: `73/252 < d < 1/3` by 8.65 (`third_false`); `1/4 < d ≤ 73/252` by the two `Q_0 = 22` rows of 8.58;
* `n = 4, 5`: the `Q_0 = 24` rows of 8.58, with 8.57 (`threequot`) at the exceptional indices `24, 25, 27`;
* `n = 6, 7`: the `Q_0 = 25` rows of 8.58 when the minimal half-full avoiding index is `≥ 25`; otherwise 8.56(ii);
* `n ≥ 8`: 8.56(i).
The two parts of 8.56 for ordinary input are stated as `LowCutI` / `LowCutII` (W8LOW's `lowcut_i_core` /
`lowcut_ii_core` with ordinary hypotheses); with the endpoint `ThirdEndpoint` (`d = 1/3`, discharged at the root by W8UP) they are the only inputs of
`radical_of_lowcut`; the window chain itself imports nothing from W8UP. -/

set_option autoImplicit false

noncomputable section

open scoped Pointwise Classical
open Finset MeasureTheory Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.Low Shortcut.W8LOW.P8
namespace Shortcut.WIN

/-- 8.56(i), ordinary: no window input with `n ≥ 8`. -/
def LowCutI : Prop :=
  ∀ (Q : Type) [Fintype Q] [AddCommGroup Q] [IsAddCyclic Q] (Ω : Q → Set ℝ) (ν σ : Q) (a d b : ℝ) (n : ℕ),
    WindowInput Ω ν σ a d b n → 8 ≤ n → False

/-- 8.56(ii), ordinary: for `n = 6, 7` the minimal half-full avoiding index is not `≤ 24`. -/
def LowCutII : Prop :=
  ∀ (Q : Type) [Fintype Q] [AddCommGroup Q] [IsAddCyclic Q] (Ω : Q → Set ℝ) (ν σ : Q) (a d b : ℝ) (n : ℕ),
    WindowInput Ω ν σ a d b n → 6 ≤ n → n ≤ 7 →
    ∀ H : AddSubgroup Q, σ ∈ H → ν ∉ H → (∃ y, HalfFull Ω a d H y) →
      (∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → K.index < H.index → ∀ k, ¬ HalfFull Ω a d K k) →
      H.index ≤ 24 → False

variable {Q : Type} [Fintype Q] [AddCommGroup Q] [IsAddCyclic Q]

namespace WindowInput

variable {Ω : Q → Set ℝ} {ν σ : Q} {a d b : ℝ} {n : ℕ}

theorem d_gt (W : WindowInput Ω ν σ a d b n) : 1 / ((n : ℝ) + 1) < d := by
  rw [div_lt_iff₀ (by positivity)]; linarith [W.nd']

theorem d_le (W : WindowInput Ω ν σ a d b n) : d ≤ 1 / (n : ℝ) := by
  have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := W.n3; omega)
  rw [le_div_iff₀ this]; linarith [W.nd]

theorem hQ24 (W : WindowInput Ω ν σ a d b n) (hn6 : n ≤ 6) :
    ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → ∀ y, HalfFull Ω a d K y → 24 ≤ K.index := by
  intro K h1 h2 y hy
  by_contra h
  exact W.hQ0_24 hn6 K h1 h2 (by omega) y hy

/-- `1/8 < d < 1/3` with `n ≤ 5`: 8.65 and the rows of 8.58 -/
theorem mid_false (W : WindowInput Ω ν σ a d b n) (hd3 : d < 1 / 3) (hn5 : n ≤ 5) : False := by
  have h1 := W.d_gt
  have h2 := W.d_le
  have hn3 := W.n3
  have hlt : ∀ M : ℕ, M ≤ 24 → ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → K.index < M → ∀ y,
      ¬ HalfFull Ω a d K y :=
    fun M hM K k1 k2 hK y hy => W.hQ0_24 (by omega) K k1 k2 (by omega) y hy
  have hE22 : ∀ H : AddSubgroup Q, σ ∈ H → ν ∉ H → exception 22 H.index = true →
      (Finset.univ.filter (HalfFull Ω a d H)).card ≤ 2 := fun H _ _ h => by simp [exception] at h
  have hE24 : ∀ H : AddSubgroup Q, σ ∈ H → ν ∉ H → exception 24 H.index = true →
      (Finset.univ.filter (HalfFull Ω a d H)).card ≤ 2 → True := fun _ _ _ _ _ => trivial
  clear hE24
  interval_cases n
  · -- `n = 3`
    push_cast at h1 h2
    rcases lt_or_ge (73 / 252 : ℝ) d with h | h
    · exact W.third_false h hd3
    rcases le_total d (2 / 7) with h' | h'
    · exact W.row (x := ((22, 7/2, 14/79, 11), (1/4, 2/7), (8, 0))) (by simp [rowsR]) rfl
        (by norm_num; linarith) (by norm_num; linarith)
        (W.idxHyp (by show floorN (7/2) ≤ 3; rw [floorN_eq (n := 3) (by norm_num) (by norm_num)])
          (hlt 22 (by norm_num)) hE22)
    · exact W.row (x := ((22, 252/73, 27/146, 11), (2/7, 73/252), (8, 0))) (by simp [rowsR]) rfl
        (by norm_num; linarith) (by norm_num; linarith)
        (W.idxHyp (by show floorN (252/73) ≤ 3; rw [floorN_eq (n := 3) (by norm_num) (by norm_num)])
          (hlt 22 (by norm_num)) hE22)
  · -- `n = 4`
    push_cast at h1 h2
    norm_num at h1 h2
    exact W.row (x := ((24, 30/7, 1/7, 17), (1/5, 1/4), (17, 0))) (by simp [rowsR]) rfl
      (by norm_num; linarith) (by norm_num; linarith)
      (W.idxHyp (by show floorN (30/7) ≤ 4; rw [floorN_eq (n := 4) (by norm_num) (by norm_num)])
        (hlt 24 le_rfl) fun H hσ hν h => by
          simp only [exception, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
          exact W.threequot (by linarith) h2 (W.hQ24 (by norm_num)) H hσ hν (by omega))
  · -- `n = 5`
    push_cast at h1 h2
    norm_num at h1 h2
    exact W.row (x := ((24, 42/8, 1/8, 11), (1/6, 1/5), (8, 0))) (by simp [rowsR]) rfl
      (by norm_num; linarith) (by norm_num; linarith)
      (W.idxHyp (by show floorN (42/8) ≤ 5; rw [floorN_eq (n := 5) (by norm_num) (by norm_num)])
        (hlt 24 le_rfl) fun H hσ hν h => by
          simp only [exception, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at h
          exact W.threequot h1.le (by linarith) (W.hQ24 (by norm_num)) H hσ hν (by omega))

/-- `1/8 < d ≤ 1/6` (`n = 6, 7`) when the minimal half-full avoiding index is `≥ 25`: the last rows of 8.58 -/
theorem low_rows_false (W : WindowInput Ω ν σ a d b n) (hn6 : 6 ≤ n) (hn7 : n ≤ 7)
    (hQ25 : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → ∀ y, HalfFull Ω a d K y → 25 ≤ K.index) : False := by
  have h1 := W.d_gt
  have h2 := W.d_le
  have hM : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → K.index < 25 → ∀ y, ¬ HalfFull Ω a d K y :=
    fun K k1 k2 hK y hy => by have := hQ25 K k1 k2 y hy; omega
  have hE : ∀ H : AddSubgroup Q, σ ∈ H → ν ∉ H → exception 25 H.index = true →
      (Finset.univ.filter (HalfFull Ω a d H)).card ≤ 2 := fun H _ _ h => by simp [exception] at h
  interval_cases n
  · push_cast at h1 h2
    norm_num at h1 h2
    exact W.row (x := ((25, 56/9, 1/9, 11), (1/7, 1/6), (8, 0))) (by simp [rowsR]) rfl
      (by norm_num; linarith) (by norm_num; linarith)
      (W.idxHyp (by show floorN (56/9) ≤ 6; rw [floorN_eq (n := 6) (by norm_num) (by norm_num)]) hM hE)
  · push_cast at h1 h2
    norm_num at h1 h2
    exact W.row (x := ((25, 72/10, 1/10, 11), (1/8, 1/7), (8, 0))) (by simp [rowsR]) rfl
      (by norm_num; linarith) (by norm_num; linarith)
      (W.idxHyp (by show floorN (72/10) ≤ 7; rw [floorN_eq (n := 7) (by norm_num) (by norm_num)]) hM hE)

/-- **the ordinary window proposition**, conditional on the ordinary 8.56 -/
theorem false_of_lowcut (hI : LowCutI) (hII : LowCutII) (W : WindowInput Ω ν σ a d b n)
    (hd3 : d < 1 / 3) : False := by
  rcases le_or_gt n 5 with h5 | h5
  · exact W.mid_false hd3 h5
  rcases le_or_gt n 7 with h7 | h7
  · refine W.low_rows_false (by omega) h7 ?_
    intro K hσK hνK y hy
    by_contra hlt
    push Not at hlt
    let P : ℕ → Prop := fun m => ∃ H : AddSubgroup Q, σ ∈ H ∧ ν ∉ H ∧ (∃ y, HalfFull Ω a d H y) ∧ H.index = m
    have hP : ∃ m, P m := ⟨_, K, hσK, hνK, ⟨y, hy⟩, rfl⟩
    obtain ⟨H, k1, k2, k3, k4⟩ := Nat.find_spec hP
    have hle : H.index ≤ K.index := k4 ▸ Nat.find_min' hP ⟨K, hσK, hνK, ⟨y, hy⟩, rfl⟩
    refine hII Q Ω ν σ a d b n W (by omega) h7 H k1 k2 k3 ?_ (by omega)
    intro K' h1 h2 hK' k' hk'
    have := Nat.find_min' hP ⟨K', h1, h2, ⟨k', hk'⟩, rfl⟩
    omega
  · exact hI Q Ω ν σ a d b n W (by omega)

end WindowInput

/-- **`Radical` from the ordinary 8.56** (E361_Window §1, §4; the only open inputs are `LowCutI`, `LowCutII`). -/
theorem radical_of_lowcut (hthird : ThirdEndpoint) (hI : LowCutI) (hII : LowCutII) : Summit.Radical :=
  Prep.radical_of_trunc (radicalTrunc_of_window hthird fun _ _ _ _ _ _ _ _ _ hd W =>
    W.false_of_lowcut hI hII hd)

end Shortcut.WIN
end
