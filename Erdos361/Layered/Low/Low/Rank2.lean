import Erdos361.Layered.Low.Low.Rank2Aux

/-! # W8LOW: the rank-two case of prop:cj-lowcut (class level)

`rank_two`: on the final quotient `C = Q/U` with `B = {0,y}`, `y` generating `C`, `γ ∉ 2T + (n-2)B`, every
`γ`-avoiding subgroup of `C` of index `≥ n+2`, `[Q:U] ≤ n+2` (`= 8` if `n = 6`), `e = 0` and `f > d/(n+3)`:
contradiction.  (Paper: sec/08 "秩二", with W2's fix `J ≥ n+1`.) -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset MeasureTheory Set Erdos361.Final Erdos361.W0Contract

namespace Shortcut.W8LOW.Low

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ}

theorem rank_two (C : Clock Ω ν σ a d) {H U : AddSubgroup Q} (hσH : σ ∈ H) (hHU : H ≤ U)
    {n : ℕ} (hn6 : 6 ≤ n) (hnd : (n : ℝ) * d ≤ 1)
    {y : Q ⧸ U} (hB : actSet Ω d U = {0, y}) (hgen : ∀ c : Q ⧸ U, c ∈ AddSubgroup.zmultiples y)
    (T : Finset (Q ⧸ U)) (hTB : T ⊆ actSet Ω d U) (hT : T.Nonempty)
    (hhalf : ∀ c, HalfFull Ω a d U c → c ∈ T)
    (hγ : (ν : Q ⧸ U) ∉ 2 • T + (n - 2) • actSet Ω d U)
    (hidx : ∀ S : AddSubgroup (Q ⧸ U), (ν : Q ⧸ U) ∉ S → n + 2 ≤ S.index)
    (hJle : U.index ≤ n + 2) (hJ6 : n = 6 → U.index = 8)
    (he0 : ¬ (HalfFull Ω a d U 0 ∧ d / 2 < phi Ω d U 0))
    (hf : (U.index : ℝ) * d / (n + 3) < U.index * prefixMass Ω d) : False := by
  have hd : 0 < d := C.ha.trans_le C.had
  have ha := C.ha
  have hσU : σ ∈ U := hHU hσH
  set B := actSet Ω d U with hBdef
  set k := n - 2 with hk
  set γ : Q ⧸ U := (ν : Q ⧸ U)
  have h0B : (0 : Q ⧸ U) ∈ B := by rw [hB]; simp
  have hyB : y ∈ B := by rw [hB]; simp
  have hJcard : Nat.card (Q ⧸ U) = U.index := (AddSubgroup.index_eq_card U).symm
  have hord : addOrderOf y = U.index := by rw [addOrderOf_eq_card_of_forall_mem_zmultiples hgen, hJcard]
  -- words in `2T + kB`
  have hmem : ∀ c ∈ T, ∀ c' ∈ T, ∀ j ≤ k, c + c' + j • y ∈ 2 • T + k • B := fun c hc c' hc' j hj =>
    Finset.mem_add.2 ⟨c + c', by rw [two_nsmul]; exact Finset.mem_add.2 ⟨c, hc, c', hc', rfl⟩, j • y,
      nsmul_mem_pair h0B hyB k j hj, rfl⟩
  have hT0 : 0 ∈ T → γ ≠ 0 := fun h0 hg => hγ (by
    have := hmem 0 h0 0 h0 0 (Nat.zero_le _); rwa [zero_nsmul, add_zero, add_zero, ← hg] at this)
  -- `y ≠ 0`
  have hy0 : y ≠ 0 := by
    intro hy
    obtain ⟨c, hc⟩ := hT
    have hc0 : c = 0 := by
      have := hTB hc; rw [hB, hy] at this; simpa using this
    have : γ = 0 := by
      have := hgen γ; rw [hy] at this; simpa using this
    exact hT0 (hc0 ▸ hc) this
  -- `J ≥ n + 1`
  have hJ1 : n + 1 ≤ U.index := by
    by_cases hg0 : γ = 0
    · have hyT : y ∈ T := by
        obtain ⟨c, hc⟩ := hT
        have := hTB hc; rw [hB] at this
        rcases Finset.mem_insert.1 this with rfl | h
        · exact absurd hg0 (hT0 hc)
        · rwa [Finset.mem_singleton.1 h] at hc
      by_contra hlt; push Not at hlt
      have hJ2 : 2 ≤ U.index := by
        rw [← hord]
        have := addOrderOf_pos y
        have : addOrderOf y ≠ 1 := fun h => hy0 (AddMonoid.addOrderOf_eq_one_iff.1 h)
        omega
      have := hmem y hyT y hyT (U.index - 2) (by omega)
      have e : y + y + (U.index - 2) • y = U.index • y := by
        rw [← two_nsmul, ← add_nsmul]; congr 1; omega
      rw [e, ← hord, addOrderOf_nsmul_eq_zero, ← hg0] at this
      exact hγ this
    · have := hidx ⊥ (by simpa using hg0)
      rw [AddSubgroup.index_bot, hJcard] at this; omega
  -- `2y ∉ B`, so `β_y ≥ d/2`
  have h2y : y + y ∉ B := by
    rw [hB]; intro h
    rcases Finset.mem_insert.1 h with h | h
    · have : addOrderOf y ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.2 (by rw [two_nsmul]; exact h)
      have := Nat.le_of_dvd (by norm_num) this; omega
    · have := Finset.mem_singleton.1 h; exact hy0 (by simpa using this)
  have hβ : d ≤ 2 * birth Ω d U y := by
    have := rows_e C y y (fun hact => h2y (mem_actSet.2 hact)); linarith
  -- `J f = φ_0 + φ_y`
  have hJf : (U.index : ℝ) * prefixMass Ω d = phi Ω d U 0 + phi Ω d U y := by
    rw [pm_eq_sum U, ← hBdef, hB, Finset.sum_pair (Ne.symm hy0)]
  have hφ0 : phi Ω d U 0 ≤ d / 2 := by
    by_cases hz : HalfFull Ω a d U 0
    · by_contra h; exact he0 ⟨hz, lt_of_not_ge h⟩
    · have := (rows_d C hσU 0 hz).1; linarith
  have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hJ1' : ((n : ℝ) + 1) ≤ U.index := by exact_mod_cast hJ1
  have hfJ : (U.index : ℝ) * d / (n + 3) < phi Ω d U 0 + phi Ω d U y := hJf ▸ hf
  -- `n = 6`: `γ ∈ {0, 4y}`
  have hcyc : IsAddCyclic (Q ⧸ U) := ⟨⟨y, hgen⟩⟩
  have h48 : n = 6 → γ = 0 ∨ γ = 4 • y := by
    intro h6
    have hJ8 := hJ6 h6
    let S := nsmulPre (⊥ : AddSubgroup (Q ⧸ U)) 2
    have hS : ∀ x, 4 • x ∈ S := fun x => by
      show 2 • (4 • x) ∈ (⊥ : AddSubgroup (Q ⧸ U))
      rw [← mul_nsmul', AddSubgroup.mem_bot]
      have : addOrderOf x ∣ 8 := by
        rw [← hJ8, ← hJcard]; exact addOrderOf_dvd_natCard x
      exact addOrderOf_dvd_iff_nsmul_eq_zero.1 this
    have hSi := Nat.le_of_dvd (by norm_num) (index_dvd_of_nsmul S 4 hS)
    have hγS : γ ∈ S := by
      by_contra h; have := hidx S h; omega
    have h2 : 2 • γ = 0 := hγS
    exact two_torsion_eight hgen (by rw [hJcard, hJ8]) h2
  by_cases hyh : HalfFull Ω a d U y
  · -- (B) `y` half-full
    have hyT := hhalf y hyh
    obtain ⟨m, hm, hmγ⟩ := Finset.mem_image.1 (mem_zmultiples_iff_mem_range_addOrderOf.1 (hgen γ))
    rw [hord, Finset.mem_range] at hm
    set l := if 2 ≤ m then m - 2 else m + U.index - 2 with hl
    have hlγ : γ = (2 + l) • y := by
      rw [← hmγ]
      by_cases h2 : 2 ≤ m
      · rw [hl, if_pos h2, show 2 + (m - 2) = m by omega]
      · rw [hl, if_neg h2, show 2 + (m + U.index - 2) = m + U.index by omega, add_nsmul, ← hord,
          addOrderOf_nsmul_eq_zero, add_zero]
    have hlJ : l + 1 ≤ U.index := by
      rw [hl]; split_ifs <;> omega
    have hlk : k + 1 ≤ l := by
      by_contra h; push Not at h
      apply hγ
      have := hmem y hyT y hyT l (by omega)
      rwa [← two_nsmul, ← add_nsmul, ← hlγ] at this
    have hl4 : 4 ≤ l := by omega
    set φ := phi Ω d U y
    set β := birth Ω d U y
    have hβφ : β ≤ d - φ := by have := (rows_a3 C y).2; linarith
    have hφlb : (U.index : ℝ) * d / (n + 3) - d / 2 < φ := by linarith
    have hφq : d / 4 < φ := by
      have : (U.index : ℝ) * d / (n + 3) ≥ 7 * d / 9 := by
        rw [ge_iff_le, le_div_iff₀ hn3]
        have : (6 : ℝ) ≤ n := by exact_mod_cast hn6
        nlinarith
      linarith
    -- the word bound, `δ → 0`
    have hword : 1 + a ≤ 6 * d + ((l : ℝ) - 4) * β - 4 * φ := by
      apply le_of_forall_pos_le_add
      intro ε hε
      set δ := min ((β + 2 * φ - d) / 2) (ε / 2)
      have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
      have hδ1 : δ ≤ (β + 2 * φ - d) / 2 := min_le_left _ _
      have hδ2 : δ ≤ ε / 2 := min_le_right _ _
      have := rank2_word C hσH hHU hyh (by omega : 2 ≤ l) hlγ (τ := 2 * d - β - 2 * φ + δ)
        (by linarith) (by linarith) (by linarith)
      have hl2 : ((l : ℝ) - 2) = ((l : ℝ) - 4) + 2 := by ring
      push_cast at this
      nlinarith
    have hl4' : (4 : ℝ) ≤ l := by exact_mod_cast hl4
    have hmain : 1 + a ≤ 2 * d + l * (d - φ) := by nlinarith
    have h1a : 1 < 1 + a := by linarith
    rcases Nat.lt_or_ge n 7 with h6 | h7
    · -- `n = 6`, `J = 8`, `γ = 0`, `l = 6`
      have h6' : n = 6 := by omega
      have hJ8 := hJ6 h6'
      have hγ0 : γ = 0 := by
        rcases h48 h6' with h | h
        · exact h
        · exfalso; apply hγ
          have := hmem y hyT y hyT 2 (by omega)
          rw [← two_nsmul, ← add_nsmul] at this
          rw [h]; exact this
      have hm0 : m = 0 := by
        by_contra hm0
        have : addOrderOf y ∣ m := addOrderOf_dvd_iff_nsmul_eq_zero.2 (by rw [hmγ, hγ0])
        have := Nat.le_of_dvd (by omega) this; omega
      have hl6 : l = 6 := by rw [hl, if_neg (by omega), hm0, hJ8]
      rw [hl6] at hmain
      have hJ8' : (U.index : ℝ) = 8 := by exact_mod_cast hJ8
      rw [hJ8'] at hφlb
      have : (n : ℝ) = 6 := by exact_mod_cast h6'
      rw [this] at hφlb hnd
      push_cast at hmain
      nlinarith
    · have hJ : U.index = n + 1 ∨ U.index = n + 2 := by omega
      have har := r2_arith h7 hJ hlJ
      have hφd : d - φ < d * (3 / 2 - U.index / ((n : ℝ) + 3)) := by
        have : (U.index : ℝ) * d / (n + 3) = d * (U.index / ((n : ℝ) + 3)) := by ring
        linarith
      have hlpos : (0 : ℝ) < l := by linarith
      have : 2 * d + l * (d - φ) < d * (2 + l * (3 / 2 - U.index / ((n : ℝ) + 3))) := by nlinarith
      nlinarith
  · -- (A) `y` not half-full
    have hφy := phi_nonhalf C hyh
    by_cases hz : HalfFull Ω a d U 0
    · have hγ0 : γ ≠ 0 := hT0 (hhalf 0 hz)
      have hJ2 : U.index = n + 2 := by
        have := hidx ⊥ (by simpa using hγ0)
        rw [AddSubgroup.index_bot, hJcard] at this; omega
      have hφy2 : phi Ω d U y ≤ d - a := by
        have := (rows_a3 C y).2; have := le_birth C y (H := U); linarith
      rcases Nat.lt_or_ge n 7 with h6 | h7
      · have h6' : n = 6 := by omega
        rcases h48 h6' with h | h
        · exact hγ0 h
        · apply hγ
          have := hmem 0 (hhalf 0 hz) 0 (hhalf 0 hz) 4 (by omega)
          rwa [add_zero, zero_add, ← h] at this
      · have hJ' : (U.index : ℝ) = n + 2 := by exact_mod_cast hJ2
        rw [hJ'] at hfJ
        have h7' : (7 : ℝ) ≤ n := by exact_mod_cast h7
        have : (n + 2 : ℝ) * d / (n + 3) ≥ 9 * d / 10 := by
          rw [ge_iff_le, div_le_div_iff₀ (by norm_num) hn3]; nlinarith
        linarith
    · have := (rows_d C hσU 0 hz).1
      have : (U.index : ℝ) * d / (n + 3) ≥ 3 * d / 4 + d / 100 := by
        rw [ge_iff_le, le_div_iff₀ hn3]
        have : (6 : ℝ) ≤ n := by exact_mod_cast hn6
        nlinarith
      linarith

end Shortcut.W8LOW.Low
