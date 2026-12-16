import Erdos361.Layered.Low.Low.Rank3Both
import Erdos361.Layered.Low.Low.Rank2

/-! # W8LOW: the rank-three case of prop:cj-lowcut (class level)

`rank_three`: `B = {0,u,v}` generating the cyclic quotient `C = Q/U`, `(n,J)` in the rank-three survivor list,
`γ ∉ 2T + (n-2)B` with trivial stabiliser, `γ`-avoiding subgroups of index `≥ n+2`, `γ ≠ 0 ⇒ J = 16`, `|T| ≤ 2`
(`= 1` unless `(n,J) = (8,16)`), `e = 0`, `f > d/(n+3)` ⇒ contradiction (paper: "秩三"). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Pointwise Classical
open Finset MeasureTheory Set Erdos361.Final Erdos361.W0Contract

namespace Shortcut.W8LOW.Low

/-- the rank-three survivors `(n, J)` -/
def r3list : List (ℕ × ℕ) :=
  [(6, 12), (8, 14), (8, 15), (8, 16), (9, 16), (9, 17), (10, 18), (10, 19), (11, 20), (12, 22)]

theorem r3list_facts {n J : ℕ} (h : (n, J) ∈ r3list) :
    6 ≤ n ∧ 12 ≤ J ∧ 5 * (n + 3) ≤ 4 * J ∧ ((n, J) ≠ (8, 14) → 4 * (n + 3) ≤ 3 * J) ∧
      (J = 16 → 8 ≤ n) ∧ ((n, J) = (8, 16) → 16 * (n + 3) > 0) := by
  simp only [r3list, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ}

/-- the analytic core with one half-full non-zero class `u` -/
theorem rank3_one_core {d a φ0 φu φv βu βv J m : ℝ} (hd : 0 < d) (ha : 0 < a) (hm : 0 < m)
    (hφu : φu ≤ d - βu) (hφv : φv ≤ (d - βv) / 2 + a / 4) (hsum : d ≤ βu + βv) (hβa : a ≤ βu)
    (hβ3 : d ≤ 3 * βu) (hf : J * d / m < φ0 + φu + φv)
    (hcase : (φ0 ≤ d / 2 ∧ 17 * m ≤ 12 * J) ∨ (φ0 ≤ d / 2 - a / 4 ∧ (4 * m ≤ 3 * J ∨ (d ≤ 2 * βu ∧
      5 * m ≤ 4 * J)))) : False := by
  have hJd : J * d / m * m = J * d := by field_simp
  rcases hcase with ⟨h0, hJ⟩ | ⟨h0, hJ | ⟨hβ2, hJ⟩⟩
  · -- `Jf ≤ 17d/12`
    have h1 : φ0 + φu + φv ≤ 17 * d / 12 := by linarith
    have := mul_lt_mul_of_pos_right (hf.trans_le h1) hm
    nlinarith
  · have h1 : φ0 + φu + φv ≤ 4 * d / 3 := by linarith
    have := mul_lt_mul_of_pos_right (hf.trans_le h1) hm
    nlinarith
  · have h1 : φ0 + φu + φv ≤ 5 * d / 4 := by linarith
    have := mul_lt_mul_of_pos_right (hf.trans_le h1) hm
    nlinarith

theorem rank_three (C : Clock Ω ν σ a d) {U : AddSubgroup Q} (hσU : σ ∈ U) [IsAddCyclic (Q ⧸ U)]
    {n : ℕ} {u v : Q ⧸ U} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : u ≠ v) (hB : actSet Ω d U = {0, u, v})
    (hgen : AddSubgroup.closure ({0, u, v} : Set (Q ⧸ U)) = ⊤)
    (T : Finset (Q ⧸ U)) (hTB : T ⊆ actSet Ω d U) (hhalf : ∀ c, HalfFull Ω a d U c → c ∈ T)
    (hγ : (ν : Q ⧸ U) ∉ 2 • T + (n - 2) • actSet Ω d U)
    (hst : (2 • T + (n - 2) • actSet Ω d U).addStab = {0})
    (hidx : ∀ S : AddSubgroup (Q ⧸ U), (ν : Q ⧸ U) ∉ S → n + 2 ≤ S.index)
    (hlist : (n, U.index) ∈ r3list) (ht : 2 ≤ T.card → (n, U.index) = (8, 16)) (ht2 : T.card ≤ 2)
    (hγ16 : (ν : Q ⧸ U) ≠ 0 → U.index = 16)
    (he0 : ¬ (HalfFull Ω a d U 0 ∧ d / 2 < phi Ω d U 0))
    (hf : (U.index : ℝ) * d / (n + 3) < U.index * prefixMass Ω d) : False := by
  obtain ⟨hn6, hJ12, h45, h34, h16n, -⟩ := r3list_facts hlist
  have hd : 0 < d := C.ha.trans_le C.had
  have ha := C.ha
  set B := actSet Ω d U with hBdef
  set k := n - 2 with hk
  set γ : Q ⧸ U := (ν : Q ⧸ U)
  have h0B : (0 : Q ⧸ U) ∈ B := by rw [hB]; simp
  have huB : u ∈ B := by rw [hB]; simp
  have hvB : v ∈ B := by rw [hB]; simp
  have hJcard : Nat.card (Q ⧸ U) = U.index := (AddSubgroup.index_eq_card U).symm
  have hJx : ∀ x : Q ⧸ U, U.index • x = 0 := fun x => by rw [← hJcard]; exact card_nsmul_eq_zero'
  have hmem : ∀ c ∈ T, ∀ c' ∈ T, ∀ i j, i + j ≤ k → c + c' + (i • u + j • v) ∈ 2 • T + k • B :=
    fun c hc c' hc' i j hij => Finset.mem_add.2 ⟨c + c', by rw [two_nsmul]; exact Finset.mem_add.2 ⟨c, hc, c', hc', rfl⟩,
      _, nsmul_mem_triple h0B huB hvB k i j hij, rfl⟩
  -- `γ ≠ 0 ⇒ 2γ = 0`
  have hγ2 : γ ≠ 0 → 2 • γ = 0 := by
    intro hg
    have hJ := hγ16 hg
    let S := nsmulPre (⊥ : AddSubgroup (Q ⧸ U)) 2
    have hS : ∀ x, 8 • x ∈ S := fun x => by
      show 2 • (8 • x) ∈ (⊥ : AddSubgroup (Q ⧸ U))
      rw [← mul_nsmul', AddSubgroup.mem_bot, show 2 * 8 = U.index by omega]; exact hJx x
    have hSi := Nat.le_of_dvd (by norm_num) (index_dvd_of_nsmul S 8 hS)
    by_contra h
    have := hidx S h; have := h16n hJ; omega
  -- orders of elements of `T`
  have hwk : ∀ w ∈ B, w ≠ 0 → w ∈ k • B := by
    intro w hw hw0
    rw [hB] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h | h
    · exact absurd h hw0
    · have := nsmul_mem_triple h0B huB hvB k 1 0 (by omega); simpa [h] using this
    · have := nsmul_mem_triple h0B huB hvB k 0 1 (by omega); simpa [h] using this
  have hT23 : ∀ w ∈ T, w ≠ 0 → 2 • w ≠ 0 ∧ 3 • w ≠ 0 := by
    intro w hw hw0
    have hwkB := hwk w (hTB hw) hw0
    have hmw : ∀ x ∈ k • B, w + w + x ∈ 2 • T + k • B := fun x hx =>
      Finset.mem_add.2 ⟨w + w, by rw [two_nsmul]; exact Finset.mem_add.2 ⟨w, hw, w, hw, rfl⟩, x, hx, rfl⟩
    have e3 : w + w + w = 3 • w := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, succ_nsmul, two_nsmul]
    by_cases hg : γ = 0
    · constructor
      · intro h2; apply hγ; rw [hg]
        have := hmw 0 (by have := nsmul_mem_triple h0B huB hvB k 0 0 (by omega); simpa using this)
        rwa [add_zero, ← two_nsmul, h2] at this
      · intro h3; apply hγ; rw [hg]
        have := hmw w hwkB
        rwa [e3, h3] at this
    · have hJ := hγ16 hg
      have hg2 := hγ2 hg
      constructor
      · intro h2
        have hwγ := two_torsion_unique h2 hg2 hw0 hg
        apply hγ
        have := hmw w hwkB
        rwa [← two_nsmul, h2, zero_add, hwγ] at this
      · intro h3
        have h1 : addOrderOf w ∣ 3 := addOrderOf_dvd_iff_nsmul_eq_zero.2 h3
        have h2 : addOrderOf w ∣ 16 := by
          rw [← hJ, ← hJcard]; exact addOrderOf_dvd_natCard w
        have h := Nat.dvd_gcd h1 h2
        have e : Nat.gcd 3 16 = 1 := by norm_num
        rw [e, Nat.dvd_one] at h
        exact hw0 (AddMonoid.addOrderOf_eq_one_iff.1 h)
  -- (R3.1) `β_u + β_v ≥ d`
  have hsum : d ≤ birth Ω d U u + birth Ω d U v := by
    by_cases huvB : u + v ∈ B
    · rw [hB] at huvB
      simp only [Finset.mem_insert, Finset.mem_singleton] at huvB
      rcases huvB with h | h | h
      · have hv : v = -u := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact h
        have hvm : v ∈ AddSubgroup.zmultiples u := by
          rw [hv]; exact AddSubgroup.neg_mem _ (AddSubgroup.mem_zmultiples u)
        have hg := zmultiples_top_of_closure hvm hgen
        have hord : addOrderOf u = U.index := by rw [addOrderOf_eq_card_of_forall_mem_zmultiples hg, hJcard]
        have hsmall : ∀ m, 1 ≤ m → m ≤ 3 → m • u ≠ 0 := by
          intro m hm1 hm3 h
          have := Nat.le_of_dvd (by omega) (addOrderOf_dvd_iff_nsmul_eq_zero.2 h); omega
        have hnu : u + u ∉ B := by
          rw [hB]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => hsmall 2 (by norm_num) (by norm_num) (by rwa [two_nsmul]), fun h => hu0 (by simpa using h),
            fun h => hsmall 3 (by norm_num) (by norm_num) ?_⟩
          rw [show (3 : ℕ) = 2 + 1 by rfl, succ_nsmul, two_nsmul, h, hv, neg_add_cancel]
        have hnv : v + v ∉ B := by
          rw [hB]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => hsmall 2 (by norm_num) (by norm_num) ?_, fun h => hsmall 3 (by norm_num) (by norm_num) ?_,
            fun h => hv0 (by simpa using h)⟩
          · rw [two_nsmul]; rw [hv] at h; have := congrArg Neg.neg h; simpa [neg_add] using this
          · rw [hv] at h
            have : u + u + u = 0 := by
              rw [show u + u + u = u - (-u + -u) by abel, h, sub_self]
            rw [show (3 : ℕ) = 2 + 1 by rfl, succ_nsmul, two_nsmul]; exact this
        have h1 := rows_e C u u (fun hact => hnu (mem_actSet.2 hact))
        have h2 := rows_e C v v (fun hact => hnv (mem_actSet.2 hact))
        linarith
      · exact absurd (by simpa using h) hv0
      · exact absurd (by simpa using h) hu0
    · exact rows_e C u v (fun hact => huvB (mem_actSet.2 hact))
  -- the score
  have hJf : (U.index : ℝ) * prefixMass Ω d = phi Ω d U 0 + phi Ω d U u + phi Ω d U v := by
    rw [pm_eq_sum U, ← hBdef, hB, Finset.sum_insert (by simp [Ne.symm hu0, Ne.symm hv0]),
      Finset.sum_pair huv, add_assoc]
  have hφ0 : phi Ω d U 0 ≤ d / 2 := by
    by_cases hz : HalfFull Ω a d U 0
    · by_contra h; exact he0 ⟨hz, lt_of_not_ge h⟩
    · have := (rows_d C hσU 0 hz).1; linarith
  have hm : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hfJ : (U.index : ℝ) * d / (n + 3) < phi Ω d U 0 + phi Ω d U u + phi Ω d U v := hJf ▸ hf
  have h45' : 5 * ((n : ℝ) + 3) ≤ 4 * U.index := by exact_mod_cast h45
  -- the case of one half-full class
  have hone : ∀ p w : Q ⧸ U, p ≠ 0 → w ≠ 0 → p ≠ w → actSet Ω d U = {0, p, w} →
      d ≤ birth Ω d U p + birth Ω d U w →
      (U.index : ℝ) * d / (n + 3) < phi Ω d U 0 + phi Ω d U p + phi Ω d U w →
      HalfFull Ω a d U p → ¬ HalfFull Ω a d U w → False := by
    intro p w hp0 hw0 hpw hBp hs hf' hp hw
    have hpT := hhalf p hp
    obtain ⟨h2p, h3p⟩ := hT23 p hpT hp0
    have hβ3 := beta_third C hBp hp0 h2p h3p
    have hβa := le_birth C p (H := U)
    have hφp := (rows_a3 C p).2
    have hφw := phi_nonhalf C hw
    refine rank3_one_core hd ha hm hφp hφw hs hβa hβ3 hf' ?_
    by_cases hz : HalfFull Ω a d U 0
    · left
      have h0T := hhalf 0 hz
      have hc : 2 ≤ T.card := by
        have := Finset.card_le_card (show ({0, p} : Finset (Q ⧸ U)) ⊆ T by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with h | h <;> rw [h]; exacts [h0T, hpT])
        rwa [Finset.card_pair (Ne.symm hp0)] at this
      have h816 := ht hc
      simp only [Prod.mk.injEq] at h816
      refine ⟨hφ0, ?_⟩
      rw [h816.1, h816.2]; norm_num
    · right
      refine ⟨(rows_d C hσU 0 hz).1, ?_⟩
      by_cases h814 : (n, U.index) = (8, 14)
      · right
        simp only [Prod.mk.injEq] at h814
        refine ⟨?_, by rw [h814.1, h814.2]; norm_num⟩
        -- `γ = 0` and `2p ∉ B`
        have hg0 : γ = 0 := by
          by_contra hg; have := hγ16 hg; omega
        have hn2p : p + p ∉ B := by
          intro h2B
          rw [hBdef, hBp] at h2B
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2B
          rcases h2B with h | h | h
          · exact h2p (by rw [two_nsmul]; exact h)
          · exact hp0 (by simpa using h)
          · have hfin : ({0, p, w} : Finset (Q ⧸ U)) = {0, u, v} := hBp.symm.trans hB
            have hgen' : AddSubgroup.closure ({0, p, w} : Set (Q ⧸ U)) = ⊤ := by
              have : ({0, p, w} : Set (Q ⧸ U)) = ↑({0, p, w} : Finset (Q ⧸ U)) := by simp
              rw [this, hfin]; simpa using hgen
            have hwm : w ∈ AddSubgroup.zmultiples p := by
              rw [← h, ← two_nsmul]; exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples p) 2
            have hg := zmultiples_top_of_closure hwm hgen'
            have hord : addOrderOf p = 14 := by
              rw [addOrderOf_eq_card_of_forall_mem_zmultiples hg, hJcard, h814.2]
            apply hγ
            have h6w : 6 • w ∈ k • B := by
              rw [hk, h814.1]
              have hwB : w ∈ B := by rw [hBdef, hBp]; simp
              have := nsmul_mem_pair h0B hwB 6 6 le_rfl; exact this
            have hpp : p + p ∈ 2 • T := by rw [two_nsmul]; exact Finset.mem_add.2 ⟨p, hpT, p, hpT, rfl⟩
            have := Finset.mem_add.2 ⟨p + p, hpp, 6 • w, h6w, rfl⟩
            rw [← h, ← two_nsmul, ← mul_nsmul', ← add_nsmul, show 2 + 6 * 2 = 14 by rfl, ← hord,
              addOrderOf_nsmul_eq_zero] at this
            rwa [hg0]
        have := rows_e C p p (fun hact => hn2p (mem_actSet.2 hact))
        linarith
      · left
        have := h34 h814
        exact_mod_cast this
  by_cases hu : HalfFull Ω a d U u
  · by_cases hv : HalfFull Ω a d U v
    · -- both half-full: `(8,16)`, `T = {u,v}`
      have huT := hhalf u hu
      have hvT := hhalf v hv
      have hc : 2 ≤ T.card := by
        have := Finset.card_le_card (show ({u, v} : Finset (Q ⧸ U)) ⊆ T by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with h | h <;> rw [h]; exacts [huT, hvT])
        rwa [Finset.card_pair huv] at this
      have h816 := ht hc
      simp only [Prod.mk.injEq] at h816
      have hTe : T = {u, v} := by
        symm; apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with h | h <;> rw [h]; exacts [huT, hvT]
        · rw [Finset.card_pair huv]; exact ht2
      have hk6 : k = 6 := by rw [hk, h816.1]
      have hγ2' : 2 • γ = 0 := by
        by_cases hg : γ = 0
        · rw [hg, smul_zero]
        · exact hγ2 hg
      refine rank3_both hu0 hv0 huv (hT23 u huT hu0).1 (hT23 v hvT hv0).1
        (by rw [← Nat.card_eq_fintype_card, hJcard, h816.2]) hgen hγ2' ?_ ?_
      · rw [← hB, ← hTe, ← hk6]; exact hγ
      · rw [← hB, ← hTe, ← hk6]; exact hst
    · exact hone u v hu0 hv0 huv hB hsum hfJ hu hv
  · by_cases hv : HalfFull Ω a d U v
    · refine hone v u hv0 hu0 (Ne.symm huv) (hB.trans (by rw [Finset.pair_comm])) (by linarith) (by linarith) hv hu
    · -- neither half-full: `Jf ≤ 5d/4`
      have h1 := phi_nonhalf C hu
      have h2 := phi_nonhalf C hv
      have hb1 := le_birth C u (H := U)
      have hb2 := le_birth C v (H := U)
      have h3 : phi Ω d U u + phi Ω d U v ≤ 3 * d / 4 := by linarith
      have := mul_lt_mul_of_pos_right (hfJ.trans_le (by linarith : phi Ω d U 0 + phi Ω d U u + phi Ω d U v ≤ 5 * d / 4)) hm
      have e : (U.index : ℝ) * d / (n + 3) * (n + 3) = U.index * d := by field_simp
      nlinarith

end Shortcut.W8LOW.Low
