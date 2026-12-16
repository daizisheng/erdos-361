import Erdos361.Layered.Window.SmallIdxOrd
import Erdos361.Layered.Low.Low.ThreeQuotModel

/-! # P8 (part): ordinary 8.57 (`lem:cj-threequot`)

For `1/6 ≤ d ≤ 1/4` and no half-full avoiding index `< 24`, a quotient of order `24, 25, 27` has at most two half-full
classes.  Ordinary port of W8LOW `Low.threequot_core`/`threequot_model`: the class-level pieces (`hyp_rows`,
`avoidZ`, `halfZ_sub`, `sum_fZ`, `prefix_rank_F`, `normalize`) and the finite check `W8.w8_finite` are reused
unchanged; the model accessors are replaced:
* `c_dvd` → `WindowInput.dvd_lt` (avoiding indices are `≥ n+2 ≥ 6`);
* `gen_act` → `WindowInput.gen_act` (generation of `A(d)`, `WindowInput.gen`);
* `B_lower`, `gate_i`, `env_le_bound` → the window budget `b`. -/

set_option autoImplicit false

noncomputable section

open scoped Pointwise Classical
open Finset MeasureTheory Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.Low Shortcut.W8LOW.W8
namespace Shortcut.WIN

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] [IsAddCyclic Q]

namespace WindowInput

variable {Ω : Q → Set ℝ} {ν σ : Q} {a d b : ℝ} {n : ℕ}

/-- the target vanishes in every quotient of order `< n+2` -/
theorem dvd_lt (W : WindowInput Ω ν σ a d b n) (H : AddSubgroup Q) {N : ℕ} [NeZero N]
    (e : (Q ⧸ H) ≃+ ZMod N) (m : ℕ) (hm : m ∣ N) (hmn : m < n + 2) :
    m ∣ (e (ν : Q ⧸ H)).val := by
  by_contra hc
  have := W.idx (psi e m hm).ker (by
    rw [AddMonoidHom.mem_ker, psi_apply, ZMod.natCast_eq_zero_iff]; exact hc)
  rw [psi_index] at this
  omega

/-- every nontrivial quotient of `Z/N` is reached by an active class -/
theorem gen_act (W : WindowInput Ω ν σ a d b n) (H : AddSubgroup Q) {N : ℕ} [NeZero N]
    (e : (Q ⧸ H) ≃+ ZMod N) (g : ℕ) (hg1 : 1 < g) (hg : g ∣ N) :
    ∃ i ∈ actZ Ω d H e, ¬ g ∣ i.val := by
  by_contra hc
  push Not at hc
  set ψ := psi e g hg
  have h1 : ∀ x : Q, x ∈ ((At Ω d : Finset Q) : Set Q) → x ∈ ψ.ker := by
    intro x hx
    simp only [At, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
    obtain ⟨t, ht1, ht2⟩ := hx
    have hact : e (x : Q ⧸ H) ∈ actZ Ω d H e := by
      simp only [actZ, Finset.mem_filter, Finset.mem_univ, true_and, AddEquiv.symm_apply_apply]
      exact ⟨x, mem_lab.2 rfl, t, ht1, ht2.2⟩
    rw [AddMonoidHom.mem_ker, psi_apply, ZMod.natCast_eq_zero_iff]
    exact hc _ hact
  have hle := (AddSubgroup.closure_le _).2 h1
  rw [W.gen] at hle
  obtain ⟨z, hz⟩ := psi_surj e g hg 1
  rw [AddMonoidHom.mem_ker.mp (hle (AddSubgroup.mem_top z))] at hz
  have : ((1 : ℕ) : ZMod g) = 0 := by rw [Nat.cast_one]; exact hz.symm
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd one_pos this
  omega

theorem budget_lower (W : WindowInput Ω ν σ a d b n) {k : ℕ} (hk1 : 1 ≤ k) (h1 : 1 / ((k : ℝ) + 1) ≤ d)
    (h2 : d ≤ 1 / (k : ℝ)) :
    1 - (1 / d) / ((k : ℝ) + 1) ≤ b / d ∧ (1 / d) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ b / d := by
  have hd := W.d_pos
  have e1 := (env_ge_gap hk1 h1 h2).trans W.env
  have e2 := (env_ge_band k h1).trans W.env
  constructor
  · rw [le_div_iff₀ hd]
    have : (1 - 1 / d / ((k : ℝ) + 1)) * d = d - 1 / ((k : ℝ) + 1) := by field_simp
    linarith
  · rw [le_div_iff₀ hd]
    have : 1 / d / (((k : ℝ) + 1) * ((k : ℝ) + 2)) * d = 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      field_simp
    linarith

theorem threequot_core (W : WindowInput Ω ν σ a d b n) (hd1 : 1 / 6 ≤ d) (hd2 : d ≤ 1 / 4)
    (hQ0 : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → ∀ y, HalfFull Ω a d K y → 24 ≤ K.index)
    (H : AddSubgroup Q) (hσH : σ ∈ H) (hνH : ν ∉ H)
    {N : ℕ} [NeZero N] (hn : H.index = N) (e : (Q ⧸ H) ≃+ ZMod N) (c : ℕ)
    (hnc : (N = 24 ∧ c = 12) ∨ (N = 25 ∧ c = 5) ∨ (N = 27 ∧ c = 3) ∨ (N = 27 ∧ c = 9))
    (he : e (ν : Q ⧸ H) = c) :
    (Finset.univ.filter (HalfFull Ω a d H)).card ≤ 2 := by
  by_contra hc
  push Not at hc
  have hn3 : N = 24 ∨ N = 25 ∨ N = 27 := by omega
  have C := W.clock
  have ha := C.ha
  have hz := W.zero
  have hd := W.d_pos
  obtain ⟨k, hk, hk1, hk2⟩ : ∃ k : ℕ, (k = 4 ∨ k = 5) ∧ 1 / ((k : ℝ) + 1) ≤ d ∧ d ≤ 1 / (k : ℝ) := by
    rcases le_total (1 / 5 : ℝ) d with h | h
    · exact ⟨4, Or.inl rfl, by norm_num; linarith, by norm_num; linarith⟩
    · exact ⟨5, Or.inr rfl, by norm_num; linarith, by norm_num; linarith⟩
  have hk0 : (0 : ℝ) < k := by rcases hk with rfl | rfl <;> norm_num
  have hkd : (k : ℝ) * d ≤ 1 := by
    rw [le_div_iff₀ hk0] at hk2; linarith
  have hkh : (k : ℝ) ≤ 1 / d := by rw [le_div_iff₀ hd]; exact hkd
  have hkh1 : 1 / d ≤ (k : ℝ) + 1 := by
    rw [div_le_iff₀ hd]; rw [div_le_iff₀ (by positivity)] at hk1; linarith
  obtain ⟨g1, g2⟩ := W.budget_lower (by omega) hk1 hk2
  obtain ⟨b2, b6⟩ := budget_rows hk hkh hkh1 g1 g2
  have b3 : (k : ℝ) + 1 - 1 / d ≤ ((k : ℝ) + 1) * (b / d) := by
    have := mul_le_mul_of_nonneg_left g1 (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
    rw [mul_sub, mul_one, mul_div_cancel₀ _ (by positivity : (k : ℝ) + 1 ≠ 0)] at this
    exact this
  have b4 : 1 / d ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) * (b / d) := by
    have := mul_le_mul_of_nonneg_left g2 (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2))
    rw [mul_div_cancel₀ _ (by positivity : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≠ 0)] at this
    exact this
  have hB0 : 0 ≤ b / d := div_nonneg W.b0 hd.le
  have hn0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have b5 : 1 ≤ (N : ℝ) * (b / d) := by
    have gi := W.div H hνH
    rw [hn, div_le_iff₀ hn0] at gi
    rw [show (N : ℝ) * (b / d) = b * N / d by ring, le_div_iff₀ hd]
    linarith
  have HY := hyp_rows (e := e) C hz hσH (by rcases hk with rfl | rfl <;> norm_num) hkh hkh1 hB0 b2 b3 b4 b5 b6
  rw [he] at HY
  have hZ3 : 3 ≤ (halfZ Ω a d H e).card := by rw [halfZ_card]; omega
  have hgen : ∀ g : ℕ, 1 < g → g ∣ N → ∃ i ∈ actZ Ω d H e, ¬ g ∣ i.val :=
    fun g hg1 hg => W.gen_act H e g hg1 hg
  have hcard : 2 * N / (k + 3) ≤ (actZ Ω d H e).card := by
    have hpr := prefix_rank_F C.adm ha C.root C.least hd le_rfl (by linarith) hσH hνH 24
      (by norm_num) (fun K hσK hνK hKI y hy => by have := hQ0 K hσK hνK y hy; omega)
    have hS := W.ex
    have hm : max 0 (1 - 2 * a / d) ≤ 1 := max_le zero_le_one (by
      have : 0 ≤ 2 * a / d := by positivity
      linarith)
    have hBk : 1 / ((k : ℝ) + 3) ≤ b / d := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hFd : b / d < prefixMass Ω d / d := div_lt_div_of_pos_right hS hd
    have hcl : ((cls Ω d H).card : ℝ) ≤ (actZ Ω d H e).card := by
      exact_mod_cast cls_card_le_actZ e
    rw [hn] at hpr
    apply card_of_real hn3 hk
    have h5 : 2 / ((k : ℝ) + 3) - 1 / 24 < ((cls Ω d H).card : ℝ) / N := by
      have : 2 * prefixMass Ω d / d = 2 * (prefixMass Ω d / d) := by ring
      have h6 : max 0 (1 - 2 * a / d) / 24 ≤ 1 / 24 := by linarith
      have h7 : 2 / ((k : ℝ) + 3) = 2 * (1 / ((k : ℝ) + 3)) := by ring
      linarith
    rw [lt_div_iff₀ hn0] at h5
    nlinarith
  have havoid : ∀ z ∈ halfZ Ω a d H e, ∀ z' ∈ halfZ Ω a d H e, ∀ l : List (ZMod N),
      l.length + 2 = k → (∀ b ∈ l, b ∈ actZ Ω d H e) → z + z' + l.sum ≠ (c : ZMod N) := by
    have := avoidZ (e := e) C hσH hkd
    rwa [he] at this
  have hfin := w8_finite c hnc k hk _ _ (zero_mem_actZ C) (halfZ_sub C) hZ3 hgen hcard havoid HY
  rw [sum_fZ C, hn] at hfin
  rw [mul_div_assoc] at hfin
  have := le_of_mul_le_mul_left hfin hn0
  rw [div_le_div_iff_of_pos_right hd] at this
  linarith [W.ex]

/-- **8.57 (`lem:cj-threequot`), ordinary** -/
theorem threequot (W : WindowInput Ω ν σ a d b n) (hd1 : 1 / 6 ≤ d) (hd2 : d ≤ 1 / 4)
    (hQ0 : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → ∀ y, HalfFull Ω a d K y → 24 ≤ K.index)
    (H : AddSubgroup Q) (hσH : σ ∈ H) (hνH : ν ∉ H) (hn : H.index = 24 ∨ H.index = 25 ∨ H.index = 27) :
    (Finset.univ.filter (HalfFull Ω a d H)).card ≤ 2 := by
  obtain ⟨N, hN⟩ : ∃ N, H.index = N := ⟨_, rfl⟩
  haveI : NeZero N := ⟨by rw [← hN]; exact AddSubgroup.index_ne_zero_of_finite⟩
  obtain ⟨_, ⟨e0⟩⟩ := quot_coord H
  let e1 : (Q ⧸ H) ≃+ ZMod N := e0.trans (ZMod.ringEquivCongr hN).toAddEquiv
  rw [hN] at hn
  have h0 : e1 (ν : Q ⧸ H) ≠ 0 := by
    intro h
    rw [AddEquivClass.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff] at h
    exact hνH h
  have hn4 : 4 ≤ n := by
    by_contra h
    have h3 : n = 3 := by have := W.n3; omega
    have := W.nd'
    rw [h3] at this
    push_cast at this
    linarith
  obtain ⟨e, c, hnc, he⟩ := normalize hn e1 _ h0
    (fun h => W.dvd_lt H e1 3 h (by omega))
    (fun h => W.dvd_lt H e1 4 h (by omega))
    (fun h => W.dvd_lt H e1 5 h (by omega))
  exact W.threequot_core hd1 hd2 hQ0 H hσH hνH hN e c hnc he

end WindowInput
end Shortcut.WIN
end
