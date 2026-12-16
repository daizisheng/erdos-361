import Erdos361.Layered.Window.SmallIdxOrd
import Erdos361.Layered.Below.Model.ThirdLarge

/-! # P9 (part): ordinary 8.65 (`prop:cj-third-large`), `73/252 < d < 1/3`

The ordinary window input is turned into W8T's class-level hypotheses `Model.TH` (the `Q = 24` branch:
`IdxHyp _ 23 11 3`, no half-full avoiding index `< 24`) and closed by `Model.TH.false`.
Ordinary replacements of the model inputs of `RC.toTH`:
* `model_target_even` → `WindowInput.even` (radical target, cyclic group);
* `idx_allowed`, `primeidx` → `allowed_of_ppow`, `WindowInput.not_prime` (avoiding indices have a factor `p^e`,
  `e ≥ 2`, `p^e ≥ 5`);
* `hQ0_big` → `WindowInput.hQ0_24`: a minimal half-full avoiding index `< 24` is one of `8, 9, 16, 18`
  (prime-power factor), excluded by the ordinary 8.62 `WindowInput.smallidx`;
* `third_long_model` → class-level `Low.third_long` with the window budget;
* `hfam_of_unpaid` → `WindowInput.fam`. -/

set_option autoImplicit false

noncomputable section

open scoped Pointwise Classical
open Finset MeasureTheory Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.Low Shortcut.W8LOW.P8
  Shortcut.W8T.Model
namespace Shortcut.WIN

theorem sq_part {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) (h5 : 5 ≤ p ^ e) :
    (p = 2 ∧ 8 ∣ p ^ e) ∨ (2 < p ∧ p * p ∣ p ^ e) := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · left
    refine ⟨rfl, ?_⟩
    have : 3 ≤ e := by
      by_contra h
      interval_cases e <;> norm_num at h5
    exact (show 8 = 2 ^ 3 by norm_num) ▸ pow_dvd_pow 2 this
  · right
    refine ⟨by have := hp.two_le; rcases hodd with ⟨k, hk⟩; omega, ?_⟩
    rw [← pow_two]; exact pow_dvd_pow p he

theorem not_dvd_420 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) (h5 : 5 ≤ p ^ e) {I : ℕ} (hpI : p ^ e ∣ I)
    (h : I ∣ 420) : False := by
  rcases sq_part hp he h5 with ⟨rfl, h8⟩ | ⟨h2, hpp⟩
  · have := (h8.trans hpI).trans h; norm_num at this
  · have h' := (hpp.trans hpI).trans h
    have hle : p * p ≤ 420 := Nat.le_of_dvd (by norm_num) h'
    have : p ≤ 20 := by nlinarith
    interval_cases p <;> revert hp h2 h' <;> norm_num

/-- an index with a prime-power factor `p^e ≥ 5`, `e ≥ 2`, and `I ≥ h'+2` is allowed (any `L`) -/
theorem allowed_of_ppow {p e I L h' : ℕ} (hp : p.Prime) (he : 2 ≤ e) (h5 : 5 ≤ p ^ e) (hpI : p ^ e ∣ I)
    (hI : 0 < I) (hh : h' + 2 ≤ I) : allowedI I L h' = true := by
  have h8 : 8 ≤ I := (ppow_ge8 hp he h5).trans (Nat.le_of_dvd hI hpI)
  simp only [allowedI, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true]
  refine ⟨⟨⟨max_le (by omega) (by omega), fun h => not_dvd_420 hp he h5 hpI
      ((Nat.dvd_of_mod_eq_zero h).trans (by norm_num))⟩,
    Or.inr fun h => not_dvd_420 hp he h5 hpI (Nat.dvd_of_mod_eq_zero h)⟩, ?_⟩
  refine ⟨p, (mem_primes (by omega)).2 ⟨hp, (dvd_pow_self p (by omega)).trans hpI⟩, ?_⟩
  rcases sq_part hp he h5 with ⟨-, h8⟩ | ⟨h2, hpp⟩
  · exact Or.inr (Nat.mod_eq_zero_of_dvd (h8.trans hpI))
  · exact Or.inl (Or.inr ⟨h2, Nat.mod_eq_zero_of_dvd (hpp.trans hpI)⟩)

/-- the prime-power-divisible indices below `24` -/
theorem small_ppow {p e I : ℕ} (hp : p.Prime) (he : 2 ≤ e) (h5 : 5 ≤ p ^ e) (hpI : p ^ e ∣ I) (hI : 0 < I)
    (h24 : I < 24) : I = 8 ∨ I = 9 ∨ I = 16 ∨ I = 18 := by
  have hle : p ^ e ≤ I := Nat.le_of_dvd hI hpI
  rcases sq_part hp he h5 with ⟨rfl, h8⟩ | ⟨h2, hpp⟩
  · have := h8.trans hpI; omega
  · have h' := hpp.trans hpI
    have : p * p ≤ I := Nat.le_of_dvd hI h'
    have : p ≤ 4 := by nlinarith
    interval_cases p
    · have h9 : 9 ∣ I := h'; omega
    · norm_num at hp

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] [IsAddCyclic Q]

namespace WindowInput

variable {Ω : Q → Set ℝ} {ν σ : Q} {a d b : ℝ} {n : ℕ}

/-- a radical target in a finite cyclic group is a double -/
theorem even (W : WindowInput Ω ν σ a d b n) : ∃ μ : Q, ν = μ + μ := by
  by_cases h2 : 2 ∣ Fintype.card Q
  · obtain ⟨x, hx⟩ := W.rad 2 Nat.prime_two h2
    exact ⟨x, by rw [← hx, two_nsmul]⟩
  · refine ⟨((Fintype.card Q + 1) / 2) • ν, ?_⟩
    rw [← two_nsmul, ← mul_nsmul', show 2 * ((Fintype.card Q + 1) / 2) = Fintype.card Q + 1 by omega,
      add_nsmul, card_nsmul_eq_zero, zero_add, one_nsmul]

/-- no half-full avoiding subgroup `∋ σ` of index `< 24` (`n ≤ 6`) -/
theorem hQ0_24 (W : WindowInput Ω ν σ a d b n) (hn6 : n ≤ 6) (K : AddSubgroup Q) (hσK : σ ∈ K)
    (hνK : ν ∉ K) (h24 : K.index < 24) (k : Q ⧸ K) (hk : HalfFull Ω a d K k) : False := by
  let P : ℕ → Prop := fun m => ∃ H : AddSubgroup Q, σ ∈ H ∧ ν ∉ H ∧ (∃ y, HalfFull Ω a d H y) ∧ H.index = m
  have hP : ∃ m, P m := ⟨_, K, hσK, hνK, ⟨k, hk⟩, rfl⟩
  obtain ⟨H, h1, h2, ⟨y, hy⟩, h4⟩ := Nat.find_spec hP
  have hle : H.index ≤ K.index := h4 ▸ Nat.find_min' hP ⟨K, hσK, hνK, ⟨k, hk⟩, rfl⟩
  have hmin : ∀ K' : AddSubgroup Q, σ ∈ K' → ν ∉ K' → K'.index < H.index → ∀ k', ¬ HalfFull Ω a d K' k' := by
    intro K' k1 k2 hlt k' hk'
    have := Nat.find_min' hP ⟨K', k1, k2, ⟨k', hk'⟩, rfl⟩
    omega
  obtain ⟨p, e, hp, he, hpI, hn⟩ := W.ppow H h2
  have := W.n3
  have hI := small_ppow hp he (by omega) hpI (Nat.pos_of_ne_zero H.index_ne_zero_of_finite) (by omega)
  have hs := W.smallidx hn6 H h1 h2 y hy hmin
  omega

/-- **8.65 (`prop:cj-third-large`), ordinary**: no window input with `73/252 < d < 1/3`. -/
theorem third_false (W : WindowInput Ω ν σ a d b n) (hd1 : 73 / 252 < d) (hd2 : d < 1 / 3) : False := by
  have hd := W.d_pos
  have C := W.clock
  have ha := C.ha
  have hn3 : n = 3 := by
    have h1 := W.nd
    have h4 : (n : ℝ) < 4 := by nlinarith
    have : n < 4 := by exact_mod_cast h4
    have := W.n3
    omega
  obtain ⟨μ, hμ⟩ := W.even
  have hidx7 : ∀ J : AddSubgroup Q, σ ∈ J → ν ∉ J → 7 ≤ J.index :=
    fun J _ hJ => le_trans (by norm_num) (W.idx8 J hJ)
  have hb1 : 3 / 56 ≤ b := by
    have := env_ge_U7 (d := d) (by linarith)
    rw [min_eq_right (by linarith)] at this
    linarith [W.env]
  have hb2 : d - 1 / 4 ≤ b := (env_gap3 (by linarith) hd2.le).trans W.env
  have hlong := third_long C.adm ha C.root C.least hμ hidx7 C.had (by linarith) hd2 hb1 hb2 W.ex
  obtain ⟨hU, hrelax⟩ := third_norm hd ha ((env_third (by linarith) hd2.le).trans W.env) hb2
  have hX : IdxHyp Ω a d σ ν 23 11 3 :=
    { idx := fun H _ hνH => by
        obtain ⟨p, e, hp, he, hpI, hn⟩ := W.ppow H hνH
        have := W.idx H hνH
        exact allowed_of_ppow hp he (by omega) hpI (Nat.pos_of_ne_zero H.index_ne_zero_of_finite) (by omega)
      half := fun H hσH hνH hc y hy => by
        rcases hc with h | h
        · exact W.hQ0_24 (by omega) H hσH hνH (by omega) y hy
        · exact W.not_prime H hνH (isPrimeI_prime h)
      exc := fun H _ _ h => by simp [exception] at h }
  have T : TH Ω a d σ ν μ (b / (a * (12 / 67))) :=
    { adm := C.adm, ha := ha, hσ := C.root, least := C.least, hμ := hμ
      had := by linarith
      hd3 := by linarith
      hX := hX
      hmin := fun K hσK hνK hlt k hk => W.hQ0_24 (by omega) K hσK hνK hlt k hk
      hfam := W.fam
      hU := hU
      relax := hrelax
      big := by
        have e : 12 / 67 * (b / (a * (12 / 67))) = b / a := by field_simp
        rw [e]
        exact div_lt_div_of_pos_right W.ex ha }
  exact T.false

end WindowInput
end Shortcut.WIN
end
