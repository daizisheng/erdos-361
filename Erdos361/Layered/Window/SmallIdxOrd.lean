import Erdos361.Layered.Window.Window
import Erdos361.Layered.Window.Ray.RankBase
import Erdos361.Layered.Below.Model.SmallIdx

/-! # P8 (part): ordinary 8.62 (`prop:cj-smallidx`) and the prime-power form of avoiding indices

* `WindowInput.ppow`: every subgroup avoiding the (radical) target has a prime-power factor `p^e` of its index with
  `e ≥ 2`, `p^e ≥ n+2` (`Ray.min_avoid` on the quotient); hence `idx8` (index `≥ 8`), `not_prime`.
* `WindowInput.dvd_small`: the target vanishes in every quotient of order `≤ 4`.
* `WindowInput.smallidx`: the ordinary port of W8T `Model.smallidx` (8.62): the minimal half-full index is not
  `8, 9, 16, 18`.  The class-level cores `smallidx_high`, `trows`, `smallidx_low`, `halfZ_inj` are reused unchanged;
  only the model accessors (`gate_i`, `env_le_bound`, `B_le_one`, `RC.dvd_small`, `RC.score_gt`) are replaced by
  the window input. -/

set_option autoImplicit false

noncomputable section

open scoped Pointwise Classical
open Finset MeasureTheory Erdos361.Final Erdos361.W0Contract Shortcut.W8LOW.Low Shortcut.W8T.Model
namespace Shortcut.WIN

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] [IsAddCyclic Q]

theorem quot_coord (H : AddSubgroup Q) :
    ∃ _ : NeZero H.index, Nonempty ((Q ⧸ H) ≃+ ZMod H.index) := by
  have hcyc : IsAddCyclic (Q ⧸ H) :=
    isAddCyclic_of_surjective (QuotientAddGroup.mk' H) (QuotientAddGroup.mk'_surjective H)
  exact ⟨⟨AddSubgroup.index_ne_zero_of_finite⟩, ⟨(zmodAddCyclicAddEquiv hcyc).symm⟩⟩

theorem ppow_ge8 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) (h5 : 5 ≤ p ^ e) : 8 ≤ p ^ e := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · by_contra h
    have : e < 3 := by
      by_contra h'
      exact h (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (not_lt.mp h')))
    interval_cases e <;> norm_num at h5
  · have h3 : 3 ≤ p := by have := hp.two_le; rcases hodd with ⟨k, hk⟩; omega
    calc 8 ≤ 3 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left h3 2
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he

namespace WindowInput

variable {Ω : Q → Set ℝ} {ν σ : Q} {a d b : ℝ} {n : ℕ}

/-- every avoiding index has a prime-power factor `p^e`, `e ≥ 2`, `p^e ≥ n+2` -/
theorem ppow (W : WindowInput Ω ν σ a d b n) (K : AddSubgroup Q) (hK : ν ∉ K) :
    ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ p ^ e ∣ K.index ∧ n + 2 ≤ p ^ e := by
  obtain ⟨_, ⟨e⟩⟩ := quot_coord K
  set I := K.index
  have hI : 0 < I := Nat.pos_of_ne_zero (NeZero.ne I)
  set g := (e (ν : Q ⧸ K)).val
  have hg0 : e (ν : Q ⧸ K) ≠ 0 := by
    intro h
    rw [AddEquivClass.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff] at h
    exact hK h
  have hg : ¬ I ∣ g := by
    intro h
    apply hg0
    rw [← ZMod.val_eq_zero]
    exact Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt _)
  have hrad : ∀ p, p.Prime → p ∣ I → p ∣ g := by
    intro p hp hpI
    have hpQ : p ∣ Fintype.card Q := by
      refine hpI.trans ?_
      have := K.card_mul_index
      rw [Nat.card_eq_fintype_card (α := Q)] at this
      exact ⟨Nat.card K, by rw [← this]; ring⟩
    obtain ⟨x, hx⟩ := W.rad p hp hpQ
    have : e (ν : Q ⧸ K) = p • e (x : Q ⧸ K) := by
      rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul, hx]
    simp only [g]
    rw [this, nsmul_eq_mul, ZMod.val_mul, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff hpI).2 (Dvd.dvd.mul_right ((Nat.dvd_mod_iff hpI).2 dvd_rfl) _)
  have hdiv : ∀ k, k ∣ I → ¬ k ∣ g → n + 2 ≤ k := by
    intro k hk hkg
    have := W.idx (psi e k hk).ker (by
      rw [AddMonoidHom.mem_ker, psi_apply, ZMod.natCast_eq_zero_iff]; exact hkg)
    rwa [psi_index] at this
  obtain ⟨p, e', hp, he, hpI, -, hn, -⟩ := Ray.min_avoid hI hg hrad hdiv
  exact ⟨p, e', hp, he, hpI, hn⟩

theorem idx8 [IsAddCyclic Q] (W : WindowInput Ω ν σ a d b n) (K : AddSubgroup Q) (hK : ν ∉ K) :
    8 ≤ K.index := by
  obtain ⟨p, e, hp, he, hpI, hn⟩ := W.ppow K hK
  have := W.n3
  exact (ppow_ge8 hp he (by omega)).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero K.index_ne_zero_of_finite) hpI)

theorem not_prime (W : WindowInput Ω ν σ a d b n) (K : AddSubgroup Q) (hK : ν ∉ K) :
    ¬ K.index.Prime := by
  intro hpr
  obtain ⟨p, e, hp, he, hpI, -⟩ := W.ppow K hK
  have h2 : p ^ 2 ∣ K.index := (pow_dvd_pow p he).trans hpI
  have := (Nat.prime_dvd_prime_iff_eq hp hpr).1 ((dvd_pow_self p (by norm_num)).trans h2)
  rw [← this] at h2
  have := Nat.le_of_dvd hp.pos h2
  have : p < p ^ 2 := by nlinarith [hp.two_le]
  omega

/-- the target vanishes in every quotient of order `≤ 4` -/
theorem dvd_small (W : WindowInput Ω ν σ a d b n) (H : AddSubgroup Q) {N : ℕ} [NeZero N]
    (e : (Q ⧸ H) ≃+ ZMod N) (m : ℕ) (hm : m ∣ N) (hm4 : m ≤ 4) :
    m ∣ (e (ν : Q ⧸ H)).val := by
  by_contra hc
  have := W.idx (psi e m hm).ker (by
    rw [AddMonoidHom.mem_ker, psi_apply, ZMod.natCast_eq_zero_iff]; exact hc)
  rw [psi_index] at this
  have := W.n3
  omega

/-- **8.62 (`prop:cj-smallidx`), ordinary**: the minimal half-full index is not `8, 9, 16, 18`. -/
theorem smallidx (W : WindowInput Ω ν σ a d b n) (hn6 : n ≤ 6) (H : AddSubgroup Q) (hσH : σ ∈ H)
    (hνH : ν ∉ H) (y : Q ⧸ H) (hy : HalfFull Ω a d H y)
    (hmin : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → K.index < H.index → ∀ k, ¬ HalfFull Ω a d K k) :
    H.index ≠ 8 ∧ H.index ≠ 9 ∧ H.index ≠ 16 ∧ H.index ≠ 18 := by
  by_contra hcon
  have hn4 : H.index = 8 ∨ H.index = 9 ∨ H.index = 16 ∨ H.index = 18 := by tauto
  have hd := W.d_pos
  have C := W.clock
  have hn8 : 8 ≤ H.index := by omega
  set m := n with hmdef
  have hm3 := W.n3
  have hmd := W.nd
  have hmd1 : 1 ≤ ((m : ℝ) + 1) * d := W.nd'.le
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hd1 : 1 / ((m : ℝ) + 1) ≤ d := by rw [div_le_iff₀ (by positivity)]; linarith
  have hd2 : d ≤ 1 / (m : ℝ) := by rw [le_div_iff₀ hm0]; linarith
  have hd3 := W.d_le_third
  obtain ⟨hE1, hE2, hE3⟩ := W.envs
  have hidx7 : ∀ K : AddSubgroup Q, σ ∈ K → ν ∉ K → 7 ≤ K.index :=
    fun K _ hK => le_trans (by norm_num) (W.idx8 K hK)
  have hHb : d ≤ H.index * b := by
    have := W.div H hνH
    rw [div_le_iff₀ (by exact_mod_cast (show 0 < H.index by omega))] at this
    linarith
  rcases le_total d (2 * a) with hx | hx
  · have h := smallidx_high C hx hy hn8 hmin hidx7 hm3 hn6 hmd hmd1 (b := b) hHb hE2 hE3
    linarith [W.ex]
  · obtain ⟨N, hN⟩ : ∃ N, H.index = N := ⟨_, rfl⟩
    rw [hN] at hn4
    haveI : NeZero N := ⟨by rw [← hN]; exact H.index_ne_zero_of_finite⟩
    obtain ⟨_, ⟨e1⟩⟩ := quot_coord H
    let e0 : (Q ⧸ H) ≃+ ZMod N := e1.trans (ZMod.ringEquivCongr hN).toAddEquiv
    have hc0 : e0 (ν : Q ⧸ H) ≠ 0 := by
      intro h
      rw [AddEquivClass.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff] at h
      exact hνH h
    obtain ⟨e, c, hnc, hc⟩ := normalize4 hn4 e0 _ hc0
      (fun h => W.dvd_small H e0 2 h (by norm_num)) (fun h => W.dvd_small H e0 3 h (by norm_num))
      (fun h => W.dvd_small H e0 4 h (by norm_num))
    obtain ⟨K, L, T⟩ := trows C W.zero hσH hd3 e
    rw [hc] at T
    have hZ : (halfZ Ω a d H e).Nonempty := ⟨e y, by simpa [halfZ] using hy⟩
    set B := b / d with hBdef
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hm2 : (0 : ℝ) < ((m : ℝ) + 1) * (m + 2) := by positivity
    have r1 : (m : ℝ) + 1 - 1 / d ≤ (m + 1) * B := by
      rw [hBdef, mul_div_assoc', le_div_iff₀ hd, sub_mul, one_div, inv_mul_cancel₀ hd.ne']
      have := mul_le_mul_of_nonneg_left hE2 hm1.le
      rw [mul_sub, mul_one_div_cancel hm1.ne'] at this
      linarith
    have r2 : 1 / d ≤ ((m : ℝ) + 1) * (m + 2) * B := by
      rw [hBdef, mul_div_assoc', div_le_div_iff₀ hd hd, one_mul]
      have := mul_le_mul_of_nonneg_left hE3 hm2.le
      rw [mul_one_div_cancel hm2.ne'] at this
      nlinarith
    have r3 : m = 3 → 14 ≤ 79 * B ∧ 28 - 1 / d ≤ 138 * B := by
      intro h3
      rw [h3] at hd1
      have h := env_small3 (d := d) (by norm_num at hd1 ⊢; linarith) hd3
      constructor
      · rw [hBdef, mul_div_assoc', le_div_iff₀ hd]; linarith [W.env]
      · rw [hBdef, mul_div_assoc', le_div_iff₀ hd, sub_mul, one_div, inv_mul_cancel₀ hd.ne']
        linarith [W.env]
    have hB1 : B ≤ 1 := by
      rw [hBdef, div_le_one hd]
      have := W.fmax
      have h1 : d / ((n : ℝ) + 1) ≤ d := div_le_self hd.le (by linarith)
      linarith [W.ex]
    have hBn : 1 ≤ (N : ℝ) * B := by
      have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
      rw [hBdef, mul_div_assoc', le_div_iff₀ hd, one_mul]
      rw [← hN]; linarith
    have hS := smallidx_low hnc hm3 hn6 T hZ ?_ (by rw [div_le_div_iff₀ hd (by norm_num)]; linarith)
      (by rw [le_div_iff₀ hd]; exact hmd) (by rw [div_le_iff₀ hd]; exact hmd1)
      (div_nonneg W.b0 hd.le) hB1 hBn
      (fun h => (r3 h).1) (fun h => by rw [h] at r1; push_cast at r1; linarith) (fun h => (r3 h).2)
      (fun _ => r2) (fun _ => r1)
    · have hI : (0 : ℝ) < H.index := by exact_mod_cast (show 0 < H.index by omega)
      have : (N : ℝ) * B < H.index * prefixMass Ω d / d := by
        rw [hBdef, ← hN, mul_div_assoc]
        exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right W.ex hd) hI
      linarith
    · intro hn' hc8 z hz z' hz' h
      have hnm : N = 2 * (N / 2) := by omega
      refine halfZ_inj C hσH hN hnm e ?_ (fun K hσK hνK hK k => hmin K hσK hνK (by omega) k) hz hz' h
      rw [hc]
      simp only [Prod.mk.injEq] at hnc
      rcases hnc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · omega
      · decide
      · omega
      · decide

end WindowInput
end Shortcut.WIN
end
