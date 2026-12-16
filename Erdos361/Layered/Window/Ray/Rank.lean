import Erdos361.Layered.Window.Ray.RankBase
import Erdos361.Layered.Window.MixedRayArithmetic

/-! # WIN ray-price lemma: exclusion of the ranks (§2 "排除各秩")

`Setup.classify`: under `Setup`, `∑ a ≤ m B`. -/

set_option autoImplicit false
open scoped Pointwise
namespace Shortcut.WIN.Ray
open Finset

theorem rank4_arith (n r m k : ℕ) (hn : 6 ≤ n) (hr : 4 ≤ r) (hlow : n * (r - 1) + 2 ≤ m)
    (hhigh : 2 * m < (r + 1) * (n + 3))
    (hk : k = 4 ∨ k = 8 ∨ k = 9 ∨ k = 16 ∨ k = 25 ∨ k = 27 ∨ k = 32)
    (hkm : k ∣ m) (hkn : n + 2 ≤ k) :
    (n = 8 ∧ r = 4 ∧ m = 27 ∧ k = 27) ∨ (n = 10 ∧ r = 4 ∧ m = 32) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 4 := ⟨r - 4, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 6 := ⟨n - 6, by omega⟩
  have e1 : (n' + 6) * (r' + 4 - 1) = (n' + 6) * (r' + 3) := by congr 1
  rw [e1] at hlow
  have hb : (n' + 3) * (r' + 1) < 8 := by nlinarith
  have hn' : n' ≤ 4 := by nlinarith
  have hr' : r' ≤ 1 := by nlinarith
  interval_cases n' <;> interval_cases r' <;> rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem pp_small {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) (hle : p ^ e ≤ 39) :
    p ^ e = 4 ∨ p ^ e = 8 ∨ p ^ e = 9 ∨ p ^ e = 16 ∨ p ^ e = 25 ∨ p ^ e = 27 ∨ p ^ e = 32 := by
  have h2 := hp.two_le
  have hp6 : p ≤ 6 := by
    have : p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
    nlinarith
  have he5 : e ≤ 5 := by
    have : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left h2 e
    by_contra hc
    have : 2 ^ 6 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases p <;> interval_cases e <;> revert hp hle <;> norm_num

theorem pe1_ge3 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) (h8 : 8 ≤ p ^ e) : 3 ≤ p ^ (e - 1) := by
  by_contra hc
  have h1 : p ≤ p ^ (e - 1) := Nat.le_self_pow (by omega) p
  have hp2 : p = 2 := by have := hp.two_le; omega
  subst hp2
  have : e - 1 ≤ 1 := by
    by_contra h
    have : 2 ^ 2 ≤ 2 ^ (e - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have : e = 2 := by omega
  subst this; norm_num at h8

namespace Setup
variable {m n : ℕ} [NeZero m] {h B : ℝ} {γ : ZMod m} {A : Finset (ZMod m)} {a : ZMod m → ℝ}

/-- For ranks two and three the quotient order is a prime power and `γ` has order `p`. -/
theorem prime_pow (S : Setup m n h B γ A a) (hr : A.card ≤ 3) :
    ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ m = p ^ e ∧ p ^ (e - 1) ∣ γ.val ∧ n + 2 ≤ m := by
  obtain ⟨p, e, hp, he, hdvd, hnd, hn2, hmin⟩ := min_avoid (NeZero.pos m) S.not_dvd S.rad
    (fun k hk hnk => (S.div k hk hnk).1)
  have hB := (S.div _ hdvd hnd).2
  have hk0 : (0 : ℝ) < (p ^ e : ℕ) := by exact_mod_cast pow_pos hp.pos e
  rw [div_le_iff₀ hk0] at hB
  have hhigh := S.high
  have hr' : ((A.card : ℝ)) ≤ 3 := by exact_mod_cast hr
  have hlt : m < 2 * p ^ e := by
    have : (m : ℝ) < 2 * (p ^ e : ℕ) := by
      have hm0 : (0 : ℝ) ≤ m := by positivity
      nlinarith
    exact_mod_cast this
  obtain ⟨j, hj⟩ := hdvd
  have hj1 : j = 1 := by
    have hj0 : j ≠ 0 := by intro h0; rw [h0, mul_zero] at hj; exact NeZero.ne m hj
    rcases Nat.lt_or_ge j 2 with h | h
    · omega
    · have : p ^ e * 2 ≤ p ^ e * j := Nat.mul_le_mul_left _ h
      omega
  rw [hj1, mul_one] at hj
  refine ⟨p, e, hp, he, hj, hmin _ ?_ ?_, hj ▸ hn2⟩
  · rw [hj]; exact pow_dvd_pow p (by omega)
  · exact Nat.pow_lt_pow_right hp.one_lt (by omega)

end Setup

namespace SetupPP
variable {p e n : ℕ} [NeZero (p ^ e)] {h B : ℝ} {γ : ZMod (p ^ e)} {A : Finset (ZMod (p ^ e))}
  {a : ZMod (p ^ e) → ℝ}

/-- Steps to the target from a nonzero class, in `ZMod (p^e)` with `γ` of order `p`. -/
theorem hit (hp : p.Prime) (he : 2 ≤ e) (hγ : γ ≠ 0) (hγp : p ^ (e - 1) ∣ γ.val)
    {z : ZMod (p ^ e)} (hz : z ≠ 0) :
    ∃ t : ℕ, 1 ≤ t ∧ t • z = γ ∧ t ≤ (p - 1) * p ^ (e - 1) ∧
      (p ∣ z.val → t ≤ (p - 1) * p ^ (e - 2)) := by
  obtain ⟨t, o, ht1, ht, ho, hpo, hto, hzo⟩ := hit_target hp (by omega) z γ hz hγ hγp
  refine ⟨t, ht1, ht, hto.trans (Nat.mul_le_mul_left _ ?_), fun hzp => hto.trans
    (Nat.mul_le_mul_left _ ?_)⟩
  · calc o / p ≤ p ^ e / p := Nat.div_le_div_right (Nat.le_of_dvd (pow_pos hp.pos e) ho)
      _ = p ^ (e - 1) := by
          rw [show p ^ e = p ^ (e - 1) * p by rw [← pow_succ, show e - 1 + 1 = e by omega],
            Nat.mul_div_cancel _ hp.pos]
  · calc o / p ≤ p ^ (e - 1) / p :=
          Nat.div_le_div_right (Nat.le_of_dvd (pow_pos hp.pos _) (hzo hzp))
      _ = p ^ (e - 2) := by
          rw [show p ^ (e - 1) = p ^ (e - 2) * p by rw [← pow_succ, show e - 2 + 1 = e - 1 by omega],
            Nat.mul_div_cancel _ hp.pos]

theorem other (S : Setup (p ^ e) n h B γ A a) (hp : p.Prime) (he : 2 ≤ e)
    (hγp : p ^ (e - 1) ∣ γ.val) {z : ZMod (p ^ e)} (hz : z ∈ A.erase 0) :
    ∃ t : ℕ, n + 1 ≤ t ∧ t ≤ (p - 1) * p ^ (e - 1) ∧ a z ≤ max (1 / 2) (1 - h / t) := by
  obtain ⟨t, ht1, ht, htle, -⟩ := hit hp he S.γ0 hγp (Finset.ne_of_mem_erase hz)
  have hn := S.steps (Finset.mem_of_mem_erase hz) ht
  exact ⟨t, hn, htle, S.H4 z t (by have := S.n6; omega) ht⟩

/-- In ranks two and three, `(p-1) p^(e-1) ≤ p^e - 3` as reals. -/
theorem tbound (hp : p.Prime) (he : 2 ≤ e) (h8 : 8 ≤ p ^ e) {t : ℕ}
    (ht : t ≤ (p - 1) * p ^ (e - 1)) : (t : ℝ) ≤ ((p ^ e : ℕ) : ℝ) - 3 := by
  have h3 := pe1_ge3 hp he h8
  have hpe : p ^ e = p * p ^ (e - 1) := by rw [← pow_succ', show e - 1 + 1 = e by omega]
  have : t + 3 ≤ p ^ e := by
    rw [hpe]
    have : (p - 1) * p ^ (e - 1) + p ^ (e - 1) = p * p ^ (e - 1) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_lt.le]
    omega
  have : ((t + 3 : ℕ) : ℝ) ≤ ((p ^ e : ℕ) : ℝ) := by exact_mod_cast this
  push_cast at this ⊢; linarith

theorem rank2 (S : Setup (p ^ e) n h B γ A a) (hp : p.Prime) (he : 2 ≤ e)
    (hγp : p ^ (e - 1) ∣ γ.val) (hn2 : n + 2 ≤ p ^ e) (hr : A.card = 2) :
    ∑ z, a z ≤ ((p ^ e : ℕ) : ℝ) * B := by
  have hc1 : (A.erase 0).card = 1 := by rw [Finset.card_erase_of_mem S.zero, hr]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc1
  have hzA : z ∈ A.erase 0 := by rw [hz]; exact Finset.mem_singleton_self z
  obtain ⟨t, ht1, ht, htle, -⟩ := hit hp he S.γ0 hγp (Finset.ne_of_mem_erase hzA)
  have hL : (List.replicate t z).sum = γ := by rw [List.sum_replicate, ht]
  obtain ⟨z', hz', hb⟩ := S.H5 (List.replicate t z) (by
      intro h0; rw [List.replicate_eq_nil_iff] at h0; omega)
    (fun y hy => by rw [(List.mem_replicate.mp hy).2]; exact Finset.mem_of_mem_erase hzA) hL
  rw [(List.mem_replicate.mp hz').2, List.length_replicate] at hb
  have h6 := S.n6
  have h8 : 8 ≤ p ^ e := by omega
  have htm := tbound hp he h8 htle
  set M : ℝ := ((p ^ e : ℕ) : ℝ)
  have hnM : (n : ℝ) + 2 ≤ M := by simp only [M]; exact_mod_cast hn2
  have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast h6
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht1
  have hdiv : h / (M - 3) ≤ h / t := div_le_div_of_nonneg_left S.h0 ht0 htm
  have hmax : max 0 (1 - h / t) ≤ max 0 (1 - h / (M - 3)) :=
    max_le_max (le_refl _) (by linarith)
  have hB1 := S.B1; have hB2 := S.B2; have hh := S.hh
  have hn3 : (0 : ℝ) < n + 3 := by linarith
  have hn1 : (0 : ℝ) < n + 1 := by linarith
  rw [div_le_iff₀ hn3] at hB1
  have hl : (n : ℝ) + 1 ≤ (n + 1) * B + h := by
    have := hB2; rw [sub_le_iff_le_add] at this
    have h2 : 1 ≤ B + h / (n + 1) := by linarith
    have : (n + 1) * 1 ≤ (n + 1) * (B + h / (n + 1)) := mul_le_mul_of_nonneg_left h2 hn1.le
    rw [mul_add, mul_div_cancel₀ _ hn1.ne'] at this; linarith
  have key := Shortcut.WIN.MixedRay.rank_two (m := M) (n := (n : ℝ)) (h := h) (B := B) hn6 hnM
    (by simpa [M] using Shortcut.WIN.MixedRay.adjacent (p ^ e) n) S.Bm (by linarith) hl
  rw [S.sum_eq]
  have hsp := S.split hzA (M := 0) (fun y hy hyz => by
    exfalso; rw [hz] at hy; exact hyz (Finset.mem_singleton.mp hy))
  rw [hr] at hsp; norm_num at hsp
  linarith

/-- `T • A` is everything, when Kneser with trivial stabiliser already gives `m` points. -/
theorem fill_or_kneser (hp : p.Prime) (he : 1 ≤ e) {A : Finset (ZMod (p ^ e))}
    (h0 : (0 : ZMod (p ^ e)) ∈ A) {z : ZMod (p ^ e)} (hzA : z ∈ A) (hz : ¬ p ∣ z.val) {T : ℕ}
    (hT : p ^ (e - 1) ≤ T + 1) (hK : p ^ e + T ≤ T * A.card + 1) : T • A = Finset.univ := by
  by_cases hst : (T • A).addStab = 0
  · have hk := kneser_nsmul ⟨0, h0⟩ T hst
    apply Finset.eq_univ_of_card
    have hle := Finset.card_le_univ (T • A)
    rw [ZMod.card] at hle ⊢
    omega
  · exact fill hp he h0 hzA hz hT hst

theorem gen_exists (S : Setup (p ^ e) n h B γ A a) (hp : p.Prime) (he : 2 ≤ e)
    (hγp : p ^ (e - 1) ∣ γ.val) (hsmall : (p - 1) * p ^ (e - 2) ≤ n)
    {z : ZMod (p ^ e)} (hz : z ∈ A.erase 0) : ¬ p ∣ z.val := by
  intro hzp
  obtain ⟨t, -, ht, -, ht2⟩ := hit hp he S.γ0 hγp (Finset.ne_of_mem_erase hz)
  have := S.steps (Finset.mem_of_mem_erase hz) ht
  have := ht2 hzp
  omega

theorem rank3_small_arith {n p Q : ℕ} (hp : 2 ≤ p) (hn : 6 ≤ n) (hm : p * p * Q ≤ 2 * n + 5) :
    (p - 1) * Q ≤ n := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  nlinarith

theorem rank3_large_num {n M h B T : ℝ} (hn : 9 ≤ n) (hM : 2 * n + 2 ≤ M) (hh : n ≤ h)
    (hB : 1 / (n + 3) ≤ B) (hT0 : 0 < T) (hT : 2 * T ≤ M) {x : ℝ}
    (hx : x ≤ 1 + max 0 (1 - h / T) + (n + 2) / (2 * n + 2)) : x ≤ M * B := by
  have hn3 : 0 < n + 3 := by linarith
  have hM0 : 0 < M := by linarith
  have h1 : max 0 (1 - h / T) ≤ 1 - 2 * n / M := by
    apply max_le
    · rw [sub_nonneg, div_le_one hM0]; linarith
    · have : 2 * n / M ≤ h / T := by
        rw [div_le_div_iff₀ hM0 hT0]; nlinarith
      linarith
  have h2 := Shortcut.WIN.MixedRay.rank_three hn hM
  have h3 : M / (n + 3) ≤ M * B := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hB hM0.le
  linarith

theorem rank3_16_num {n h B : ℝ} (hn : n = 6 ∨ n = 7) (hh : n ≤ h)
    (hB1 : 1 / (n + 3) ≤ B) (hB2 : 1 - h / (n + 1) ≤ B) {x : ℝ}
    (hx : x ≤ 1 + max 0 (1 - h / 8) + 1 / 2) : x ≤ 16 * B := by
  rcases hn with rfl | rfl
  · norm_num at hB1
    have : max 0 (1 - h / 8) ≤ 1 / 4 := max_le (by norm_num) (by linarith)
    linarith
  · norm_num at hB1 hB2
    rcases le_total (1 - h / 8) 0 with h0 | h0
    · rw [max_eq_left h0] at hx; linarith
    · rw [max_eq_right h0] at hx
      have : (1 : ℝ) - h / 8 = 1 - h * (1 / 8) := by ring
      by_cases hc : 1 / 10 ≤ 1 - h / 8
      · nlinarith
      · linarith

theorem rank3 (S : Setup (p ^ e) n h B γ A a) (hp : p.Prime) (he : 2 ≤ e)
    (hγp : p ^ (e - 1) ∣ γ.val) (hr : A.card = 3) :
    ∑ z, a z ≤ ((p ^ e : ℕ) : ℝ) * B := by
  have h6 := S.n6
  have hlow := S.low
  have hhigh := S.high'
  rw [hr] at hlow hhigh
  have hm1 : 2 * n + 2 ≤ p ^ e := by omega
  have hm2 : p ^ e ≤ 2 * n + 5 := by omega
  have hp2 := hp.two_le
  have hpe2 : p ^ e = p * p * p ^ (e - 2) := by
    rw [mul_assoc, ← pow_succ', ← pow_succ', show e - 2 + 1 + 1 = e by omega]
  have hsmall : (p - 1) * p ^ (e - 2) ≤ n := rank3_small_arith hp2 h6 (hpe2 ▸ hm2)
  have hc2 : (A.erase 0).card = 2 := by rw [Finset.card_erase_of_mem S.zero, hr]
  obtain ⟨z1, hz1⟩ : (A.erase 0).Nonempty := by rw [← Finset.card_pos, hc2]; norm_num
  set T := p ^ e / 2 with hT
  have hpe1 : p ^ e = p * p ^ (e - 1) := by rw [← pow_succ', show e - 1 + 1 = e by omega]
  have hTp : p ^ (e - 1) ≤ T + 1 := by
    have : p ^ (e - 1) * 2 ≤ p ^ e := by rw [hpe1, mul_comm]; exact Nat.mul_le_mul_right _ hp2
    have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mpr this
    omega
  have hfill : T • A = Finset.univ := fill_or_kneser hp (by omega) S.zero
    (Finset.mem_of_mem_erase hz1) (gen_exists S hp he hγp hsmall hz1) hTp (by rw [hr]; omega)
  have hT1 : 1 ≤ T := by omega
  obtain ⟨zs, hzs, hb⟩ := S.word hT1 (by rw [hfill]; exact Finset.mem_univ γ)
  have hh := S.hh
  have h8 : 8 ≤ p ^ e := by omega
  rw [S.sum_eq]
  have hn6 : (6 : ℝ) ≤ n := by exact_mod_cast h6
  by_cases hn9 : 9 ≤ n
  · have hsp := S.split hzs (M := ((n : ℝ) + 2) / (2 * n + 2)) (fun z hz hzz => by
      obtain ⟨t, ht1, ht2, hz⟩ := other S hp he hγp hz
      refine hz.trans (max_le ?_ ?_)
      · rw [le_div_iff₀ (by positivity)]; linarith
      · have htm := tbound hp he h8 ht2
        have hmr : ((p ^ e : ℕ) : ℝ) ≤ 2 * n + 5 := by exact_mod_cast hm2
        have ht0 : (0 : ℝ) < t := by have : 1 ≤ t := by omega
                                     exact_mod_cast this
        have : (n : ℝ) / (2 * n + 2) ≤ h / t := by
          rw [div_le_div_iff₀ (by positivity) ht0]; nlinarith
        have e2 : ((n : ℝ) + 2) / (2 * n + 2) = 1 - n / (2 * n + 2) := by
          field_simp; ring
        rw [e2]; linarith)
    rw [hr] at hsp; norm_num at hsp
    have hT0 : (0 : ℝ) < T := by exact_mod_cast hT1
    have h2T : 2 * (T : ℝ) ≤ ((p ^ e : ℕ) : ℝ) := by
      have : 2 * T ≤ p ^ e := Nat.mul_div_le (p ^ e) 2
      exact_mod_cast this
    exact rank3_large_num (by exact_mod_cast hn9) (by exact_mod_cast hm1) hh S.B1 hT0 h2T
      (by linarith)
  · have h16 : p ^ e = 16 := by
      rcases pp_small hp he (by omega) with h | h | h | h | h | h | h <;> omega
    have hp2' : p = 2 := by
      have : p ∣ 2 ^ 4 := by rw [show (2 : ℕ) ^ 4 = 16 by norm_num, ← h16]; exact dvd_pow_self p (by omega)
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this)
    subst hp2'
    have he4 : e = 4 := Nat.pow_right_injective le_rfl (h16.trans (by norm_num))
    subst he4
    have hT8 : T = 8 := by rw [hT]; norm_num
    rw [hT8] at hb
    have hn67 : (n : ℝ) = 6 ∨ (n : ℝ) = 7 := by
      have : n = 6 ∨ n = 7 := by omega
      rcases this with h | h <;> simp [h]
    have hsp := S.split hzs (M := 1 / 2) (fun z hz hzz => by
      obtain ⟨t, ht1, ht2, hz⟩ := other S hp he hγp hz
      refine hz.trans (max_le le_rfl ?_)
      have ht8 : (t : ℝ) ≤ 8 := by norm_num at ht2; exact_mod_cast ht2
      have ht0 : (0 : ℝ) < t := by have : 1 ≤ t := by omega
                                   exact_mod_cast this
      have : (6 : ℝ) / 8 ≤ h / t := by
        rw [div_le_div_iff₀ (by norm_num) ht0]; nlinarith
      linarith)
    rw [hr] at hsp; norm_num at hsp
    have := rank3_16_num hn67 hh S.B1 S.B2 (x := ∑ z ∈ A, a z) (by push_cast at hb; linarith)
    norm_num; linarith

end SetupPP

namespace Special

theorem halves32 : ∀ γ : ZMod 32, 2 ∣ γ.val →
    ((γ.val / 2 : ℕ) : ZMod 32) + ((γ.val / 2 : ℕ) : ZMod 32) = γ := by decide

/-- The case `(n, r, m) = (8, 4, 27)`. -/
theorem rank4_27 {h B : ℝ} {γ : ZMod (3 ^ 3)} {A : Finset (ZMod (3 ^ 3))} {a : ZMod (3 ^ 3) → ℝ}
    (S : Setup (3 ^ 3) 8 h B γ A a) (hγp : 3 ^ (3 - 1) ∣ γ.val) (hr : A.card = 4) :
    ∑ z, a z ≤ ((3 ^ 3 : ℕ) : ℝ) * B := by
  have hp : Nat.Prime 3 := Nat.prime_three
  have hc3 : (A.erase 0).card = 3 := by rw [Finset.card_erase_of_mem S.zero, hr]
  obtain ⟨z0, hz0⟩ : (A.erase 0).Nonempty := by rw [← Finset.card_pos, hc3]; norm_num
  -- a generator: otherwise every nonzero class reaches the target in `≤ 6 ≤ n` steps
  obtain ⟨z1, hz1, hg⟩ : ∃ z1 ∈ A.erase 0, ¬ 3 ∣ z1.val := by
    by_contra hc
    push_neg at hc
    obtain ⟨t, -, ht, -, ht2⟩ := SetupPP.hit hp (by norm_num) S.γ0 hγp (Finset.ne_of_mem_erase hz0)
    have := S.steps (Finset.mem_of_mem_erase hz0) ht
    have := ht2 (hc z0 hz0)
    norm_num at this; omega
  have hfill : 9 • A = Finset.univ := SetupPP.fill_or_kneser hp (by norm_num) S.zero
    (Finset.mem_of_mem_erase hz1) hg (by norm_num) (by rw [hr]; norm_num)
  obtain ⟨zs, hzs, hb⟩ := S.word (T := 9) (by norm_num) (by rw [hfill]; exact Finset.mem_univ γ)
  have hh := S.hh
  have hsp := S.split hzs (M := 5 / 9) (fun z hz hzz => by
    obtain ⟨t, ht1, ht2, hz⟩ := SetupPP.other S hp (by norm_num) hγp hz
    refine hz.trans (max_le (by norm_num) ?_)
    have ht8 : (t : ℝ) ≤ 18 := by norm_num at ht2; exact_mod_cast ht2
    have ht0 : (0 : ℝ) < t := by have : 1 ≤ t := by omega
                                 exact_mod_cast this
    have : (8 : ℝ) / 18 ≤ h / t := by
      rw [div_le_div_iff₀ (by norm_num) ht0]; push_cast at hh; nlinarith
    linarith)
  rw [hr] at hsp; norm_num at hsp
  have hB1 := S.B1; norm_num at hB1
  have : max 0 (1 - h / 9) ≤ 1 / 9 := max_le (by norm_num) (by push_cast at hh; linarith)
  have hfin : ∑ z ∈ A, a z ≤ 27 * B := by
    push_cast at hb
    have : (27 : ℝ) / 11 ≤ 27 * B := by linarith
    linarith
  rw [S.sum_eq]; push_cast; norm_num; exact hfin


/-- The case `(n, r, m) = (10, 4, 32)`: `|5A'| ≤ 15` against Kneser's `16`. -/
theorem rank4_32 {h B : ℝ} {γ : ZMod 32} {A : Finset (ZMod 32)} {a : ZMod 32 → ℝ}
    (S : Setup 32 10 h B γ A a) (hr : A.card = 4) : False := by
  have h2 : 2 ∣ γ.val := S.rad 2 Nat.prime_two (by norm_num)
  set x1 : ZMod 32 := ((γ.val / 2 : ℕ) : ZMod 32)
  have hx1 : x1 + x1 = γ := halves32 γ h2
  set x2 : ZMod 32 := x1 + 16
  have hx2 : x2 + x2 = γ := by
    rw [show x2 + x2 = x1 + x1 + 32 by simp only [x2]; ring, hx1]
    have : (32 : ZMod 32) = 0 := by decide
    rw [this, add_zero]
  have hx12 : x1 ≠ x2 := by
    intro h; have : (16 : ZMod 32) = 0 := by
      have := congrArg (fun y => y - x1) h; simpa [x2] using this.symm
    exact absurd this (by decide)
  set P := 5 • A
  have hPP : 10 • A = P + P := by rw [show (10 : ℕ) = 5 + 5 by rfl, add_nsmul]
  have hne : P.Nonempty := ⟨0, zero_mem_nsmul S.zero 5⟩
  have hstP : P.addStab = 0 := stab_right_triv hne (hPP ▸ S.stab)
  have hk : 5 * 4 + 1 ≤ P.card + 5 := by
    have := kneser_nsmul ⟨0, S.zero⟩ 5 hstP
    rwa [hr] at this
  have hnot : ∀ y ∈ P, ∀ y' ∈ P, y + y' ≠ γ := by
    intro y hy y' hy' he
    exact S.avoid (by rw [hPP, ← he]; exact Finset.add_mem_add hy hy')
  set Q := P.image (fun y => γ - y)
  have hQ : Q.card = P.card := Finset.card_image_of_injective _ (sub_right_injective)
  have hd1 : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro y hy hyQ
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hyQ
    exact hnot _ hy _ hy' (by abel)
  have hd2 : Disjoint (P ∪ Q) {x1, x2} := by
    rw [Finset.disjoint_right]
    intro x hx hxPQ
    have hxx : x + x = γ := by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hx1
      · rw [Finset.mem_singleton.mp hx]; exact hx2
    rcases Finset.mem_union.mp hxPQ with hP | hQ'
    · exact hnot _ hP _ hP hxx
    · obtain ⟨y', hy', hyx⟩ := Finset.mem_image.mp hQ'
      have : y' = x := by
        have h1 : y' = γ - x := by rw [← hyx]; abel
        rw [h1, ← hxx]; abel
      exact hnot _ hy' _ hy' (by rw [this]; exact hxx)
  have hcard := Finset.card_le_univ ((P ∪ Q) ∪ {x1, x2})
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hQ,
    Finset.card_pair hx12, ZMod.card] at hcard
  omega

end Special

namespace Setup
variable {m n : ℕ} [NeZero m] {h B : ℝ} {γ : ZMod m} {A : Finset (ZMod m)} {a : ZMod m → ℝ}

theorem rank4_bound {n r m : ℕ} (hn : 6 ≤ n) (hr : 4 ≤ r) (hlow : n * (r - 1) + 2 ≤ m)
    (hhigh : 2 * m < (r + 1) * (n + 3)) : m ≤ 38 := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 4 := ⟨r - 4, by omega⟩
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 6 := ⟨n - 6, by omega⟩
  have e1 : (n' + 6) * (r' + 4 - 1) = (n' + 6) * (r' + 3) := by congr 1
  rw [e1] at hlow
  have hb : (n' + 3) * (r' + 1) < 8 := by nlinarith
  have hn' : n' ≤ 4 := by nlinarith
  have hr' : r' ≤ 1 := by nlinarith
  interval_cases n' <;> interval_cases r' <;> omega

/-- **Rank classification**: `∑ a ≤ m B`. -/
theorem classify (S : Setup m n h B γ A a) : ∑ z, a z ≤ (m : ℝ) * B := by
  have h2 := S.card2
  rcases Nat.lt_or_ge A.card 4 with hr | hr
  · obtain ⟨p, e, hp, he, hm, hγp, hn2⟩ := S.prime_pow (by omega)
    subst hm
    rcases (show A.card = 2 ∨ A.card = 3 by omega) with h2' | h3'
    · exact SetupPP.rank2 S hp he hγp hn2 h2'
    · exact SetupPP.rank3 S hp he hγp h3'
  · obtain ⟨p, e, hp, he, hdvd, hnd, hn2, hmin⟩ := min_avoid (NeZero.pos m) S.not_dvd S.rad
      (fun k hk hnk => (S.div k hk hnk).1)
    have hm38 := rank4_bound S.n6 hr S.low S.high'
    have hk38 : p ^ e ≤ 38 := (Nat.le_of_dvd (NeZero.pos m) hdvd).trans hm38
    rcases rank4_arith n A.card m (p ^ e) S.n6 hr S.low S.high' (pp_small hp he (by omega)) hdvd hn2
      with ⟨hn8, hr4, hm27, hk27⟩ | ⟨hn10, hr4, hm32⟩
    · have hm : m = p ^ e := hm27.trans hk27.symm
      subst hm
      have hp3 : p = 3 := by
        have : p ∣ 3 ^ 3 := by rw [show (3 : ℕ) ^ 3 = 27 by norm_num, ← hk27]; exact dvd_pow_self p (by omega)
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow this)
      subst hp3
      have he3 : e = 3 := Nat.pow_right_injective (by norm_num : 2 ≤ 3) (hk27.trans (by norm_num))
      subst he3 hn8
      have hγp : 3 ^ (3 - 1) ∣ γ.val := hmin _ (pow_dvd_pow 3 (by norm_num)) (by norm_num)
      exact Special.rank4_27 S hγp hr4
    · subst hm32 hn10
      exact (Special.rank4_32 S hr4).elim

end Setup
end Shortcut.WIN.Ray
