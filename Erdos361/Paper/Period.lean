import Erdos361.Paper.Sharp
import Mathlib.Algebra.IsPrimePow
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# The corollaries of the main theorem (`cor:three-quarters`, `cor:period` (i), (ii))

* `three_quarters_not_four`, `three_quarters_four`: `c = 3/4`, `6 ∣ n`;
* `weight d q`: `P_p(d)` for a prime `q = p`, and `d/q` otherwise (used for prime powers);
* `periodL d t`: `L(t) = lcm {q a prime power : weight d q > t}`;
* `mPrime_le_iff`: `M'_n(d) ≤ t ↔ L(t) ∣ n` for `t ≥ S(d)`;
* `period_i`, `period_ii`.  Part (iii) is in `PeriodLaw.lean`.
-/

set_option autoImplicit false
noncomputable section
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations Filter Asymptotics Topology
namespace Erdos361.Paper

theorem finalMainTerm_eq_mPrime {c : ℝ} (hc : 0 < c) (hc1 : c < 1) {n : ℕ} (hn : 0 < n) :
    finalMainTerm c n = max 0 (c - 1 / 2) + mPrime n (min c (1 - c)) := by
  rw [finalMainTerm_eq hc hc1 hn,
    mPrime_eq hn (le_min hc.le (by linarith)) ((min_le_left _ _).trans hc1.le)]

/-! ## `c = 3/4` -/

private theorem quarter_small {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) :
    envelope (1 / 4) = 1 / 20 ∧ stair (leastPrime n) (1 / 4) ≤ 1 / 20 := by
  constructor
  · exact le_antisymm ((envelope_mono (by norm_num)).trans Window.corners_envelope.c1)
      Num.S_one_four
  · have h5 : 5 ≤ leastPrime n := by
      obtain ⟨hp, hpn⟩ := leastPrime_spec hn
      by_contra hlt
      have := hp.two_le
      have : leastPrime n = 2 ∨ leastPrime n = 3 ∨ leastPrime n = 4 := by omega
      rcases this with h | h | h
      · rw [h] at hpn; omega
      · rw [h] at hpn; omega
      · rw [h] at hp; norm_num at hp
    refine (stair_anti (by norm_num) h5 (by norm_num)).trans (le_of_eq ?_)
    unfold stair
    norm_num [Finset.sum_range_succ, max_def]

private theorem three_quarters_value {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) :
    finalMainTerm (3 / 4) n = if 4 ∣ n then 3 / 10 else 5 / 16 := by
  obtain ⟨e1, e2⟩ := quarter_small hn h6
  have hmin : min (3 / 4 : ℝ) (1 - 3 / 4) = 1 / 4 := by norm_num
  rw [finalMainTerm_eq (by norm_num) (by norm_num) hn, hmin, e1]
  obtain ⟨s1, s2⟩ := snd_spec hn
  split_ifs with h4
  · have h5 : 5 ≤ snd n := by
      by_contra hlt
      have : snd n = 1 ∨ snd n = 2 ∨ snd n = 3 ∨ snd n = 4 := by omega
      rcases this with h | h | h | h <;> rw [h] at s2 <;> omega
    have h5' : (1 / 4 : ℝ) / snd n ≤ 1 / 20 := by
      have : (5 : ℝ) ≤ snd n := by exact_mod_cast h5
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [max_eq_left (max_le h5' e2)]; norm_num
  · have h5 : snd n = 4 := by
      refine le_antisymm (snd_le hn (by norm_num) h4) ?_
      by_contra hlt
      have : snd n = 1 ∨ snd n = 2 ∨ snd n = 3 := by omega
      rcases this with h | h | h <;> rw [h] at s2 <;> omega
    rw [h5, max_eq_left (e2.trans (by norm_num)), max_eq_right (by norm_num)]; norm_num

private theorem three_quarters {P : ℕ → Prop} {v : ℝ}
    (h : ∀ n, 0 < n → P n → finalMainTerm (3 / 4) n = v) :
    (fun n : ℕ => (subsetSumAvoidanceNumber (3 / 4) n : ℝ) - v * n)
      =o[atTop ⊓ 𝓟 {n | P n}] (fun n : ℕ => (n : ℝ)) := by
  refine ((thm_main.1 (3 / 4) (by norm_num)).mono inf_le_left).congr' ?_ EventuallyEq.rfl
  rw [EventuallyEq, eventually_inf_principal]
  filter_upwards [eventually_gt_atTop 0] with n hn hP
  rw [h n hn hP, mul_comm]

/-- `cor:three-quarters`, first case: `F_{3/4}(n) = (5/16) n + o(n)` along `6 ∣ n`, `4 ∤ n`. -/
theorem three_quarters_not_four :
    (fun n : ℕ => (subsetSumAvoidanceNumber (3 / 4) n : ℝ) - 5 / 16 * n)
      =o[atTop ⊓ 𝓟 {n | 6 ∣ n ∧ ¬ 4 ∣ n}] (fun n : ℕ => (n : ℝ)) :=
  three_quarters fun n hn h => by rw [three_quarters_value hn h.1, ite_eq_right h.2]

/-- `cor:three-quarters`, second case: `F_{3/4}(n) = (3/10) n + o(n)` along `6 ∣ n`, `4 ∣ n`. -/
theorem three_quarters_four :
    (fun n : ℕ => (subsetSumAvoidanceNumber (3 / 4) n : ℝ) - 3 / 10 * n)
      =o[atTop ⊓ 𝓟 {n | 6 ∣ n ∧ 4 ∣ n}] (fun n : ℕ => (n : ℝ)) :=
  three_quarters fun n hn h => by rw [three_quarters_value hn h.1, ite_eq_left h.2]

/-! ## The weights and `L(t)` -/

/-- `w(p) = P_p(d)` for a prime `p`, `w(q) = d/q` for the other prime powers `q`. -/
def weight (d : ℝ) (q : ℕ) : ℝ := by
  classical exact if q.Prime then stair q d else d / q

/-- The prime powers of weight `> t`. -/
def heavy (d t : ℝ) : Set ℕ := {q | IsPrimePow q ∧ t < weight d q}

open Classical in
/-- `L(t)`, the least common multiple of the prime powers of weight `> t`. -/
def periodL (d t : ℝ) : ℕ := if h : (heavy d t).Finite then h.toFinset.lcm id else 0

theorem envelope_pos {d : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) : 0 < envelope d :=
  lt_of_lt_of_le (by positivity) (Erdos361.Unified.envelope_ge_half_sq hd.le (by linarith))

theorem div_le_weight {d : ℝ} (hd : 0 ≤ d) (q : ℕ) : d / q ≤ weight d q := by
  unfold weight
  split_ifs with h
  · exact div_le_stair h.two_le hd
  · exact le_rfl

theorem heavy_mono {d t t' : ℝ} (h : t ≤ t') : heavy d t' ⊆ heavy d t :=
  fun _ hq => ⟨hq.1, h.trans_lt hq.2⟩

theorem heavy_finite {d t : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) (ht : envelope d ≤ t) :
    (heavy d t).Finite := by
  have hS := envelope_pos hd hd2
  refine (Set.finite_Iio (max (max 16 (2 * ⌊1 / d⌋₊ + 1)) (⌈d / envelope d⌉₊ + 1))).subset ?_
  intro q hq
  obtain ⟨-, hw⟩ := hq
  have hw := ht.trans_lt hw
  by_contra hge
  simp only [Set.mem_Iio, not_lt, max_le_iff] at hge
  unfold weight at hw
  split_ifs at hw with h
  · exact absurd (finite_selection hd hd2 hge.1.1 hge.1.2) (not_le.mpr hw)
  · have h1 : d / envelope d < q :=
      (Nat.le_ceil _).trans_lt (by exact_mod_cast (by omega : ⌈d / envelope d⌉₊ < q))
    have hq0 : (0 : ℝ) < q := lt_trans (by positivity) h1
    rw [div_lt_iff₀ hS] at h1
    rw [lt_div_iff₀ hq0] at hw
    linarith

theorem periodL_dvd_iff {d t : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) (ht : envelope d ≤ t) (n : ℕ) :
    periodL d t ∣ n ↔ ∀ q ∈ heavy d t, q ∣ n := by
  have hf := heavy_finite hd hd2 ht
  unfold periodL
  rw [dite_eq_left hf, Finset.lcm_dvd_iff]
  simp

theorem periodL_pos {d t : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) (ht : envelope d ≤ t) :
    0 < periodL d t := by
  have hf := heavy_finite hd hd2 ht
  unfold periodL
  rw [dite_eq_left hf]
  refine Nat.pos_of_ne_zero fun h => ?_
  obtain ⟨q, hq, h0⟩ := Finset.lcm_eq_zero_iff.mp h
  exact (hf.mem_toFinset.mp hq).1.pos.ne' h0

theorem periodL_anti {d t t' : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) (ht : envelope d ≤ t)
    (h : t ≤ t') : periodL d t' ∣ periodL d t :=
  (periodL_dvd_iff hd hd2 (ht.trans h) _).mpr fun q hq =>
    (periodL_dvd_iff hd hd2 ht _).mp dvd_rfl q (heavy_mono h hq)

/-- The least nondivisor is a prime power. -/
theorem snd_isPrimePow {n : ℕ} (hn : 0 < n) : IsPrimePow (snd n) := by
  obtain ⟨h0, hnd⟩ := snd_spec hn
  have h1 : snd n ≠ 1 := fun h => hnd (h ▸ one_dvd n)
  by_contra hpp
  -- every prime power divisor of `g(n)` is smaller, hence divides `n`
  refine hnd ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p k hp hk => ?_)
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  have hlt : p ^ k < snd n := lt_of_le_of_ne (Nat.le_of_dvd h0 hk) fun h =>
    hpp (h ▸ hp.isPrimePow.pow hk0.ne')
  by_contra hc
  exact absurd (snd_le hn (pow_pos hp.pos k) hc) (by omega)

/-- `eq:period-equiv`: `M'_n(d) ≤ t ↔ L(t) ∣ n` for `t ≥ S(d)`. -/
theorem mPrime_le_iff {d t : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) (ht : envelope d ≤ t) {n : ℕ}
    (hn : 0 < n) : mPrime n d ≤ t ↔ periodL d t ∣ n := by
  have hL := periodL_dvd_iff hd hd2 ht
  constructor
  · refine fun h => (hL n).mpr fun q hq => ?_
    by_contra hqn
    have hw := hq.2
    unfold weight at hw
    split_ifs at hw with hp
    · exact absurd ((stair_le_mPrime hd.le hp hqn).trans h) (not_le.mpr hw)
    · exact absurd ((nondivisor_le_mPrime hn hq.1.pos hqn hd.le).trans h) (not_le.mpr hw)
  · intro h
    have key : ∀ q : ℕ, IsPrimePow q → ¬ q ∣ n → weight d q ≤ t := by
      intro q hq hqn
      by_contra hw
      exact hqn ((hL n).mp h q ⟨hq, not_le.mp hw⟩)
    rw [mPrime_eq hn hd.le (by linarith)]
    refine max_le ht (max_le ?_ ?_)
    · exact (div_le_weight hd.le _).trans (key _ (snd_isPrimePow hn) (snd_spec hn).2)
    · obtain ⟨hp, hpn⟩ := leastPrime_spec hn
      have := key _ hp.isPrimePow hpn
      unfold weight at this
      rwa [ite_eq_left hp] at this

theorem mPrime_periodic {d : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) {n : ℕ} (hn : 0 < n) :
    mPrime (n + periodL d (envelope d)) d = mPrime n d := by
  have key : ∀ a b : ℕ, 0 < a → 0 < b →
      (∀ t, envelope d ≤ t → (periodL d t ∣ a ↔ periodL d t ∣ b)) →
      mPrime a d ≤ mPrime b d := fun a b ha hb h =>
    (mPrime_le_iff hd hd2 (envelope_le_mPrime b d) ha).mpr
      ((h _ (envelope_le_mPrime b d)).mpr
        ((mPrime_le_iff hd hd2 (envelope_le_mPrime b d) hb).mp le_rfl))
  have h : ∀ t, envelope d ≤ t →
      (periodL d t ∣ n + periodL d (envelope d) ↔ periodL d t ∣ n) := fun t ht =>
    (Nat.dvd_add_iff_left (periodL_anti hd hd2 le_rfl ht)).symm
  exact le_antisymm (key _ _ (by omega) hn h) (key _ _ hn (by omega) fun t ht => (h t ht).symm)

theorem mPrime_eq_envelope_iff {d : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) {n : ℕ} (hn : 0 < n) :
    mPrime n d = envelope d ↔ periodL d (envelope d) ∣ n := by
  rw [← mPrime_le_iff hd hd2 le_rfl hn]
  exact ⟨fun h => h.le, fun h => le_antisymm h (envelope_le_mPrime n d)⟩

/-! ## `cor:period` (i), (ii) -/

section
variable {c : ℝ}

/-- `cor:period` (i).  With `d = min(c, 1 - c)` and `L = L(S(d))`: `M'_n(d) ≤ t ↔ L(t) ∣ n` for
`t ≥ S(d)`; `n ↦ Γ_n(c)` (`n ≥ 1`) has period `L`, every period is a multiple of `L`, and the
minimum `(c - 1/2)₊ + S(d)` is attained exactly at the multiples of `L`. -/
theorem period_i (hc : 0 < c) (hc1 : c < 1) {d : ℝ} (hd : d = min c (1 - c)) :
    (∀ t, envelope d ≤ t → ∀ n, 1 ≤ n → (mPrime n d ≤ t ↔ periodL d t ∣ n)) ∧
    0 < periodL d (envelope d) ∧
    (∀ n, 1 ≤ n → finalMainTerm c (n + periodL d (envelope d)) = finalMainTerm c n) ∧
    (∀ T, 1 ≤ T → (∀ n, 1 ≤ n → finalMainTerm c (n + T) = finalMainTerm c n) →
      periodL d (envelope d) ∣ T) ∧
    (∀ n, 1 ≤ n → max 0 (c - 1 / 2) + envelope d ≤ finalMainTerm c n) ∧
    (∀ n, 1 ≤ n → (finalMainTerm c n = max 0 (c - 1 / 2) + envelope d ↔
      periodL d (envelope d) ∣ n)) := by
  have h0 : 0 < d := by rw [hd]; exact lt_min hc (by linarith)
  have h2 : d ≤ 1 / 2 := by
    rw [hd]
    rcases le_total c (1 / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have hL := periodL_pos h0 h2 le_rfl
  have e : ∀ n, 1 ≤ n → finalMainTerm c n = max 0 (c - 1 / 2) + mPrime n d := fun n hn => by
    rw [finalMainTerm_eq_mPrime hc hc1 hn, hd]
  refine ⟨fun t ht n hn => mPrime_le_iff h0 h2 ht hn, hL, fun n hn => ?_, fun T _ h => ?_,
    fun n hn => ?_, fun n hn => ?_⟩
  · rw [e _ (by omega), e n hn, mPrime_periodic h0 h2 hn]
  · have h1 := h _ hL
    rw [e _ (by omega), e _ hL, add_right_inj, (mPrime_eq_envelope_iff h0 h2 hL).mpr dvd_rfl,
      mPrime_eq_envelope_iff h0 h2 (by omega)] at h1
    exact (Nat.dvd_add_right dvd_rfl).mp h1
  · rw [e n hn]
    linarith [envelope_le_mPrime n d]
  · rw [e n hn, add_right_inj, mPrime_eq_envelope_iff h0 h2 hn]

theorem snd_le_succ (n : ℕ) : snd n ≤ n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [snd]
  · exact snd_le hn (by omega) (Nat.not_dvd_of_pos_of_lt hn (by omega))

/-- `cor:period` (ii): along any sequence with `g(n) → ∞`, eventually `M'_n(d) = S(d)`, and
`F_c(n)/n → (c - 1/2)₊ + S(d)`. -/
theorem period_ii (hc : 0 < c) (hc1 : c < 1) {d : ℝ} (hd : d = min c (1 - c)) {u : ℕ → ℕ}
    (hu : Tendsto (fun i => snd (u i)) atTop atTop) :
    (∀ᶠ i in atTop, mPrime (u i) d = envelope d) ∧
    Tendsto (fun i => (subsetSumAvoidanceNumber c (u i) : ℝ) / u i) atTop
      (𝓝 (max 0 (c - 1 / 2) + envelope d)) := by
  have h0 : 0 < d := by rw [hd]; exact lt_min hc (by linarith)
  have h2 : d ≤ 1 / 2 := by
    rw [hd]
    rcases le_total c (1 / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have hinf : Tendsto u atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [hu.eventually_ge_atTop (b + 1)] with i hi
    have := snd_le_succ (u i)
    omega
  have h1 : ∀ᶠ i in atTop, mPrime (u i) d = envelope d := by
    filter_upwards [hu.eventually_ge_atTop (max 16 (2 * ⌊1 / d⌋₊ + 1)),
      hinf.eventually_gt_atTop 0] with i hi hpos
    obtain ⟨h16, hN⟩ := max_le_iff.mp hi
    refine le_antisymm ?_ (envelope_le_mPrime _ _)
    rw [mPrime_eq hpos h0.le (by linarith)]
    have hle := snd_le_leastPrime hpos
    exact max_le le_rfl (max_le
      ((div_le_stair (by omega) h0.le).trans (finite_selection h0 h2 h16 hN))
      (finite_selection h0 h2 (by omega) (by omega)))
  refine ⟨h1, ?_⟩
  have h3 := ((erdos361_unconditional c hc).comp hinf).add_const (max 0 (c - 1 / 2) + envelope d)
  rw [zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [h1, hinf.eventually_gt_atTop 0] with i hi hpos
  simp only [Function.comp_apply, fNorm]
  rw [finalMainTerm_eq_mPrime hc hc1 hpos, ← hd, hi]
  ring

end
end Erdos361.Paper
end

run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Paper.three_quarters_not_four
run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Paper.three_quarters_four
run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Paper.period_i
run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Paper.period_ii
#print axioms Erdos361.Paper.three_quarters_not_four
#print axioms Erdos361.Paper.three_quarters_four
#print axioms Erdos361.Paper.period_i
#print axioms Erdos361.Paper.period_ii
