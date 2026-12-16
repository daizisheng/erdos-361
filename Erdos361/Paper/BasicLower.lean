import Erdos361.Paper.Period

/-!
# The basic uniform lower bound (`prop:basic-lower`) and the examples of `rem:periods`

* `basic_lower`: a set `A ⊆ [1, dn)` with `|A| ≥ n M'_n(d) - 6` and `n ∉ ⟨A⟩` (repeated sums);
* `basic_lower_F`: `F_c(n) ≥ n Γ_n(c) - 7` (weaker than `sharp_lower`);
* `period_quarter`, `period_three_tenths`: the minimal periods `12` and `420`;
* `three_tenths_value`, `three_tenths_count`: the table of the values of `Γ_n(3/10)`.
-/

set_option autoImplicit false
noncomputable section
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations Erdos361.Entry Finset
namespace Erdos361.Paper
namespace Sharp

/-- The integers `x < dn` are those with `x ≤ ⌈dn⌉ - 1`. -/
private theorem le_cut {d : ℝ} {n x : ℕ} : 1 ≤ x → (x ≤ ⌈d * n⌉₊ - 1 ↔ (x : ℝ) < d * n) := by
  intro hx
  rw [← Nat.lt_ceil]; omega

/-- The first `r` bands of `U_{k+1}`, each cut at `d`, lose at most one element each. -/
theorem bands_G (k r : ℕ) {d : ℝ} {n : ℕ} (hn : 0 < n) (hd : 0 < d) (hr : r ≤ k + 1)
    (hrd : ∀ i < r, ((i : ℝ) + 1) / (k + 2) ≤ d) :
    (n : ℝ) * (∑ i ∈ range r, (min d (((i : ℝ) + 1) / (k + 1)) - ((i : ℝ) + 1) / (k + 2))) - r ≤
      G n (⌈d * n⌉₊ - 1) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  set K := ⌈d * n⌉₊ - 1 with hK
  set A := gammaSet k n K with hA
  set b : ℕ → ℕ := fun i => ⌈min d (((i : ℝ) + 1) / (k + 1)) * n⌉₊ - 1 with hb
  have hypos : ∀ i : ℕ, 0 < min d (((i : ℝ) + 1) / (k + 1)) * n := fun i =>
    mul_pos (lt_min hd (by positivity)) hnR
  suffices h : ∀ s ≤ r,
      (n : ℝ) * (∑ i ∈ range s, (min d (((i : ℝ) + 1) / (k + 1)) - ((i : ℝ) + 1) / (k + 2))) - s ≤
        cnt A (if s = 0 then 0 else b (s - 1)) by
    refine (h r le_rfl).trans ?_
    exact_mod_cast (cnt_le A _).trans (le_G (gammaSet_gAdm k hn K))
  intro s
  induction s with
  | zero => intro _; simp
  | succ s ih =>
    intro hs
    have ih := ih (by omega)
    rw [sum_range_succ, ite_eq_right (Nat.succ_ne_zero s), Nat.add_sub_cancel]
    set y := min d (((s : ℝ) + 1) / (k + 1)) * n with hy
    set u := ((s : ℝ) + 1) / (k + 2) * n with hu
    have hu0 : 0 ≤ u := by positivity
    have huy : u ≤ y := mul_le_mul_of_nonneg_right (le_min (hrd s (by omega))
      (div_le_div_of_nonneg_left (by positivity) hk1 (by linarith))) hnR.le
    have hbs : b s = ⌈y⌉₊ - 1 := rfl
    have hcy : 0 < ⌈y⌉₊ := Nat.ceil_pos.mpr (hypos s)
    have hstep : ((cnt A (if s = 0 then 0 else b (s - 1)) : ℕ) : ℝ) + (y - u - 1) ≤
        cnt A (b s) := by
      -- the previous band ends before this one starts
      have hprev : (if s = 0 then 0 else b (s - 1)) ≤ ⌊u⌋₊ := by
        split_ifs with h0
        · exact Nat.zero_le _
        · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero h0
          have hlt : ((b (s - 1) : ℕ) : ℝ) ≤ u := by
            have h1 : ((s - 1 : ℕ) : ℝ) + 1 = s := by rw [Nat.cast_sub hs1]; push_cast; ring
            have h2 : ((b (s - 1) : ℕ) : ℝ) ≤ min d ((((s - 1 : ℕ) : ℝ) + 1) / (k + 1)) * n := by
              have h3 : 0 < ⌈min d ((((s - 1 : ℕ) : ℝ) + 1) / (k + 1)) * n⌉₊ :=
                Nat.ceil_pos.mpr (hypos (s - 1))
              exact (Nat.lt_ceil.mp (by simp only [hb]; omega)).le
            refine h2.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans ?_) hnR.le)
            rw [h1, div_le_div_iff₀ hk1 hk2]
            have : (s : ℝ) + 1 ≤ k + 1 := by exact_mod_cast hs.trans hr
            nlinarith
          exact Nat.le_floor hlt
      rcases le_or_gt ⌊u⌋₊ (b s) with hle | hgt
      · have h1 := cnt_step hprev hle (A := A) fun x h1 h2 => by
          have h1' : u < x := (Nat.floor_lt hu0).mp h1
          have h2' : (x : ℝ) < y := Nat.lt_ceil.mp (by omega)
          have hx1 : 1 ≤ x := by omega
          refine mem_gammaSet.mpr ⟨⟨hx1, (le_cut hx1).mpr ?_⟩, ?_⟩
          · exact h2'.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hnR.le)
          · simp only [gamma, Set.mem_iUnion, Set.mem_Ioo]
            exact ⟨s, (lt_div_iff₀ hnR).mpr h1', (div_lt_iff₀ hnR).mpr
              (h2'.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hnR.le))⟩
        have h2 : cnt A (if s = 0 then 0 else b (s - 1)) + ⌈y⌉₊ ≤ cnt A (b s) + ⌊u⌋₊ + 1 := by
          omega
        have h3 : ((cnt A (if s = 0 then 0 else b (s - 1)) : ℕ) : ℝ) + ⌈y⌉₊ ≤
            cnt A (b s) + ⌊u⌋₊ + 1 := by exact_mod_cast h2
        linarith [Nat.le_ceil y, Nat.floor_le hu0]
      · -- no integer in the band
        have h1 : ⌈y⌉₊ ≤ ⌊u⌋₊ := by omega
        have h2 : (⌈y⌉₊ : ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast h1
        have h3 : cnt A (if s = 0 then 0 else b (s - 1)) ≤ cnt A (b s) := by
          refine card_le_card fun x hx => ?_
          have h4 := mem_filter.mp hx
          refine mem_filter.mpr ⟨h4.1, ?_⟩
          have h5 := h4.2
          have h6 : (if s = 0 then 0 else b (s - 1)) ≤ b s := by
            split_ifs with h0
            · exact Nat.zero_le _
            · simp only [hb]
              refine Nat.sub_le_sub_right (Nat.ceil_mono (mul_le_mul_of_nonneg_right
                (min_le_min le_rfl (div_le_div_of_nonneg_right ?_ hk1.le)) hnR.le)) 1
              have : ((s - 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.sub_le s 1
              linarith
          exact h5.trans h6
        have h3' : ((cnt A (if s = 0 then 0 else b (s - 1)) : ℕ) : ℝ) ≤ cnt A (b s) := by
          exact_mod_cast h3
        linarith [Nat.le_ceil y, Nat.floor_le hu0]
    have e : (n : ℝ) * (∑ i ∈ range s,
        (min d (((i : ℝ) + 1) / (k + 1)) - ((i : ℝ) + 1) / (k + 2)) +
        (min d (((s : ℝ) + 1) / (k + 1)) - ((s : ℝ) + 1) / (k + 2))) =
        n * (∑ i ∈ range s, (min d (((i : ℝ) + 1) / (k + 1)) - ((i : ℝ) + 1) / (k + 2))) +
        (y - u) := by rw [hy, hu]; ring
    rw [e]
    push_cast
    linarith

/-- The multiples of `g(n)` below `dn`. -/
theorem ray_G {d : ℝ} {n : ℕ} (hn : 0 < n) (hd : 0 < d) :
    (n : ℝ) * (d / snd n) - 1 ≤ G n (⌈d * n⌉₊ - 1) := by
  obtain ⟨hq, hqn⟩ := snd_spec hn
  have h1 := Erdos361.Unified.G_ge_multiples hq hqn (⌈d * n⌉₊ - 1)
  have hqR : (0 : ℝ) < snd n := by exact_mod_cast hq
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < ⌈d * n⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have h2 : d * n ≤ snd n * (((⌈d * n⌉₊ - 1) / snd n : ℕ) + 1 : ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    have := Nat.lt_mul_div_succ (⌈d * n⌉₊ - 1) hq
    exact_mod_cast (by omega : ⌈d * n⌉₊ ≤ snd n * ((⌈d * n⌉₊ - 1) / snd n + 1))
  have h3 : (((⌈d * n⌉₊ - 1) / snd n : ℕ) : ℝ) ≤ G n (⌈d * n⌉₊ - 1) := by exact_mod_cast h1
  have h4 : (n : ℝ) * (d / snd n) ≤ ((⌈d * n⌉₊ - 1) / snd n : ℕ) + 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hqR]; linarith
  linarith

/-- The prime staircase below `dn`: one element is lost in each nonempty layer. -/
theorem stair_G {p n : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n) (hn : 0 < n) {d : ℝ} (hd : 0 < d)
    {r : ℕ} (hr : ((p - 1 : ℕ) : ℝ) * d ≤ r) :
    (n : ℝ) * stair p d - r ≤ G n (⌈d * n⌉₊ - 1) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have heR : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by have := hp.two_le; omega : 0 < p - 1)
  set K := ⌈d * n⌉₊ - 1 with hK
  have hKpos : 0 < ⌈d * n⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hKR : d * n ≤ (K : ℝ) + 1 := (Nat.le_ceil _).trans (by
    exact_mod_cast (by omega : ⌈d * n⌉₊ ≤ K + 1))
  have hcard := (Erdos361.Unified.stairSet_card_ge hp hpn K (n := n)).trans
    (le_G (Erdos361.Unified.stairSet_gAdm hp hpn hn K))
  have hterm : ∀ j ∈ range (p - 1),
      n * (max 0 (d - (j : ℝ) / ((p - 1 : ℕ) : ℝ)) / p) - (if j < r then (1 : ℝ) else 0)
        ≤ (((K - j * n / (p - 1)) / p : ℕ) : ℝ) := by
    intro j _
    have hnn : (0 : ℝ) ≤ (((K - j * n / (p - 1)) / p : ℕ) : ℝ) := Nat.cast_nonneg _
    rcases le_or_gt (d - (j : ℝ) / ((p - 1 : ℕ) : ℝ)) 0 with h0 | h0
    · rw [max_eq_left h0]
      have : (0 : ℝ) ≤ if j < r then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      simp only [zero_div, mul_zero]; linarith
    · rw [max_eq_right h0.le]
      have hjr : j < r := by
        have h1 : (j : ℝ) < ((p - 1 : ℕ) : ℝ) * d := by
          rw [sub_pos, div_lt_iff₀ heR] at h0; linarith
        exact_mod_cast h1.trans_le hr
      rw [ite_eq_left hjr]
      set t := K - j * n / (p - 1) with ht
      have h2 : (K : ℝ) ≤ (t : ℝ) + ((j * n / (p - 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : K ≤ t + j * n / (p - 1))
      have h3 : ((j * n / (p - 1) : ℕ) : ℝ) ≤ (j : ℝ) * n / ((p - 1 : ℕ) : ℝ) := by
        have := Nat.cast_div_le (α := ℝ) (m := j * n) (n := p - 1)
        push_cast at this ⊢; exact this
      have h4 : (t : ℝ) + 1 ≤ p * (((t / p : ℕ) : ℝ) + 1) := by
        exact_mod_cast Nat.lt_mul_div_succ t hp.pos
      have h5 : (n : ℝ) * ((d - (j : ℝ) / ((p - 1 : ℕ) : ℝ)) / p) =
          (d * n - (j : ℝ) * n / ((p - 1 : ℕ) : ℝ)) / p := by field_simp
      rw [h5, sub_le_iff_le_add, div_le_iff₀ hpR]
      linarith
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, ← mul_sum, ← sum_div] at hsum
  have h6 : (∑ j ∈ range (p - 1), if j < r then (1 : ℝ) else 0) ≤ r := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have : ((range (p - 1)).filter (· < r)).card ≤ r := by
      refine (card_le_card (t := range r) fun x hx => ?_).trans (card_range r).le
      exact mem_range.mpr (mem_filter.mp hx).2
    exact_mod_cast this
  have h7 : (∑ j ∈ range (p - 1), (((K - j * n / (p - 1)) / p : ℕ) : ℝ)) ≤ G n K := by
    exact_mod_cast hcard
  unfold stair
  linarith

/-- The interval staircase below `dn`: at most three elements are lost. -/
theorem envelope_G {d : ℝ} {n : ℕ} (hn : 0 < n) (hd : 0 < d) (hd2 : d ≤ 1 / 2) :
    (n : ℝ) * envelope d - 3 ≤ G n (⌈d * n⌉₊ - 1) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have C := Window.corners_envelope
  have up : ∀ {D B : ℝ}, envelope D ≤ B → 0 ≤ D →
      (d ≤ D → envelope d ≤ B) ∧ (D ≤ d → envelope d ≤ d - (D - B)) := fun hD h0 =>
    ⟨fun h => (envelope_mono h).trans hD, fun h => by linarith [Num.envelope_lip h0 h]⟩
  have fin : ∀ (k r : ℕ), r ≤ 3 → r ≤ k + 1 → (∀ i < r, ((i : ℝ) + 1) / (k + 2) ≤ d) →
      envelope d ≤ ∑ i ∈ range r, (min d (((i : ℝ) + 1) / (k + 1)) - ((i : ℝ) + 1) / (k + 2)) →
      (n : ℝ) * envelope d - 3 ≤ G n (⌈d * n⌉₊ - 1) := by
    intro k r h3 hr hrd hS
    have h1 := bands_G k r hn hd hr hrd
    have h2 := mul_le_mul_of_nonneg_left hS hnR.le
    have h4 : (r : ℝ) ≤ 3 := by exact_mod_cast h3
    linarith
  rcases le_or_gt d (1 / 4) with h4 | h4
  · set m := ⌊1 / d⌋₊ with hmd
    have hm4 : 4 ≤ m := Nat.le_floor (by rw [le_div_iff₀ hd]; push_cast; linarith)
    have a1 : (m : ℝ) * d ≤ 1 := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
    have a2 : 1 < ((m : ℝ) + 1) * d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
    obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hkr : (m : ℝ) = k + 1 := by rw [hk]; push_cast; ring
    have hc' := C.low (k + 4) (by omega)
    have e1 : ((k + 4 : ℕ) : ℝ) - 1 = k + 3 := by push_cast; ring
    have e2 : ((k + 4 : ℕ) : ℝ) - 2 = k + 2 := by push_cast; ring
    rw [e1, e2] at hc'
    rw [hkr] at a1 a2
    have k1 : d ≤ 1 / ((k : ℝ) + 1) := by rw [le_div_iff₀ (by positivity)]; linarith
    have k2 : 1 / ((k : ℝ) + 2) ≤ d := by rw [div_le_iff₀ (by positivity)]; linarith
    have k3 : 1 / ((k : ℝ) + 3) ≤ 1 / ((k : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    obtain ⟨l, r⟩ := up hc' (by positivity)
    rcases le_total d (((k + 4 : ℕ) : ℝ) / ((k + 3) * (k + 2))) with h | h
    · have e3 : ((k + 1 : ℕ) : ℝ) + 2 = k + 3 := by push_cast; ring
      have e4 : ((k + 1 : ℕ) : ℝ) + 1 = k + 2 := by push_cast; ring
      refine fin (k + 1) 1 (by norm_num) (by omega) (fun i hi => ?_) ((l h).trans ?_)
      · obtain rfl : i = 0 := by omega
        rw [e3, Nat.cast_zero, zero_add]; exact k3.trans k2
      · rw [sum_range_one, e3, e4, Nat.cast_zero, zero_add, min_eq_right k2]
        exact le_of_eq (by field_simp; ring)
    · refine fin k 1 (by norm_num) (by omega) (fun i hi => ?_) ((r h).trans ?_)
      · obtain rfl : i = 0 := by omega
        rw [Nat.cast_zero, zero_add]; exact k2
      · rw [sum_range_one, Nat.cast_zero, zero_add, min_eq_left k1]
        refine le_of_eq ?_
        push_cast; field_simp; ring
  have three : ∀ {a b c D x y z : ℝ}, 0 < n → D ≤ x + y + z → x ≤ a → y ≤ b → z ≤ c →
      D ≤ a + b + c := fun _ h1 h2 h3 h4 => by linarith
  rcases le_total d (79 / 280) with h | h5
  · have e1 := (up C.c1 (by norm_num)).1 h
    refine fin 3 1 (by norm_num) (by norm_num) (fun i hi => ?_) ?_
    · interval_cases i; norm_num; linarith
    · rw [sum_range_one, min_eq_right (by norm_num; linarith)]; norm_num; linarith
  rcases le_total d (921 / 3080) with h | h6
  · have e1 := (up C.c2 (by norm_num)).1 h
    have e2 := (up C.c1 (by norm_num)).2 h5
    refine fin 6 2 (by norm_num) (by norm_num) (fun i hi => ?_) ?_
    · interval_cases i <;> norm_num <;> linarith
    · rw [sum_range_succ, sum_range_one, min_eq_right (by norm_num; linarith)]
      norm_num
      rcases le_total d (2 / 7) with h7 | h7
      · rw [min_eq_left h7]; linarith
      · rw [min_eq_right h7]; linarith
  rcases le_total d (67 / 220) with h | h7
  · have e1 := (up C.c3 (by norm_num)).1 h
    have e2 := (up C.c2 (by norm_num)).2 h6
    refine fin 9 3 (by norm_num) (by norm_num) (fun i hi => ?_) ?_
    · interval_cases i <;> norm_num <;> linarith
    · rw [sum_range_succ, sum_range_succ, sum_range_one, min_eq_right (by norm_num; linarith),
        min_eq_right (by norm_num; linarith)]
      norm_num
      rcases le_total d (3 / 10) with h7 | h7
      · rw [min_eq_left h7]; linarith
      · rw [min_eq_right h7]; linarith
  rcases le_total d (23 / 60) with h | h8
  · have e1 := (up C.c4 (by norm_num)).1 h
    have e2 := (up C.c3 (by norm_num)).2 h7
    refine fin 2 1 (by norm_num) (by norm_num) (fun i hi => ?_) ?_
    · interval_cases i; norm_num; linarith
    · rw [sum_range_one]
      norm_num
      rcases le_total d (1 / 3) with h7 | h7
      · rw [min_eq_left h7]; linarith
      · rw [min_eq_right h7]; linarith
  rcases le_total d (59 / 140) with h | h9
  · have e1 := (up C.c5 (by norm_num)).1 h
    have e2 := (up C.c4 (by norm_num)).2 h8
    refine fin 4 2 (by norm_num) (by norm_num) (fun i hi => ?_) ?_
    · interval_cases i <;> norm_num <;> linarith
    · rw [sum_range_succ, sum_range_one, min_eq_right (by norm_num; linarith)]
      norm_num
      rcases le_total d (2 / 5) with h7 | h7
      · rw [min_eq_left h7]; linarith
      · rw [min_eq_right h7]; linarith
  rcases le_total d (37 / 84) with h | h10
  · have e1 := (up C.c6 (by norm_num)).1 h
    have e2 := (up C.c5 (by norm_num)).2 h9
    refine fin 6 3 (by norm_num) (by norm_num) (fun i hi => ?_) ?_
    · interval_cases i <;> norm_num <;> linarith
    · rw [sum_range_succ, sum_range_succ, sum_range_one, min_eq_right (by norm_num; linarith),
        min_eq_right (by norm_num; linarith)]
      norm_num
      rcases le_total d (3 / 7) with h7 | h7
      · rw [min_eq_left h7]; linarith
      · rw [min_eq_right h7]; linarith
  · have e2 := (up C.c6 (by norm_num)).2 h10
    refine fin 1 1 (by norm_num) (by norm_num) (fun i hi => ?_) ?_
    · interval_cases i; norm_num; linarith
    · rw [sum_range_one, min_eq_left (by norm_num; linarith)]; norm_num; linarith

end Sharp

/-- `prop:basic-lower`, first assertion. -/
theorem basic_lower {d : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) {n : ℕ} (hn : 1 ≤ n) :
    ∃ A : Finset ℕ, (∀ x ∈ A, 1 ≤ x ∧ (x : ℝ) < d * n) ∧ n ∉ AddSubmonoid.closure (A : Set ℕ) ∧
      n * mPrime n d - 6 ≤ A.card := by
  have hd1 : d ≤ 1 := by linarith
  have key : (n : ℝ) * mPrime n d - 6 ≤ G n (⌈d * n⌉₊ - 1) := by
    have hS := Sharp.envelope_G hn hd hd2
    have hM := mPrime_eq hn hd.le hd1
    rcases le_or_gt (stair (leastPrime n) d) (envelope d) with h | h
    · rcases le_total (d / snd n) (envelope d) with h1 | h1
      · rw [hM, max_eq_left (max_le h1 h)]; linarith
      · rw [hM, max_eq_left (h.trans h1), max_eq_right h1]
        linarith [Sharp.ray_G hn hd (n := n)]
    rcases le_total (d / snd n) (stair (leastPrime n) d) with h1 | h1
    · rw [hM, max_eq_right h1, max_eq_right h.le]
      obtain ⟨hp, hpn⟩ := leastPrime_spec hn
      refine Sharp.stair_G (r := 6) hp hpn hn hd ?_
      -- at most six layers
      have hsel : ¬ (16 ≤ leastPrime n ∧ 2 * ⌊1 / d⌋₊ + 1 ≤ leastPrime n) := fun h2 =>
        absurd (finite_selection hd hd2 h2.1 h2.2) (not_le.mpr h)
      push_cast
      by_cases h16 : 16 ≤ leastPrime n
      · have h3 : (leastPrime n : ℝ) ≤ 2 * ⌊1 / d⌋₊ := by
          exact_mod_cast (by omega : leastPrime n ≤ 2 * ⌊1 / d⌋₊)
        have h4 : (⌊1 / d⌋₊ : ℝ) ≤ 1 / d := Nat.floor_le (by positivity)
        have h5 : ((leastPrime n - 1 : ℕ) : ℝ) ≤ 2 * (1 / d) :=
          ((by exact_mod_cast Nat.sub_le _ _ : ((leastPrime n - 1 : ℕ) : ℝ) ≤ leastPrime n)).trans
            (by linarith)
        have h6 := mul_le_mul_of_nonneg_right h5 hd.le
        rw [mul_assoc, one_div, inv_mul_cancel₀ hd.ne'] at h6
        linarith
      · have h13 : leastPrime n ≤ 13 := by
          by_contra h14
          have : leastPrime n = 14 ∨ leastPrime n = 15 := by omega
          rcases this with h2 | h2 <;> rw [h2] at hp <;> norm_num at hp
        have h3 : ((leastPrime n - 1 : ℕ) : ℝ) ≤ 12 := by
          exact_mod_cast (by omega : leastPrime n - 1 ≤ 12)
        nlinarith
    · rw [hM, max_eq_left h1, max_eq_right (h.le.trans h1)]
      linarith [Sharp.ray_G hn hd (n := n)]
  obtain ⟨A, hA, hc⟩ : ∃ A, GAdm n (⌈d * n⌉₊ - 1) A ∧ A.card = G n (⌈d * n⌉₊ - 1) := by
    have hne : {k | ∃ A, GAdm n (⌈d * n⌉₊ - 1) A ∧ A.card = k}.Nonempty := by
      refine ⟨0, ∅, ⟨by simp, ?_⟩, rfl⟩
      simp only [coe_empty, AddSubmonoid.closure_empty, AddSubmonoid.mem_bot]
      omega
    exact Nat.sSup_mem hne (G_bdd _ _)
  refine ⟨A, fun x hx => ?_, hA.2, by rw [hc]; exact key⟩
  have hx' := mem_Icc.mp (hA.1 hx)
  exact ⟨hx'.1, Nat.lt_ceil.mp (by omega)⟩

/-- `prop:basic-lower`, second assertion; `sharp_lower` is stronger. -/
theorem basic_lower_F {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * finalMainTerm c n - 7 ≤ subsetSumAvoidanceNumber c n := by
  linarith [sharp_lower c hc n hn]

/-! ## `rem:periods` -/

private theorem periodL_eq {d t : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) (ht : envelope d ≤ t)
    {s : Finset ℕ} (hs : ∀ q, q ∈ heavy d t ↔ q ∈ s) : periodL d t = s.lcm id := by
  have hf := heavy_finite hd hd2 ht
  unfold periodL
  rw [dite_eq_left hf]
  congr 1
  ext q
  rw [hf.mem_toFinset, hs]

/-- `c = 3/4`: the minimal period of `Γ_n(c)` is `12`. -/
theorem period_quarter : envelope (1 / 4) = 1 / 20 ∧ periodL (1 / 4) (envelope (1 / 4)) = 12 := by
  have hS : envelope (1 / 4) = 1 / 20 :=
    le_antisymm ((envelope_mono (by norm_num)).trans Window.corners_envelope.c1) Num.S_one_four
  refine ⟨hS, ?_⟩
  rw [periodL_eq (by norm_num) (by norm_num) le_rfl (s := {2, 3, 4}) fun q => ?_]
  · decide
  rw [hS]
  constructor
  · rintro ⟨hq, hw⟩
    by_contra hns
    have h5 : 5 ≤ q := by
      have := hq.two_le
      simp only [mem_insert, mem_singleton] at hns
      omega
    unfold weight at hw
    split_ifs at hw with hp
    · have h1 := stair_anti (d := 1 / 4) (by norm_num) h5 (by norm_num)
      have h2 : stair 5 (1 / 4) = 1 / 20 := by
        unfold stair; norm_num [sum_range_succ, max_def]
      linarith
    · have h5' : (5 : ℝ) ≤ q := by exact_mod_cast h5
      rw [lt_div_iff₀ (by linarith)] at hw
      linarith
  · intro hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · refine ⟨Nat.prime_two.isPrimePow, ?_⟩
      unfold weight stair; norm_num [sum_range_succ, max_def]
    · refine ⟨Nat.prime_three.isPrimePow, ?_⟩
      unfold weight stair; norm_num [sum_range_succ, max_def]
    · refine ⟨⟨2, 2, Nat.prime_two.prime, by norm_num, by norm_num⟩, ?_⟩
      unfold weight stair; norm_num

/-- `c = 3/10`: the minimal period of `Γ_n(c)` is `420`. -/
theorem period_three_tenths :
    envelope (3 / 10) = 3 / 55 ∧ periodL (3 / 10) (envelope (3 / 10)) = 420 := by
  have hS : envelope (3 / 10) = 3 / 55 :=
    le_antisymm ((envelope_mono (by norm_num)).trans Window.corners_envelope.c3) Num.S_three_ten
  refine ⟨hS, ?_⟩
  rw [periodL_eq (by norm_num) (by norm_num) le_rfl (s := {2, 3, 4, 5, 7}) fun q => ?_]
  · decide
  rw [hS]
  constructor
  · rintro ⟨hq, hw⟩
    by_contra hns
    have h2 := hq.two_le
    simp only [mem_insert, mem_singleton] at hns
    unfold weight at hw
    split_ifs at hw with hp
    · have h11 : 11 ≤ q := by
        by_contra hlt
        have : q = 6 ∨ q = 8 ∨ q = 9 ∨ q = 10 := by omega
        rcases this with h | h | h | h <;> rw [h] at hp <;> norm_num at hp
      have h1 := stair_anti (d := 3 / 10) (by norm_num) h11 (by norm_num)
      have h3 : stair 11 (3 / 10) = 3 / 55 := by
        unfold stair; norm_num [sum_range_succ, max_def]
      linarith
    · have h6 : (6 : ℝ) ≤ q := by exact_mod_cast (by omega : 6 ≤ q)
      rw [lt_div_iff₀ (by linarith)] at hw
      linarith
  · intro hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · refine ⟨Nat.prime_two.isPrimePow, ?_⟩
      unfold weight stair; norm_num [sum_range_succ, max_def]
    · refine ⟨Nat.prime_three.isPrimePow, ?_⟩
      unfold weight stair; norm_num [sum_range_succ, max_def]
    · refine ⟨⟨2, 2, Nat.prime_two.prime, by norm_num, by norm_num⟩, ?_⟩
      unfold weight stair; norm_num
    · refine ⟨Nat.prime_five.isPrimePow, ?_⟩
      unfold weight stair; norm_num [sum_range_succ, max_def]
    · refine ⟨(by norm_num : Nat.Prime 7).isPrimePow, ?_⟩
      unfold weight stair; norm_num [sum_range_succ, max_def]

/-! ### The values of `Γ_n(3/10)` (`tab:period-420`) -/

/-- The column of `tab:period-420` to which `n` belongs. -/
def column (n : ℕ) : ℕ :=
  if ¬ 2 ∣ n then 0 else if ¬ 3 ∣ n then 1 else if ¬ 4 ∣ n then 2 else if ¬ 5 ∣ n then 3
  else if ¬ 7 ∣ n then 4 else 5

/-- The coefficients in `tab:period-420`. -/
def columnValue : ℕ → ℝ
  | 0 => 3 / 20
  | 1 => 1 / 10
  | 2 => 3 / 40
  | 3 => 7 / 100
  | 4 => 13 / 210
  | _ => 3 / 55

private theorem value_of {n g p : ℕ} (hn : 0 < n) (hg : 0 < g) (hgn : g ≤ snd n)
    (hg' : snd n = g ∨ (3 / 10 : ℝ) / g ≤ 3 / 55)
    (hp : 2 ≤ p) (hpn : p ≤ leastPrime n) (hp' : leastPrime n = p ∨ stair p (3 / 10) ≤ 3 / 55
      ∨ stair p (3 / 10) ≤ 3 / 10 / snd n) :
    finalMainTerm (3 / 10) n =
      max (3 / 55) (max ((3 / 10 : ℝ) / g) (stair p (3 / 10))) := by
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have h1 : (3 / 10 : ℝ) / snd n ≤ 3 / 10 / g :=
    div_le_div_of_nonneg_left (by norm_num) hgR (by exact_mod_cast hgn)
  have h2 : stair (leastPrime n) (3 / 10) ≤ stair p (3 / 10) :=
    stair_anti hp hpn (by norm_num)
  rw [finalMainTerm_eq (by norm_num) (by norm_num) hn,
    show min (3 / 10 : ℝ) (1 - 3 / 10) = 3 / 10 by norm_num, period_three_tenths.1,
    max_eq_left (by norm_num : (3 / 10 - 1 / 2 : ℝ) ≤ 0), zero_add]
  refine le_antisymm (max_le_max le_rfl (max_le_max h1 h2))
    (max_le (le_max_left _ _) (max_le ?_ ?_))
  · rcases hg' with h | h
    · rw [h]; exact (le_max_left _ _).trans (le_max_right _ _)
    · exact h.trans (le_max_left _ _)
  · rcases hp' with h | h | h
    · rw [h]; exact (le_max_right _ _).trans (le_max_right _ _)
    · exact h.trans (le_max_left _ _)
    · exact h.trans ((le_max_left _ _).trans (le_max_right _ _))

private theorem le_leastPrime {n p : ℕ} (hn : 0 < n)
    (h : ∀ q < p, q.Prime → q ∣ n) : p ≤ leastPrime n := by
  obtain ⟨h1, h2⟩ := leastPrime_spec hn
  by_contra hlt
  exact h2 (h _ (by omega) h1)

private theorem le_snd {n g : ℕ} (hn : 0 < n) (h : ∀ q < g, 0 < q → q ∣ n) : g ≤ snd n := by
  obtain ⟨h1, h2⟩ := snd_spec hn
  by_contra hlt
  exact h2 (h _ (by omega) h1)

/-- The values in `tab:period-420`. -/
theorem three_tenths_value {n : ℕ} (hn : 0 < n) :
    finalMainTerm (3 / 10) n = columnValue (column n) := by
  have s2 : stair 2 (3 / 10) = 3 / 20 := by unfold stair; norm_num [sum_range_succ, max_def]
  have s3 : stair 3 (3 / 10) = 1 / 10 := by unfold stair; norm_num [sum_range_succ, max_def]
  have s5 : stair 5 (3 / 10) = 7 / 100 := by unfold stair; norm_num [sum_range_succ, max_def]
  have s7 : stair 7 (3 / 10) = 13 / 210 := by unfold stair; norm_num [sum_range_succ, max_def]
  have s11 : stair 11 (3 / 10) = 3 / 55 := by unfold stair; norm_num [sum_range_succ, max_def]
  unfold column
  by_cases h2 : 2 ∣ n
  swap
  · have a := le_snd hn (g := 2) fun q h h0 => by interval_cases q; exact one_dvd n
    have b := le_leastPrime hn (p := 2) fun q h hq => absurd hq.two_le (by omega)
    rw [value_of hn (by norm_num) a (.inl (le_antisymm (snd_le hn (by norm_num) h2) a))
      le_rfl b (.inl (le_antisymm (leastPrime_le hn Nat.prime_two h2) b)), s2]
    simp only [h2, not_false_eq_true, ite_true, columnValue]; norm_num
  by_cases h3 : 3 ∣ n
  swap
  · have a := le_snd hn (g := 3) fun q h h0 => by interval_cases q <;> omega
    have b := le_leastPrime hn (p := 3) fun q h hq => by
      have := hq.two_le; interval_cases q; exact h2
    rw [value_of hn (by norm_num) a (.inl (le_antisymm (snd_le hn (by norm_num) h3) a))
      (by norm_num) b (.inl (le_antisymm (leastPrime_le hn Nat.prime_three h3) b)), s3]
    simp only [h2, h3, not_false_eq_true, not_true_eq_false, ite_true, ite_false, columnValue]
    norm_num
  have b5 := le_leastPrime hn (p := 5) fun q h hq => by
    have := hq.two_le
    interval_cases q
    · exact h2
    · exact h3
    · norm_num at hq
  by_cases h4 : 4 ∣ n
  swap
  · have a := le_snd hn (g := 4) fun q h h0 => by interval_cases q <;> omega
    have e := le_antisymm (snd_le hn (by norm_num) h4) a
    rw [value_of hn (by norm_num) a (.inl e) (by norm_num) b5
      (.inr (.inr (by rw [s5, e]; norm_num))), s5]
    simp only [h2, h3, h4, not_false_eq_true, not_true_eq_false, ite_true, ite_false, columnValue]
    norm_num
  by_cases h5 : 5 ∣ n
  swap
  · have a := le_snd hn (g := 5) fun q h h0 => by interval_cases q <;> omega
    rw [value_of hn (by norm_num) a (.inl (le_antisymm (snd_le hn (by norm_num) h5) a))
      (by norm_num) b5 (.inl (le_antisymm (leastPrime_le hn Nat.prime_five h5) b5)), s5]
    simp only [h2, h3, h4, h5, not_false_eq_true, not_true_eq_false, ite_true, ite_false,
      columnValue]
    norm_num
  have a := le_snd hn (g := 6) fun q h h0 => by interval_cases q <;> omega
  by_cases h7 : 7 ∣ n
  swap
  · have b := le_leastPrime hn (p := 7) fun q h hq => by
      have := hq.two_le
      interval_cases q <;> omega
    rw [value_of hn (by norm_num) a (.inr (by norm_num)) (by norm_num) b
      (.inl (le_antisymm (leastPrime_le hn (by norm_num) h7) b)), s7]
    simp only [h2, h3, h4, h5, h7, not_false_eq_true, not_true_eq_false, ite_true, ite_false,
      columnValue]
    norm_num
  · have b := le_leastPrime hn (p := 11) fun q h hq => by
      have := hq.two_le
      interval_cases q <;> first | omega | (norm_num at hq)
    rw [value_of hn (by norm_num) a (.inr (by norm_num)) (by norm_num) b
      (.inr (.inl s11.le)), s11]
    simp only [h2, h3, h4, h5, h7, not_true_eq_false, ite_false, columnValue]
    norm_num

set_option maxRecDepth 10000 in
/-- The frequencies in `tab:period-420`: among `n = 1, …, 420` the six values are taken
`210, 140, 35, 28, 6, 1` times. -/
theorem three_tenths_count :
    (∀ i < 6, ((Icc 1 420).filter fun n => finalMainTerm (3 / 10) n = columnValue i).card =
      [210, 140, 35, 28, 6, 1].getD i 0) := by
  have inj : ∀ i < 6, ∀ j < 6, columnValue i = columnValue j → i = j := by
    intro i hi j hj h
    interval_cases i <;> interval_cases j <;> first | rfl | (norm_num [columnValue] at h)
  have hc : ∀ n, column n < 6 := fun n => by unfold column; split_ifs <;> norm_num
  intro i hi
  have : ((Icc 1 420).filter fun n => finalMainTerm (3 / 10) n = columnValue i) =
      (Icc 1 420).filter fun n => column n = i := by
    refine filter_congr fun n hn => ?_
    rw [three_tenths_value (mem_Icc.mp hn).1]
    exact ⟨inj _ (hc n) _ hi, fun h => by rw [h]⟩
  rw [this]
  interval_cases i <;> decide +kernel

end Erdos361.Paper
end

run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Paper.basic_lower
run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Paper.period_quarter
run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Paper.period_three_tenths
run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Paper.three_tenths_value
run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Paper.three_tenths_count
