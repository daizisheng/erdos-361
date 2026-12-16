import Erdos361.Paper.Selection
import Erdos361.Entry.Reflection
import Erdos361.Entry.Lower
import Erdos361.Entry.Unified.LowerBound

/-!
# App. C: the ray and the interval staircases

* `Loss c d n M`: `F_c(n) ≥ nM - 1` if `c = d`, and `F_c(n) ≥ n(c - 1/2 + M) - 2` if `c = 1 - d`;
* `loss_of_G`: a set of integers `x < dn` with at least `nM - 1` elements, admissible for repeated
  sums, gives `Loss` (reflection);
* `ray_loss`, `band_loss`: the ray and a staircase with one band;
* `bandSet`: the integers `x` with `x/n ∈ U_k`, with some endpoints restored;
* `envelope_loss`: Case 2, and the whole interval staircase.
-/

set_option autoImplicit false
noncomputable section
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations Erdos361.Entry Finset
namespace Erdos361.Paper.Sharp

structure Loss (c d : ℝ) (n : ℕ) (M : ℝ) : Prop where
  low : c = d → n * M - 1 ≤ F n ⌊c * n⌋₊
  high : c = 1 - d → n * (c - 1 / 2 + M) - 2 ≤ F n ⌊c * n⌋₊

theorem Loss.mono {c d : ℝ} {n : ℕ} {M M' : ℝ} (h : Loss c d n M) (hM : M' ≤ M) :
    Loss c d n M' := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have := mul_le_mul_of_nonneg_left hM hn
  exact ⟨fun e => by linarith [h.low e], fun e => by have := h.high e; nlinarith⟩

theorem loss_of_G {c d : ℝ} {n : ℕ} {M : ℝ} (hn : 0 < n) (hc : 0 < c) (hd : 0 < d)
    (hd2 : d ≤ 1 / 2) (h : n * M - 1 ≤ G n (⌈d * n⌉₊ - 1)) : Loss c d n M := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hm1 : (⌊c * n⌋₊ : ℝ) ≤ c * n := Nat.floor_le (by positivity)
  have hm2 : c * n < ⌊c * n⌋₊ + 1 := Nat.lt_floor_add_one _
  constructor
  · rintro rfl
    have h1 : ⌈c * n⌉₊ - 1 ≤ ⌊c * n⌋₊ := by have := Nat.ceil_le_floor_add_one (c * n); omega
    have h2 : (G n (⌈c * n⌉₊ - 1) : ℝ) ≤ F n ⌊c * n⌋₊ := by
      exact_mod_cast (G_mono n h1).trans (G_le_F n _)
    linarith
  · intro e
    set m := ⌊c * n⌋₊ with hm
    have hmn : m < n := by
      have : (m : ℝ) < n := hm1.trans_lt (by nlinarith)
      exact_mod_cast this
    have hm3 : n ≤ 2 * m + 1 := by
      have : (n : ℝ) < 2 * m + 2 := by nlinarith
      have : n < 2 * m + 2 := by exact_mod_cast this
      omega
    have h1 : ⌈d * n⌉₊ ≤ n - m := by
      refine Nat.ceil_le.mpr ?_
      rw [Nat.cast_sub hmn.le]; nlinarith
    have h2 := G_reflect hm3 hmn
    have h3 := G_mono n (show ⌈d * n⌉₊ - 1 ≤ n - m - 1 by omega)
    have h4 := G_le_F n m
    have h5 : m + G n (⌈d * n⌉₊ - 1) ≤ F n m + n / 2 := by omega
    have h6 : (m : ℝ) + G n (⌈d * n⌉₊ - 1) ≤ F n m + ((n / 2 : ℕ) : ℝ) := by exact_mod_cast h5
    have h7 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := Nat.cast_div_le
    nlinarith

/-- `#{x ≤ ⌈y⌉ - 1 : g ∣ x} ≥ y/g - 1`. -/
theorem ray_loss {c d : ℝ} {n : ℕ} (hn : 0 < n) (hc : 0 < c) (hd : 0 < d) (hd2 : d ≤ 1 / 2) :
    Loss c d n (d / snd n) := by
  refine loss_of_G hn hc hd hd2 ?_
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

/-- One band `(1/(k+2), 1/(k+1))`, cut at `d`. -/
theorem band_loss (k : ℕ) {c d : ℝ} {n : ℕ} (hn : 0 < n) (hc : 0 < c) (hd : 0 < d)
    (hd2 : d ≤ 1 / 2) : Loss c d n (min d (1 / ((k : ℝ) + 1)) - 1 / ((k : ℝ) + 2)) := by
  refine loss_of_G hn hc hd hd2 ?_
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  set y : ℝ := min d (1 / ((k : ℝ) + 1)) * n with hy
  have hy0 : 0 < y := mul_pos (lt_min hd (by positivity)) hnR
  set K := ⌈d * n⌉₊ - 1 with hK
  have hKpos : 0 < ⌈d * n⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hsub : Ioc ⌊(1 / ((k : ℝ) + 2)) * n⌋₊ (⌈y⌉₊ - 1) ⊆ gammaSet k n K := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hx
    have h1' := (Nat.floor_lt (by positivity)).mp h1
    have h2' : (x : ℝ) < y := by
      have : x < ⌈y⌉₊ := by omega
      exact Nat.lt_ceil.mp this
    have h3 : (x : ℝ) < d * n := h2'.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hnR.le)
    refine mem_gammaSet.mpr ⟨⟨by omega, ?_⟩, ?_⟩
    · have := Nat.lt_ceil.mpr h3; omega
    · simp only [gamma, Set.mem_iUnion, Set.mem_Ioo]
      refine ⟨0, ?_, ?_⟩
      · rw [Nat.cast_zero, zero_add, lt_div_iff₀ hnR]; exact h1'
      · rw [Nat.cast_zero, zero_add, div_lt_iff₀ hnR]
        exact h2'.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hnR.le)
  have h1 := (card_le_card hsub).trans (le_G (gammaSet_gAdm k hn K))
  rw [Nat.card_Ioc] at h1
  have h2 : ⌈y⌉₊ ≤ G n K + ⌊(1 / ((k : ℝ) + 2)) * n⌋₊ + 1 := by omega
  have h3 : (⌈y⌉₊ : ℝ) ≤ G n K + ⌊(1 / ((k : ℝ) + 2)) * n⌋₊ + 1 := by exact_mod_cast h2
  have h4 : (⌊(1 / ((k : ℝ) + 2)) * n⌋₊ : ℝ) ≤ 1 / ((k : ℝ) + 2) * n := Nat.floor_le (by positivity)
  have h5 := Nat.le_ceil y
  have e : (n : ℝ) * (min d (1 / ((k : ℝ) + 1)) - 1 / ((k : ℝ) + 2)) =
      y - 1 / ((k : ℝ) + 2) * n := by rw [hy]; ring
  rw [e]; linarith

/-! ## Several bands, with endpoints -/

/-- Integers with `x/n ∈ U_k`, right endpoints of index in `R`, and the left endpoints of index
greater than `(k+1)/2`. -/
def bandSet (k n m : ℕ) (R : Finset ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun x => ∃ j, (k * x < j * n ∧ j * n < (k + 1) * x) ∨
    (k * x = j * n ∧ j ∈ R) ∨ ((k + 1) * x = j * n ∧ k + 1 < 2 * j)) (Classical.decPred _) (Icc 1 m)

theorem mem_bandSet {k n m x : ℕ} {R : Finset ℕ} : x ∈ bandSet k n m R ↔ (1 ≤ x ∧ x ≤ m) ∧
    ∃ j, (k * x < j * n ∧ j * n < (k + 1) * x) ∨ (k * x = j * n ∧ j ∈ R) ∨
      ((k + 1) * x = j * n ∧ k + 1 < 2 * j) := by
  classical
  simp only [bandSet, mem_filter, mem_Icc]

theorem bandSet_fAdm {k n m : ℕ} (hk : 0 < k) (hn : 0 < n) (hm : m < n) {R : Finset ℕ}
    (hR : ∀ I ⊆ R, ∑ i ∈ I, i ≠ k) : FAdm n m (bandSet k n m R) := by
  refine ⟨fun x hx => mem_Icc.mpr (mem_bandSet.mp hx).1, ?_⟩
  rintro ⟨B, hB, hs⟩
  have hpos : ∀ x ∈ B, 1 ≤ x ∧ x ≤ m := fun x hx => (mem_bandSet.mp (hB hx)).1
  have hex := fun x (hx : x ∈ B) => (mem_bandSet.mp (hB hx)).2
  choose! f hf using hex
  have e1 : ∑ x ∈ B, k * x = k * n := by rw [← mul_sum, hs]
  have e2 : ∑ x ∈ B, (k + 1) * x = (k + 1) * n := by rw [← mul_sum, hs]
  have e3 : ∑ x ∈ B, f x * n = (∑ x ∈ B, f x) * n := (sum_mul _ _ _).symm
  have l1 : ∀ x ∈ B, k * x ≤ f x * n := fun x hx => by
    have := hpos x hx
    rcases hf x hx with h | h | h
    · exact h.1.le
    · exact h.1.le
    · rw [← h.1]; exact Nat.mul_le_mul_right x (by omega)
  have l2 : ∀ x ∈ B, f x * n ≤ (k + 1) * x := fun x hx => by
    rcases hf x hx with h | h | h
    · exact h.2.le
    · rw [← h.1]; exact Nat.mul_le_mul_right x (by omega)
    · exact h.1.ge
  have s1 := sum_le_sum l1
  have s2 := sum_le_sum l2
  rw [e1, e3] at s1
  rw [e2, e3] at s2
  have t1 := Nat.le_of_mul_le_mul_right s1 hn
  have t2 := Nat.le_of_mul_le_mul_right s2 hn
  rcases (by omega : ∑ x ∈ B, f x = k ∨ ∑ x ∈ B, f x = k + 1) with hT | hT
  · -- all elements are right endpoints
    have heq := (sum_eq_sum_iff_of_le l1).mp (by rw [e1, e3, hT])
    refine hR (B.image f) (fun i hi => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
      have h0 := heq x hx
      have := hpos x hx
      rcases hf x hx with h | h | h
      · exact absurd h0 h.1.ne
      · exact h.2
      · have h1 := h.1
        rw [← h0, add_mul] at h1; omega
    · rw [sum_image, hT]
      intro x hx y hy hxy
      have h1 := heq x hx
      rw [hxy, ← heq y hy] at h1
      exact Nat.eq_of_mul_eq_mul_left hk h1
  · -- all elements are left endpoints
    have heq := (sum_eq_sum_iff_of_le l2).mp (by rw [e2, e3, hT])
    have hbig : ∀ x ∈ B, k + 1 < 2 * f x := fun x hx => by
      have h0 := heq x hx
      have := hpos x hx
      rcases hf x hx with h | h | h
      · exact absurd h0 h.2.ne
      · have h1 := h.1
        rw [h0, add_mul] at h1; omega
      · exact h.2
    rcases lt_or_ge 1 B.card with hc | hc
    · obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hc
      have : f x + f y ≤ ∑ i ∈ B, f i := by
        rw [← sum_pair hxy]
        exact sum_le_sum_of_subset (by
          intro z hz; rcases mem_insert.mp hz with rfl | hz
          · exact hx
          · rw [mem_singleton.mp hz]; exact hy)
      have := hbig x hx
      have := hbig y hy
      omega
    · obtain ⟨x, hx⟩ := card_le_one_iff_subset_singleton.mp hc
      rcases subset_singleton_iff.mp hx with rfl | rfl
      · simp at hT
      · rw [sum_singleton] at hs
        have := hpos x (mem_singleton_self x)
        omega

/-- `#{x ∈ A : x ≤ t}`. -/
def cnt (A : Finset ℕ) (t : ℕ) : ℕ := (A.filter (· ≤ t)).card

theorem cnt_le (A : Finset ℕ) (t : ℕ) : cnt A t ≤ A.card := card_le_card (filter_subset _ _)

theorem cnt_step {A : Finset ℕ} {t a b : ℕ} (h1 : t ≤ a) (h2 : a ≤ b)
    (h : ∀ x, a < x → x ≤ b → x ∈ A) : cnt A t + (b - a) ≤ cnt A b := by
  have hd : Disjoint (A.filter (· ≤ t)) (Ioc a b) := disjoint_left.mpr fun x hx hx' => by
    have := (mem_filter.mp hx).2
    have := (mem_Ioc.mp hx').1
    omega
  unfold cnt
  rw [← Nat.card_Ioc, ← card_union_of_disjoint hd]
  refine card_le_card (union_subset (fun x hx => ?_) fun x hx => ?_)
  · have := mem_filter.mp hx
    exact mem_filter.mpr ⟨this.1, by omega⟩
  · have := mem_Ioc.mp hx
    exact mem_filter.mpr ⟨h x this.1 this.2, this.2⟩

/-- Membership from an explicit index. -/
theorem mem_of_index {k n m x : ℕ} {R : Finset ℕ} (j : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ m)
    (h : (k * x < j * n ∧ j * n < (k + 1) * x) ∨ (k * x = j * n ∧ j ∈ R) ∨
      ((k + 1) * x = j * n ∧ k + 1 < 2 * j)) : x ∈ bandSet k n m R :=
  mem_bandSet.mpr ⟨⟨h1, h2⟩, j, h⟩

/-- A strict band, or one with its right endpoint of index in `R`. -/
theorem mem_right {k n m q : ℕ} {R : Finset ℕ} (hnq : n = k * q) (j : ℕ) {x : ℕ}
    (h1 : j * n / (k + 1) < x) (h2 : x ≤ m) (h3 : x < j * q ∨ (x = j * q ∧ j ∈ R)) (hk : 0 < k) :
    x ∈ bandSet k n m R := by
  have h4 := (Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1)).mp h1
  have e : j * n = k * (j * q) := by rw [hnq]; ring
  refine mem_of_index j (Nat.zero_lt_of_lt h1) h2 ?_
  rcases h3 with h3 | ⟨h3, hj⟩
  · left; exact ⟨by rw [e]; exact Nat.mul_lt_mul_of_pos_left h3 hk, by rwa [mul_comm (k + 1) x]⟩
  · right; left; exact ⟨by rw [e, h3], hj⟩

/-- A band with its left endpoint. -/
theorem mem_left {k n m q : ℕ} {R : Finset ℕ} (hnq : n = k * q) (j : ℕ) {x : ℕ}
    (hj2 : k + 1 < 2 * j) (hx : 1 ≤ x)
    (h1 : (j * n - 1) / (k + 1) < x) (h2 : x ≤ m) (h3 : x < j * q ∨ (x = j * q ∧ j ∈ R))
    (hk : 0 < k) : x ∈ bandSet k n m R := by
  have h4 := (Nat.div_lt_iff_lt_mul (by omega : 0 < k + 1)).mp h1
  by_cases he : (k + 1) * x = j * n
  · exact mem_of_index j hx h2 (Or.inr (Or.inr ⟨he, hj2⟩))
  · refine mem_right hnq j ?_ h2 h3 hk
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    rw [mul_comm (k + 1) x] at he
    omega

/-! ## The seven counts

`n = kq`; the bands are `(jn/(k+1), jq)`.  In each statement `x` is the count. -/

private theorem sums {k : ℕ} {R : Finset ℕ} (h : ∀ I ∈ R.powerset, ∑ i ∈ I, i ≠ k) :
    ∀ I ⊆ R, ∑ i ∈ I, i ≠ k := fun I hI => h I (mem_powerset.mpr hI)

/-- `k = 5`, cutoff in the second band or just above it. -/
theorem count5_low {q n m : ℕ} (hq : 0 < q) (hn : n = 5 * q) (h1 : n ≤ 3 * m + 2) (h2 : m < n) :
    q + min m (2 * q) ≤ F n m + n / 6 + 2 * n / 6 := by
  have hA := le_F (bandSet_fAdm (k := 5) (m := m) (R := {1, 2}) (by norm_num) (by omega) h2
    (sums (by decide)))
  set A := bandSet 5 n m {1, 2} with hAd
  have s1 : cnt A 0 + (1 * q - 1 * n / (5 + 1)) ≤ cnt A (1 * q) := cnt_step (by omega) (by omega)
    fun x a b => mem_right hn 1 a (by omega) (by simp; omega) (by norm_num)
  have s2 : cnt A (1 * q) + (min m (2 * q) - 2 * n / (5 + 1)) ≤ cnt A (min m (2 * q)) :=
    cnt_step (by omega) (by omega)
      fun x a b => mem_right hn 2 a (by omega) (by simp; omega) (by norm_num)
  have := cnt_le A (min m (2 * q))
  omega

theorem count5_high {q n m : ℕ} (hq : 0 < q) (hn : n = 5 * q) (h1 : n ≤ 2 * m + 1) (h2 : m < n) :
    3 * q + min m (3 * q - 1) ≤ F n m + n / 6 + 2 * n / 6 + n / 2 := by
  have hA := le_F (bandSet_fAdm (k := 5) (m := m) (R := {1, 2}) (by norm_num) (by omega) h2
    (sums (by decide)))
  set A := bandSet 5 n m {1, 2} with hAd
  have s1 : cnt A 0 + (1 * q - 1 * n / (5 + 1)) ≤ cnt A (1 * q) := cnt_step (by omega) (by omega)
    fun x a b => mem_right hn 1 a (by omega) (by simp; omega) (by norm_num)
  have s2 : cnt A (1 * q) + (2 * q - 2 * n / (5 + 1)) ≤ cnt A (2 * q) :=
    cnt_step (by omega) (by omega)
      fun x a b => mem_right hn 2 a (by omega) (by simp; omega) (by norm_num)
  have s3 : cnt A (2 * q) + (min m (3 * q - 1) - 3 * n / (5 + 1)) ≤ cnt A (min m (3 * q - 1)) :=
    cnt_step (by omega) (by omega)
      fun x a b => mem_right hn 3 a (by omega) (by simp; omega) (by norm_num)
  have := cnt_le A (min m (3 * q - 1))
  have : 3 * n / (5 + 1) = n / 2 := by omega
  omega

/-- `k = 7`, cutoff at the second band. -/
theorem count7_two {q n m : ℕ} (_hq : 0 < q) (hn : n = 7 * q) (h1 : n ≤ 4 * m + 3) (h2 : m < n) :
    q + min m (2 * q) ≤ F n m + n / 8 + 2 * n / 8 := by
  have hA := le_F (bandSet_fAdm (k := 7) (m := m) (R := {1, 2, 3}) (by norm_num) (by omega) h2
    (sums (by decide)))
  set A := bandSet 7 n m {1, 2, 3} with hAd
  have s1 : cnt A 0 + (1 * q - 1 * n / (7 + 1)) ≤ cnt A (1 * q) := cnt_step (by omega) (by omega)
    fun x a b => mem_right hn 1 a (by omega) (by simp; omega) (by norm_num)
  have s2 : cnt A (1 * q) + (min m (2 * q) - 2 * n / (7 + 1)) ≤ cnt A (min m (2 * q)) :=
    cnt_step (by omega) (by omega)
      fun x a b => mem_right hn 2 a (by omega) (by simp; omega) (by norm_num)
  have := cnt_le A (min m (2 * q))
  omega

/-- `k = 7`, cutoff at the third band. -/
theorem count7_three {q n m : ℕ} (hq : 0 < q) (hn : n = 7 * q) (h1 : 3 * n ≤ 8 * m + 7)
    (h2 : m < n) : 3 * q + min m (3 * q) ≤ F n m + n / 8 + 2 * n / 8 + 3 * n / 8 := by
  have hA := le_F (bandSet_fAdm (k := 7) (m := m) (R := {1, 2, 3}) (by norm_num) (by omega) h2
    (sums (by decide)))
  set A := bandSet 7 n m {1, 2, 3} with hAd
  have s1 : cnt A 0 + (1 * q - 1 * n / (7 + 1)) ≤ cnt A (1 * q) := cnt_step (by omega) (by omega)
    fun x a b => mem_right hn 1 a (by omega) (by simp; omega) (by norm_num)
  have s2 : cnt A (1 * q) + (2 * q - 2 * n / (7 + 1)) ≤ cnt A (2 * q) :=
    cnt_step (by omega) (by omega)
      fun x a b => mem_right hn 2 a (by omega) (by simp; omega) (by norm_num)
  have s3 : cnt A (2 * q) + (min m (3 * q) - 3 * n / (7 + 1)) ≤ cnt A (min m (3 * q)) :=
    cnt_step (by omega) (by omega)
      fun x a b => mem_right hn 3 a (by omega) (by simp; omega) (by norm_num)
  have := cnt_le A (min m (3 * q))
  omega

theorem count7_four {q n m : ℕ} (hq : 0 < q) (hn : n = 7 * q) (h1 : n ≤ 2 * m + 1) (h2 : m < n) :
    6 * q + min m (4 * q - 1) ≤ F n m + n / 8 + 2 * n / 8 + 3 * n / 8 + n / 2 := by
  have hA := le_F (bandSet_fAdm (k := 7) (m := m) (R := {1, 2, 3}) (by norm_num) (by omega) h2
    (sums (by decide)))
  set A := bandSet 7 n m {1, 2, 3} with hAd
  have s1 : cnt A 0 + (1 * q - 1 * n / (7 + 1)) ≤ cnt A (1 * q) := cnt_step (by omega) (by omega)
    fun x a b => mem_right hn 1 a (by omega) (by simp; omega) (by norm_num)
  have s2 : cnt A (1 * q) + (2 * q - 2 * n / (7 + 1)) ≤ cnt A (2 * q) :=
    cnt_step (by omega) (by omega)
      fun x a b => mem_right hn 2 a (by omega) (by simp; omega) (by norm_num)
  have s3 : cnt A (2 * q) + (3 * q - 3 * n / (7 + 1)) ≤ cnt A (3 * q) :=
    cnt_step (by omega) (by omega)
      fun x a b => mem_right hn 3 a (by omega) (by simp; omega) (by norm_num)
  have s4 : cnt A (3 * q) + (min m (4 * q - 1) - 4 * n / (7 + 1)) ≤ cnt A (min m (4 * q - 1)) :=
    cnt_step (by omega) (by omega)
      fun x a b => mem_right hn 4 a (by omega) (by simp; omega) (by norm_num)
  have := cnt_le A (min m (4 * q - 1))
  have : 4 * n / (7 + 1) = n / 2 := by omega
  omega

theorem count7_five {q n m : ℕ} (hq : 0 < q) (hn : n = 7 * q) (h1 : 5 * n ≤ 8 * m + 8)
    (h2 : m < n) : 10 * q + min m (5 * q - 1) ≤ F n m + n / 8 + 2 * n / 8 + n + n / 2 := by
  have hA := le_F (bandSet_fAdm (k := 7) (m := m) (R := {1, 2, 3}) (by norm_num) (by omega) h2
    (sums (by decide)))
  set A := bandSet 7 n m {1, 2, 3} with hAd
  have s1 : cnt A 0 + (1 * q - 1 * n / (7 + 1)) ≤ cnt A (1 * q) := cnt_step (by omega) (by omega)
    fun x a b => mem_right hn 1 a (by omega) (by simp; omega) (by norm_num)
  have s2 : cnt A (1 * q) + (2 * q - 2 * n / (7 + 1)) ≤ cnt A (2 * q) :=
    cnt_step (by omega) (by omega)
      fun x a b => mem_right hn 2 a (by omega) (by simp; omega) (by norm_num)
  have s3 : cnt A (2 * q) + (3 * q - 3 * n / (7 + 1)) ≤ cnt A (3 * q) :=
    cnt_step (by omega) (by omega)
      fun x a b => mem_right hn 3 a (by omega) (by simp; omega) (by norm_num)
  have s4 : cnt A (3 * q) + (4 * q - 1 - 4 * n / (7 + 1)) ≤ cnt A (4 * q - 1) :=
    cnt_step (by omega) (by omega)
      fun x a b => mem_right hn 4 a (by omega) (by simp; omega) (by norm_num)
  have s5 : cnt A (4 * q - 1) + (min m (5 * q - 1) - (5 * n - 1) / (7 + 1)) ≤
      cnt A (min m (5 * q - 1)) :=
    cnt_step (by omega) (by omega)
      fun x a b => mem_left hn 5 (by norm_num) (by omega) a (by omega) (by simp; omega) (by norm_num)
  have := cnt_le A (min m (5 * q - 1))
  have : 4 * n / (7 + 1) = n / 2 := by omega
  have : 3 * n / (7 + 1) + (5 * n - 1) / (7 + 1) + 1 ≤ n := by omega
  omega

/-- `k = 10`, cutoff at the third band. -/
theorem count10_three {q n m : ℕ} (hq : 0 < q) (hn : n = 10 * q) (h1 : 3 * n ≤ 11 * m + 10)
    (h2 : m < n) : 3 * q + min m (3 * q) ≤ F n m + n / 11 + 2 * n / 11 + 3 * n / 11 := by
  have hA := le_F (bandSet_fAdm (k := 10) (m := m) (R := {1, 2, 3}) (by norm_num) (by omega) h2
    (sums (by decide)))
  set A := bandSet 10 n m {1, 2, 3} with hAd
  have s1 : cnt A 0 + (1 * q - 1 * n / (10 + 1)) ≤ cnt A (1 * q) := cnt_step (by omega) (by omega)
    fun x a b => mem_right hn 1 a (by omega) (by simp; omega) (by norm_num)
  have s2 : cnt A (1 * q) + (2 * q - 2 * n / (10 + 1)) ≤ cnt A (2 * q) :=
    cnt_step (by omega) (by omega)
      fun x a b => mem_right hn 2 a (by omega) (by simp; omega) (by norm_num)
  have s3 : cnt A (2 * q) + (min m (3 * q) - 3 * n / (10 + 1)) ≤ cnt A (min m (3 * q)) :=
    cnt_step (by omega) (by omega)
      fun x a b => mem_right hn 3 a (by omega) (by simp; omega) (by norm_num)
  have := cnt_le A (min m (3 * q))
  omega

theorem count10_seven {q n m : ℕ} (hq : 0 < q) (hn : n = 10 * q) (h1 : 7 * n ≤ 11 * m + 11)
    (h2 : m < n) :
    21 * q + min m (7 * q - 1) ≤ F n m + n / 11 + 2 * n / 11 + 3 * n / 11 + 2 * n := by
  have hA := le_F (bandSet_fAdm (k := 10) (m := m) (R := {1, 2, 5, 6}) (by norm_num) (by omega) h2
    (sums (by decide)))
  set A := bandSet 10 n m {1, 2, 5, 6} with hAd
  have s1 : cnt A 0 + (1 * q - 1 * n / (10 + 1)) ≤ cnt A (1 * q) := cnt_step (by omega) (by omega)
    fun x a b => mem_right hn 1 a (by omega) (by simp; omega) (by norm_num)
  have s2 : cnt A (1 * q) + (2 * q - 2 * n / (10 + 1)) ≤ cnt A (2 * q) :=
    cnt_step (by omega) (by omega)
      fun x a b => mem_right hn 2 a (by omega) (by simp; omega) (by norm_num)
  have s3 : cnt A (2 * q) + (3 * q - 1 - 3 * n / (10 + 1)) ≤ cnt A (3 * q - 1) :=
    cnt_step (by omega) (by omega)
      fun x a b => mem_right hn 3 a (by omega) (by simp; omega) (by norm_num)
  have s4 : cnt A (3 * q - 1) + (4 * q - 1 - 4 * n / (10 + 1)) ≤ cnt A (4 * q - 1) :=
    cnt_step (by omega) (by omega)
      fun x a b => mem_right hn 4 a (by omega) (by simp; omega) (by norm_num)
  have s5 : cnt A (4 * q - 1) + (5 * q - 5 * n / (10 + 1)) ≤ cnt A (5 * q) :=
    cnt_step (by omega) (by omega)
      fun x a b => mem_right hn 5 a (by omega) (by simp; omega) (by norm_num)
  have s6 : cnt A (5 * q) + (6 * q - (6 * n - 1) / (10 + 1)) ≤ cnt A (6 * q) :=
    cnt_step (by omega) (by omega)
      fun x a b => mem_left hn 6 (by norm_num) (by omega) a (by omega) (by simp; omega) (by norm_num)
  have s7 : cnt A (6 * q) + (min m (7 * q - 1) - (7 * n - 1) / (10 + 1)) ≤
      cnt A (min m (7 * q - 1)) :=
    cnt_step (by omega) (by omega)
      fun x a b => mem_left hn 7 (by norm_num) (by omega) a (by omega) (by simp; omega) (by norm_num)
  have := cnt_le A (min m (7 * q - 1))
  have : 4 * n / (10 + 1) + (7 * n - 1) / (10 + 1) + 1 ≤ n := by omega
  have : 5 * n / (10 + 1) + (6 * n - 1) / (10 + 1) + 1 ≤ n := by omega
  omega

/-! ## The whole interval staircase -/

private theorem env_le {D B d : ℝ} (hD : envelope D ≤ B) (h0 : 0 ≤ D) :
    (d ≤ D → envelope d ≤ B) ∧ (D ≤ d → envelope d ≤ d - (D - B)) :=
  ⟨fun h => (envelope_mono h).trans hD, fun h => by linarith [Num.envelope_lip h0 h]⟩

/-- The first `i` terms of `P_p(d)`. -/
private theorem stair_ge {p i : ℕ} (hi : i ≤ p - 1) (d : ℝ) :
    (∑ j ∈ range i, (d - (j : ℝ) / ((p - 1 : ℕ) : ℝ))) / p ≤ stair p d := by
  unfold stair
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg p)
  exact (sum_le_sum fun _ _ => le_max_right _ _).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono hi) fun _ _ _ => le_max_left _ _)

private theorem nat_div_le (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := Nat.cast_div_le

/-- What the counts need about `m = ⌊cn⌋`. -/
private theorem floor_facts {c : ℝ} {n : ℕ} (hn : 0 < n) (hc : 0 < c) (hc1 : c < 1) :
    ⌊c * n⌋₊ < n ∧ (⌊c * n⌋₊ : ℝ) ≤ c * n ∧ c * n < ⌊c * n⌋₊ + 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (⌊c * n⌋₊ : ℝ) ≤ c * n := Nat.floor_le (by positivity)
  exact ⟨by exact_mod_cast h1.trans_lt (by nlinarith : c * n < n), h1, Nat.lt_floor_add_one _⟩

private theorem loss_five {c d : ℝ} {n : ℕ} (hn : 0 < n) (h5 : 5 ∣ n) (h1 : 23 / 60 ≤ d)
    (h2 : d ≤ 59 / 140) (e1 : envelope d ≤ 1 / 10) (e2 : envelope d ≤ d - 3 / 10) :
    Loss c d n (envelope d) := by
  obtain ⟨q, hq⟩ := h5
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hqR : (n : ℝ) = 5 * q := by exact_mod_cast hq
  have a1 := mul_le_mul_of_nonneg_left e1 hnR.le
  have a2 := mul_le_mul_of_nonneg_left e2 hnR.le
  have f1 := nat_div_le n 6
  have f2 := nat_div_le (2 * n) 6
  have f3 := nat_div_le n 2
  push_cast at f1 f2 f3
  constructor
  · rintro rfl
    obtain ⟨g1, g2, g3⟩ := floor_facts hn (by linarith) (by linarith : c < 1)
    set m := ⌊c * n⌋₊
    have b1 : (n : ℝ) < 3 * m + 3 := by nlinarith
    have b1' : n < 3 * m + 3 := by exact_mod_cast b1
    have H := count5_low (by omega) hq (by omega) g1
    rcases le_total m (2 * q) with h | h
    · rw [min_eq_left h] at H
      have H' : (q : ℝ) + m ≤ F n m + (n / 6 : ℕ) + (2 * n / 6 : ℕ) := by exact_mod_cast H
      linarith
    · rw [min_eq_right h] at H
      have H' : (q : ℝ) + 2 * q ≤ F n m + (n / 6 : ℕ) + (2 * n / 6 : ℕ) := by exact_mod_cast H
      linarith
  · rintro rfl
    obtain ⟨g1, g2, g3⟩ := floor_facts hn (by linarith) (by linarith : 1 - d < 1)
    set m := ⌊(1 - d) * n⌋₊
    have b1 : (n : ℝ) < 2 * m + 2 := by nlinarith
    have b1' : n < 2 * m + 2 := by exact_mod_cast b1
    have H := count5_high (by omega) hq (by omega) g1
    rcases le_or_gt m (3 * q - 1) with h | h
    · rw [min_eq_left h] at H
      have H' : 3 * (q : ℝ) + m ≤ F n m + (n / 6 : ℕ) + (2 * n / 6 : ℕ) + (n / 2 : ℕ) := by
        exact_mod_cast H
      linarith
    · rw [min_eq_right h.le] at H
      have H' : 3 * (q : ℝ) + 3 * q ≤ F n m + (n / 6 : ℕ) + (2 * n / 6 : ℕ) + (n / 2 : ℕ) + 1 := by
        exact_mod_cast (by omega :
          3 * q + 3 * q ≤ F n m + n / 6 + 2 * n / 6 + n / 2 + 1)
      linarith

private theorem loss_seven {c d : ℝ} {n : ℕ} (hn : 0 < n) (h7 : 7 ∣ n) (h1 : 59 / 140 ≤ d)
    (h2 : d ≤ 37 / 84) (e1 : envelope d ≤ 3 / 28) (e2 : envelope d ≤ d - 9 / 28) :
    Loss c d n (envelope d) := by
  obtain ⟨q, hq⟩ := h7
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hqR : (n : ℝ) = 7 * q := by exact_mod_cast hq
  have a1 := mul_le_mul_of_nonneg_left e1 hnR.le
  have a2 := mul_le_mul_of_nonneg_left e2 hnR.le
  have f1 := nat_div_le n 8
  have f2 := nat_div_le (2 * n) 8
  have f3 := nat_div_le (3 * n) 8
  have f4 := nat_div_le n 2
  push_cast at f1 f2 f3 f4
  constructor
  · rintro rfl
    obtain ⟨g1, g2, g3⟩ := floor_facts hn (by linarith) (by linarith : c < 1)
    set m := ⌊c * n⌋₊
    have b1 : 3 * (n : ℝ) < 8 * m + 8 := by nlinarith
    have b1' : 3 * n < 8 * m + 8 := by exact_mod_cast b1
    have H := count7_three (by omega) hq (by omega) g1
    rcases le_total m (3 * q) with h | h
    · rw [min_eq_left h] at H
      have H' : 3 * (q : ℝ) + m ≤ F n m + (n / 8 : ℕ) + (2 * n / 8 : ℕ) + (3 * n / 8 : ℕ) := by
        exact_mod_cast H
      linarith
    · rw [min_eq_right h] at H
      have H' : 3 * (q : ℝ) + 3 * q ≤
          F n m + (n / 8 : ℕ) + (2 * n / 8 : ℕ) + (3 * n / 8 : ℕ) := by exact_mod_cast H
      linarith
  · rintro rfl
    obtain ⟨g1, g2, g3⟩ := floor_facts hn (by linarith) (by linarith : 1 - d < 1)
    set m := ⌊(1 - d) * n⌋₊
    have b1 : (n : ℝ) < 2 * m + 2 := by nlinarith
    have b1' : n < 2 * m + 2 := by exact_mod_cast b1
    have H := count7_four (by omega) hq (by omega) g1
    rcases le_or_gt m (4 * q - 1) with h | h
    · rw [min_eq_left h] at H
      have H' : 6 * (q : ℝ) + m ≤
          F n m + (n / 8 : ℕ) + (2 * n / 8 : ℕ) + (3 * n / 8 : ℕ) + (n / 2 : ℕ) := by
        exact_mod_cast H
      linarith
    · rw [min_eq_right h.le] at H
      have H' : 6 * (q : ℝ) + 4 * q ≤
          F n m + (n / 8 : ℕ) + (2 * n / 8 : ℕ) + (3 * n / 8 : ℕ) + (n / 2 : ℕ) + 1 := by
        exact_mod_cast (by omega :
          6 * q + 4 * q ≤ F n m + n / 8 + 2 * n / 8 + 3 * n / 8 + n / 2 + 1)
      linarith

private theorem loss_seven' {c d : ℝ} {n : ℕ} (hn : 0 < n) (h7 : 7 ∣ n) (h1 : 79 / 280 ≤ d)
    (h2 : d ≤ 921 / 3080) (e1 : envelope d ≤ 3 / 56) (e2 : envelope d ≤ d - 13 / 56) :
    Loss c d n (envelope d) := by
  obtain ⟨q, hq⟩ := h7
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hqR : (n : ℝ) = 7 * q := by exact_mod_cast hq
  have a1 := mul_le_mul_of_nonneg_left e1 hnR.le
  have a2 := mul_le_mul_of_nonneg_left e2 hnR.le
  have f1 := nat_div_le n 8
  have f2 := nat_div_le (2 * n) 8
  have f4 := nat_div_le n 2
  push_cast at f1 f2 f4
  constructor
  · rintro rfl
    obtain ⟨g1, g2, g3⟩ := floor_facts hn (by linarith) (by linarith : c < 1)
    set m := ⌊c * n⌋₊
    have b1 : (n : ℝ) < 4 * m + 4 := by nlinarith
    have b1' : n < 4 * m + 4 := by exact_mod_cast b1
    have H := count7_two (by omega) hq (by omega) g1
    rcases le_total m (2 * q) with h | h
    · rw [min_eq_left h] at H
      have H' : (q : ℝ) + m ≤ F n m + (n / 8 : ℕ) + (2 * n / 8 : ℕ) := by exact_mod_cast H
      linarith
    · rw [min_eq_right h] at H
      have H' : (q : ℝ) + 2 * q ≤ F n m + (n / 8 : ℕ) + (2 * n / 8 : ℕ) := by exact_mod_cast H
      linarith
  · rintro rfl
    obtain ⟨g1, g2, g3⟩ := floor_facts hn (by linarith) (by linarith : 1 - d < 1)
    set m := ⌊(1 - d) * n⌋₊
    have b1 : 5 * (n : ℝ) < 8 * m + 8 := by nlinarith
    have b1' : 5 * n < 8 * m + 8 := by exact_mod_cast b1
    have H := count7_five (by omega) hq (by omega) g1
    rcases le_or_gt m (5 * q - 1) with h | h
    · rw [min_eq_left h] at H
      have H' : 10 * (q : ℝ) + m ≤
          F n m + (n / 8 : ℕ) + (2 * n / 8 : ℕ) + n + (n / 2 : ℕ) := by exact_mod_cast H
      linarith
    · rw [min_eq_right h.le] at H
      have H' : 10 * (q : ℝ) + 5 * q ≤
          F n m + (n / 8 : ℕ) + (2 * n / 8 : ℕ) + n + (n / 2 : ℕ) + 1 := by
        exact_mod_cast (by omega :
          10 * q + 5 * q ≤ F n m + n / 8 + 2 * n / 8 + n + n / 2 + 1)
      linarith

private theorem loss_ten {c d : ℝ} {n : ℕ} (hn : 0 < n) (h10 : 10 ∣ n) (h1 : 921 / 3080 ≤ d)
    (h2 : d ≤ 67 / 220) (e1 : envelope d ≤ 3 / 55) (e2 : envelope d ≤ d - 27 / 110) :
    Loss c d n (envelope d) := by
  obtain ⟨q, hq⟩ := h10
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hqR : (n : ℝ) = 10 * q := by exact_mod_cast hq
  have a1 := mul_le_mul_of_nonneg_left e1 hnR.le
  have a2 := mul_le_mul_of_nonneg_left e2 hnR.le
  have f1 := nat_div_le n 11
  have f2 := nat_div_le (2 * n) 11
  have f3 := nat_div_le (3 * n) 11
  push_cast at f1 f2 f3
  constructor
  · rintro rfl
    obtain ⟨g1, g2, g3⟩ := floor_facts hn (by linarith) (by linarith : c < 1)
    set m := ⌊c * n⌋₊
    have b1 : 3 * (n : ℝ) < 11 * m + 11 := by nlinarith
    have b1' : 3 * n < 11 * m + 11 := by exact_mod_cast b1
    have H := count10_three (by omega) hq (by omega) g1
    rcases le_total m (3 * q) with h | h
    · rw [min_eq_left h] at H
      have H' : 3 * (q : ℝ) + m ≤
          F n m + (n / 11 : ℕ) + (2 * n / 11 : ℕ) + (3 * n / 11 : ℕ) := by exact_mod_cast H
      linarith
    · rw [min_eq_right h] at H
      have H' : 3 * (q : ℝ) + 3 * q ≤
          F n m + (n / 11 : ℕ) + (2 * n / 11 : ℕ) + (3 * n / 11 : ℕ) := by exact_mod_cast H
      linarith
  · rintro rfl
    obtain ⟨g1, g2, g3⟩ := floor_facts hn (by linarith) (by linarith : 1 - d < 1)
    set m := ⌊(1 - d) * n⌋₊
    have b1 : 7 * (n : ℝ) < 11 * m + 11 := by nlinarith
    have b1' : 7 * n < 11 * m + 11 := by exact_mod_cast b1
    have H := count10_seven (by omega) hq (by omega) g1
    rcases le_or_gt m (7 * q - 1) with h | h
    · rw [min_eq_left h] at H
      have H' : 21 * (q : ℝ) + m ≤
          F n m + (n / 11 : ℕ) + (2 * n / 11 : ℕ) + (3 * n / 11 : ℕ) + 2 * n := by
        exact_mod_cast H
      linarith
    · rw [min_eq_right h.le] at H
      have H' : 21 * (q : ℝ) + 7 * q ≤
          F n m + (n / 11 : ℕ) + (2 * n / 11 : ℕ) + (3 * n / 11 : ℕ) + 2 * n + 1 := by
        exact_mod_cast (by omega :
          21 * q + 7 * q ≤ F n m + n / 11 + 2 * n / 11 + 3 * n / 11 + 2 * n + 1)
      linarith

/-- The interval staircase, when no prime staircase is larger. -/
theorem envelope_loss {c d : ℝ} {n : ℕ} (hn : 0 < n) (hc : 0 < c) (hd : 0 < d) (hd2 : d ≤ 1 / 2)
    (hP : ∀ p : ℕ, p.Prime → ¬ p ∣ n → stair p d ≤ envelope d) : Loss c d n (envelope d) := by
  have C := Window.corners_envelope
  have hdvd : ∀ p i : ℕ, p.Prime → i ≤ p - 1 →
      envelope d < (∑ j ∈ range i, (d - (j : ℝ) / ((p - 1 : ℕ) : ℝ))) / p → p ∣ n := by
    intro p i hp hi h
    by_contra hpn
    exact absurd ((stair_ge hi d).trans (hP p hp hpn)) (not_le.mpr h)
  rcases le_or_gt d (1 / 4) with h4 | h4
  · -- `1/(k+2) ≤ d ≤ 1/(k+1)`, `k ≥ 3`
    set m := ⌊1 / d⌋₊ with hmd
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
    obtain ⟨l, r⟩ := env_le (d := d) hc' (by positivity)
    rcases le_total d (((k + 4 : ℕ) : ℝ) / ((k + 3) * (k + 2))) with h | h
    · refine (band_loss (k + 1) hn hc hd hd2).mono ((l h).trans ?_)
      rw [min_eq_right (by push_cast; rw [add_assoc]; norm_num; simpa using k2)]
      refine le_of_eq ?_
      push_cast; field_simp; ring
    · refine (band_loss k hn hc hd hd2).mono ((r h).trans ?_)
      rw [min_eq_left k1]
      refine le_of_eq ?_
      push_cast; field_simp; ring
  rcases le_total d (79 / 280) with h | h5
  · refine (band_loss 3 hn hc hd hd2).mono (((env_le C.c1 (by norm_num)).1 h).trans ?_)
    rw [min_eq_right (by norm_num; linarith)]; norm_num
  rcases le_total d (921 / 3080) with h | h6
  · have e1 := (env_le C.c2 (by norm_num)).1 h
    have e2 := (env_le C.c1 (by norm_num)).2 h5
    refine loss_seven' hn (hdvd 7 2 (by norm_num) (by norm_num) ?_) h5 h e1 (by linarith)
    norm_num [sum_range_succ]; linarith
  rcases le_total d (67 / 220) with h | h7
  · have e1 := (env_le C.c3 (by norm_num)).1 h
    have e2 := (env_le C.c2 (by norm_num)).2 h6
    have d2 := hdvd 2 1 (by norm_num) (by norm_num) (by norm_num [sum_range_succ]; linarith)
    have d5 := hdvd 5 2 (by norm_num) (by norm_num) (by norm_num [sum_range_succ]; linarith)
    exact loss_ten hn (by omega) h6 h e1 (by linarith)
  rcases le_total d (23 / 60) with h | h8
  · have e1 := (env_le C.c4 (by norm_num)).1 h
    have e2 := (env_le C.c3 (by norm_num)).2 h7
    refine (band_loss 2 hn hc hd hd2).mono ?_
    rw [le_sub_iff_add_le]
    refine le_min (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total d (59 / 140) with h | h9
  · have e1 := (env_le C.c5 (by norm_num)).1 h
    have e2 := (env_le C.c4 (by norm_num)).2 h8
    refine loss_five hn (hdvd 5 2 (by norm_num) (by norm_num) ?_) h8 h e1 (by linarith)
    norm_num [sum_range_succ]; linarith
  rcases le_total d (37 / 84) with h | h10
  · have e1 := (env_le C.c6 (by norm_num)).1 h
    have e2 := (env_le C.c5 (by norm_num)).2 h9
    refine loss_seven hn (hdvd 7 3 (by norm_num) (by norm_num) ?_) h9 h e1 (by linarith)
    norm_num [sum_range_succ]; linarith
  · have e2 := (env_le C.c6 (by norm_num)).2 h10
    refine (band_loss 1 hn hc hd hd2).mono ?_
    rw [min_eq_left (by norm_num; linarith)]; norm_num; linarith

end Erdos361.Paper.Sharp
end
