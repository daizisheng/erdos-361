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
* `bandSet`: the integers `x` with `x/n ∈ U_k`, with some right and left endpoints restored;
* `bandVal_lt_stair`: `S_k(t) < P_k(t)` on `(0,1)`, so that `k ∣ n`; `bandVal_reflect`;
* `bands_count`, `bands_direct`, `bands_ten`: the direct counts up to `cn`, on both sides of `1/2`;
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

/-- Integers with `x/n ∈ U_k`, the right endpoints `jn/k` of index `j ∈ R`, and the left endpoints
`jn/(k+1)` of index `j ∈ L`. -/
def bandSet (k n m : ℕ) (R L : Finset ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun x => ∃ j, (k * x < j * n ∧ j * n < (k + 1) * x) ∨
    (k * x = j * n ∧ j ∈ R) ∨ ((k + 1) * x = j * n ∧ j ∈ L)) (Classical.decPred _) (Icc 1 m)

theorem mem_bandSet {k n m x : ℕ} {R L : Finset ℕ} : x ∈ bandSet k n m R L ↔ (1 ≤ x ∧ x ≤ m) ∧
    ∃ j, (k * x < j * n ∧ j * n < (k + 1) * x) ∨ (k * x = j * n ∧ j ∈ R) ∨
      ((k + 1) * x = j * n ∧ j ∈ L) := by
  classical
  simp only [bandSet, mem_filter, mem_Icc]

/-- If the index sets have no subset of sum `k` and `k+1`, respectively, no subset of `bandSet` has
sum `n`: at a hit `kx ≤ jn ≤ (k+1)x` sums to an equality on one side. -/
theorem bandSet_fAdm {k n m : ℕ} (hk : 0 < k) (hn : 0 < n) {R L : Finset ℕ}
    (hR : ∀ I ⊆ R, ∑ i ∈ I, i ≠ k) (hL : ∀ I ⊆ L, ∑ i ∈ I, i ≠ k + 1) :
    FAdm n m (bandSet k n m R L) := by
  refine ⟨fun x hx => mem_Icc.mpr (mem_bandSet.mp hx).1, ?_⟩
  rintro ⟨B, hB, hs⟩
  have hpos : ∀ x ∈ B, 1 ≤ x ∧ x ≤ m := fun x hx => (mem_bandSet.mp (hB hx)).1
  have hex := fun x (hx : x ∈ B) => (mem_bandSet.mp (hB hx)).2
  choose! f hf using hex
  have e1 : ∑ x ∈ B, k * x = k * n := by rw [← mul_sum, hs]
  have e2 : ∑ x ∈ B, (k + 1) * x = (k + 1) * n := by rw [← mul_sum, hs]
  have e3 : ∑ x ∈ B, f x * n = (∑ x ∈ B, f x) * n := (sum_mul _ _ _).symm
  have l1 : ∀ x ∈ B, k * x ≤ f x * n := fun x hx => by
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
    refine hL (B.image f) (fun i hi => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
      have h0 := heq x hx
      have := hpos x hx
      rcases hf x hx with h | h | h
      · exact absurd h0 h.2.ne
      · have h1 := h.1
        rw [h0, add_mul] at h1; omega
      · exact h.2
    · rw [sum_image, hT]
      intro x hx y hy hxy
      have h1 := heq x hx
      rw [hxy, heq y hy] at h1
      exact (Nat.eq_of_mul_eq_mul_left (by omega) h1).symm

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

/-- Counting along consecutive ranges `(lo j, hi j]`, `1 ≤ j ≤ q`. -/
theorem count_ranges {A : Finset ℕ} {lo hi : ℕ → ℕ} : ∀ q : ℕ,
    (∀ j < q, hi j ≤ lo (j + 1) ∧ lo (j + 1) ≤ hi (j + 1)) →
    (∀ j < q, ∀ x, lo (j + 1) < x → x ≤ hi (j + 1) → x ∈ A) →
    ∑ j ∈ range q, ((hi (j + 1) : ℝ) - lo (j + 1)) ≤ cnt A (hi q)
  | 0, _, _ => by simp
  | q + 1, h, hA => by
    have ih := count_ranges q (fun j hj => h j (by omega)) fun j hj => hA j (by omega)
    obtain ⟨h1, h2⟩ := h q (by omega)
    have hs := cnt_step (A := A) h1 h2 (hA q (by omega))
    have hs' : (cnt A (hi q) : ℝ) + ((hi (q + 1) : ℝ) - lo (q + 1)) ≤ cnt A (hi (q + 1)) := by
      rw [← Nat.cast_sub h2]; exact_mod_cast hs
    rw [sum_range_succ]
    linarith

/-- The mass of `U_k` up to a time `t` with `q/(k+1) ≤ t ≤ (q+1)/(k+1)`. -/
def bandVal (k q : ℕ) (t : ℝ) : ℝ :=
  (q : ℝ) * (q - 1) / (2 * k * (k + 1)) + (min t ((q : ℝ) / k) - (q : ℝ) / (k + 1))

/-- Reflection: exactly one of `t`, `1 - t` is in `U_k`, for almost every `t`. -/
theorem bandVal_reflect {k q r : ℕ} (hk : 0 < k) (h : q + r = k) (d : ℝ) :
    bandVal k r (1 - d) = 1 / 2 - d + bandVal k q d := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hr : (r : ℝ) = k - q := by rw [← h]; push_cast; ring
  have e : min (1 - d) ((r : ℝ) / k) = 1 - d - (q : ℝ) / k + min d ((q : ℝ) / k) := by
    rw [hr, sub_div, div_self hk0.ne']
    rcases le_total d ((q : ℝ) / k) with h | h
    · rw [min_eq_left h, min_eq_right (by linarith)]; ring
    · rw [min_eq_right h, min_eq_left (by linarith)]; ring
  unfold bandVal
  rw [e, hr]
  field_simp
  ring

/-- `P_{k+1}(q/k) = q(q+1)/(2k(k+1))`. -/
theorem stair_node {k q : ℕ} (hk : 0 < k) (hq : q ≤ k) :
    stair (k + 1) ((q : ℝ) / k) = (q : ℝ) * (q + 1) / (2 * k * (k + 1)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e : ∑ j ∈ range q, ((q : ℝ) / k - (j : ℝ) / k) = (q : ℝ) * (q + 1) / (2 * k) := by
    have hs : ∀ m : ℕ, ∑ j ∈ range m, ((q : ℝ) / k - (j : ℝ) / k) =
        (m : ℝ) * (2 * q + 1 - m) / (2 * k) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ, ih]; push_cast; field_simp; ring
    rw [hs]; congr 1; ring
  have e' : ∑ j ∈ range k, max 0 ((q : ℝ) / k - (j : ℝ) / k) =
      ∑ j ∈ range q, ((q : ℝ) / k - (j : ℝ) / k) := by
    rw [← sum_subset (range_mono hq) fun j _ hj => ?_]
    · refine sum_congr rfl fun j hj => max_eq_right ?_
      have : (j : ℝ) ≤ q := by exact_mod_cast (mem_range.mp hj).le
      rw [← sub_div]; exact div_nonneg (by linarith) hk0.le
    · have : (q : ℝ) ≤ j := by exact_mod_cast not_lt.mp fun h => hj (mem_range.mpr h)
      refine max_eq_left ?_
      rw [← sub_div]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hk0.le
  unfold stair
  rw [Nat.add_sub_cancel, e', e]
  push_cast; field_simp

/-- `S_k(t) < P_k(t)` on `(0,1)`: strict at the right endpoint `q/k` by interpolation, and elsewhere
by monotonicity and the slope bound `1 - 1/k`. -/
theorem bandVal_lt_stair {k q : ℕ} (hk : 2 ≤ k) (hq : 0 < q) (hqk : q ≤ k) {t : ℝ} (ht : t < 1) :
    bandVal k q t < stair k t := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hnode := stair_node (by omega) hqk
  have hval : bandVal k q t = stair (k + 1) ((q : ℝ) / k) - ((q : ℝ) / k - min t ((q : ℝ) / k)) := by
    rw [hnode]; unfold bandVal; field_simp; ring
  have hlt : q < k → stair (k + 1) ((q : ℝ) / k) < stair k ((q : ℝ) / k) := fun h => by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have := stair_succ_lt hq (by omega : q ≤ m)
    push_cast; exact this
  have hle : stair (k + 1) ((q : ℝ) / k) ≤ stair k ((q : ℝ) / k) :=
    stair_anti hk (by omega) (by rw [div_le_one hk0]; exact_mod_cast hqk)
  rw [hval]
  rcases le_or_gt ((q : ℝ) / k) t with h | h
  · rw [min_eq_right h]
    have hqk' : q < k := by
      have := (div_lt_one hk0).mp (h.trans_lt ht)
      exact_mod_cast this
    linarith [hlt hqk', stair_mono k h]
  · rw [min_eq_left h.le]
    have h1 := stair_slope (by omega : 1 ≤ k) h.le
    have h2 : 0 < 1 / (k : ℝ) * ((q : ℝ) / k - t) := mul_pos (by positivity) (by linarith)
    linarith

/-- The direct count up to `cn`: `q` bands, with the right endpoints of index at most `h < q` and
the left endpoints of index in `L`.  The integers of band `j` start after `lo j`. -/
theorem bands_count {k n q h : ℕ} {c : ℝ} {L : Finset ℕ} {lo : ℕ → ℕ} (hn : 0 < n) (hkn : k ∣ n)
    (hhq : h < q) (hh : h * (h + 1) < 2 * k)
    (hL : ∀ I ⊆ L, ∑ i ∈ I, i ≠ k + 1)
    (hlo : ∀ j x, lo j < x → j * n < (k + 1) * x ∨ ((k + 1) * x = j * n ∧ j ∈ L))
    (hlo' : ∀ j < q, j * n ≤ k * lo (j + 1) ∧ k * lo (j + 1) < (j + 1) * n)
    (hm : lo q ≤ ⌊c * n⌋₊) (hc : 0 ≤ c) :
    ∑ j ∈ range q, (((j + 1 : ℕ) : ℝ) * n / k - lo (j + 1)) + (min (c * n) (q * n / k) - q * n / k)
      - (q - h) ≤ F n ⌊c * n⌋₊ := by
  obtain ⟨Q, rfl⟩ := hkn
  have hk : 0 < k := Nat.pos_of_mul_pos_right hn
  have hQ : 0 < Q := Nat.pos_of_mul_pos_left hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  set n := k * Q with hnQ
  set m := ⌊c * n⌋₊
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have hlo1 : ∀ j < p + 1, j * Q ≤ lo (j + 1) ∧ lo (j + 1) < (j + 1) * Q := fun j hj => by
    obtain ⟨h1, h2⟩ := hlo' j hj
    rw [hnQ, Nat.mul_left_comm] at h1 h2
    exact ⟨Nat.le_of_mul_le_mul_left h1 hk, Nat.lt_of_mul_lt_mul_left h2⟩
  have hA := le_F (bandSet_fAdm (k := k) (m := m) (R := Icc 1 h) hk hn (fun I hI hs => by
    have h1 : ∑ i ∈ I, i ≤ ∑ i ∈ Icc 1 h, i := sum_le_sum_of_subset hI
    rw [hs] at h1
    have h2 : (∑ i ∈ Icc 1 h, i) * 2 = h * (h + 1) := by
      have e : ∑ i ∈ Icc 1 h, i = ∑ i ∈ range (h + 1), i := by
        rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]; simp; rfl
      rw [e, sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm]
    omega) hL)
  set A := bandSet k n m (Icc 1 h) L with hAd
  -- the upper ends
  set hi : ℕ → ℕ := fun j => if j ≤ h then j * Q else if j ≤ p then j * Q - 1 else
    min m ((p + 1) * Q - 1) with hhi
  have hi_le : ∀ j ≤ p, hi j ≤ j * Q := fun j hj => by
    simp only [hhi]; split_ifs <;> omega
  have hi_ge : ∀ j ≤ p, j * Q ≤ hi j + 1 := fun j hj => by
    simp only [hhi]; split_ifs <;> omega
  have hi_last : hi (p + 1) = min m ((p + 1) * Q - 1) := by
    simp only [hhi]; rw [if_neg (by omega), if_neg (by omega)]
  have hmp : p * Q ≤ m := (hlo1 p (by omega)).1.trans hm
  have hcnt := (count_ranges (A := A) (lo := lo) (hi := hi) (p + 1) (fun j hj => by
    obtain ⟨h1, h2⟩ := hlo1 j hj
    refine ⟨(hi_le j (by omega)).trans h1, ?_⟩
    rcases eq_or_ne j p with rfl | hne
    · rw [hi_last]; omega
    · have := hi_ge (j + 1) (by omega); omega) fun j hj x hx1 hx2 => by
    obtain ⟨h1, h2⟩ := hlo1 j hj
    have e : (j + 1) * n = k * ((j + 1) * Q) := by rw [hnQ]; ring
    have hxm : x ≤ m ∧ (x < (j + 1) * Q ∨ (x = (j + 1) * Q ∧ j + 1 ∈ Icc 1 h)) := by
      rcases eq_or_ne j p with rfl | hne
      · rw [hi_last] at hx2; omega
      · have h3 := hi_le (j + 1) (by omega)
        have h4 : (j + 1) * Q ≤ p * Q := Nat.mul_le_mul_right Q (by omega)
        refine ⟨by omega, ?_⟩
        by_cases hjh : j + 1 ≤ h
        · rw [mem_Icc]; omega
        · left
          have : hi (j + 1) = (j + 1) * Q - 1 := by
            simp only [hhi]; rw [if_neg hjh, if_pos (by omega)]
          omega
    refine mem_bandSet.mpr ⟨⟨by omega, hxm.1⟩, j + 1, ?_⟩
    rcases hlo (j + 1) x hx1 with h3 | h3
    · rcases hxm.2 with h4 | h4
      · left; exact ⟨by rw [e]; exact Nat.mul_lt_mul_of_pos_left h4 hk, h3⟩
      · right; left; exact ⟨by rw [e, h4.1], h4.2⟩
    · right; right; exact h3).trans (Nat.cast_le.mpr (cnt_le A _))
  have hA' : (A.card : ℝ) ≤ F n m := by exact_mod_cast hA
  -- the loss at the right endpoints
  have hcn : (c * n : ℝ) < m + 1 := Nat.lt_floor_add_one _
  have hdiv : ∀ x : ℝ, x * n / k = x * Q := fun x => by rw [hnQ]; push_cast; field_simp
  simp only [hdiv]
  have hlast : min (c * n) (((p + 1 : ℕ) : ℝ) * Q) - 1 ≤ hi (p + 1) := by
    rw [hi_last, Nat.cast_min, Nat.cast_sub (Nat.mul_pos (by omega) hQ)]
    push_cast
    refine le_min ?_ ?_
    · linarith [min_le_left (c * n) (((p : ℝ) + 1) * Q)]
    · linarith [min_le_right (c * n) (((p : ℝ) + 1) * Q)]
  have hloss : ∀ r ≤ p, ∑ j ∈ range r, (((j + 1 : ℕ) : ℝ) * Q - hi (j + 1)) ≤ max 0 ((r : ℝ) - h) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [sum_range_succ]
      have h1 := ih (by omega)
      by_cases hrh : r + 1 ≤ h
      · have e : hi (r + 1) = (r + 1) * Q := by simp only [hhi]; rw [if_pos hrh]
        have h2 : max 0 ((r : ℝ) - h) = 0 := max_eq_left (by
          have : ((r : ℝ)) ≤ h := by exact_mod_cast (by omega : r ≤ h)
          linarith)
        rw [h2] at h1
        rw [e]
        push_cast at h1 ⊢
        linarith [le_max_left 0 ((r : ℝ) + 1 - h)]
      · have h2 : (((r + 1 : ℕ) : ℝ)) * Q ≤ hi (r + 1) + 1 := by exact_mod_cast hi_ge (r + 1) hr
        have h3 : (h : ℝ) ≤ r := by exact_mod_cast (by omega : h ≤ r)
        rw [max_eq_right (by linarith)] at h1
        refine le_max_of_le_right ?_
        push_cast at *
        linarith
  have hl := hloss p le_rfl
  rw [max_eq_right (by
    have : (h : ℝ) ≤ p := by exact_mod_cast (by omega : h ≤ p)
    linarith)] at hl
  rw [sum_range_succ] at hcnt ⊢
  have e : ∑ j ∈ range p, (((j + 1 : ℕ) : ℝ) * Q - lo (j + 1)) =
      ∑ j ∈ range p, ((hi (j + 1) : ℝ) - lo (j + 1)) +
        ∑ j ∈ range p, (((j + 1 : ℕ) : ℝ) * Q - hi (j + 1)) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [e]
  push_cast at *
  linarith

/-- Upper bounds by the two pieces of `S_k`. -/
private theorem le_bandVal {k q : ℕ} {t x : ℝ}
    (h1 : x ≤ (q : ℝ) * (q - 1) / (2 * k * (k + 1)) + (t - (q : ℝ) / (k + 1)))
    (h2 : x ≤ (q : ℝ) * (q - 1) / (2 * k * (k + 1)) + ((q : ℝ) / k - (q : ℝ) / (k + 1))) :
    x ≤ bandVal k q t := by
  unfold bandVal
  rcases min_choice t ((q : ℝ) / k) with h | h <;> rw [h] <;> assumption

/-- The total length of the bands, up to the cutoff `c`. -/
private theorem sum_bands {k q : ℕ} (hk : 0 < k) (n : ℕ) (c : ℝ) :
    ∑ j ∈ range q, (((j + 1 : ℕ) : ℝ) * n / k - ((j + 1 : ℕ) : ℝ) * n / (k + 1)) +
      (min (c * n) (q * n / k) - q * n / k) = n * bandVal k q c := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h : ∀ q : ℕ, ∑ j ∈ range q, (((j + 1 : ℕ) : ℝ) * n / k - ((j + 1 : ℕ) : ℝ) * n / (k + 1)) =
      n * ((q : ℝ) * (q + 1) / (2 * k * (k + 1))) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [sum_range_succ, ih]; push_cast; field_simp; ring
  have e : min (c * n) (q * n / k) = n * min c ((q : ℝ) / k) := by
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg n)]; congr 1 <;> ring
  rw [h, e]
  unfold bandVal
  field_simp
  ring

private theorem nat_div_le (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := Nat.cast_div_le

/-- The lower ends `⌊jn/(k+1)⌋`. -/
private theorem lo_facts {k n j : ℕ} (hn : 0 < n) (hj : j < k) (hkn : k ∣ n) :
    j * n ≤ k * ((j + 1) * n / (k + 1)) ∧ k * ((j + 1) * n / (k + 1)) < (j + 1) * n := by
  obtain ⟨Q, rfl⟩ := hkn
  have hk : 0 < k := by omega
  have hQ : 0 < Q := Nat.pos_of_mul_pos_left hn
  have h1 : j * Q ≤ (j + 1) * (k * Q) / (k + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have : j * (k + 1) ≤ (j + 1) * k := by nlinarith
    calc j * Q * (k + 1) = j * (k + 1) * Q := by ring
      _ ≤ (j + 1) * k * Q := Nat.mul_le_mul_right Q this
      _ = _ := by ring
  have h2 : (j + 1) * (k * Q) / (k + 1) < (j + 1) * Q := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have : 0 < (j + 1) * Q := Nat.mul_pos (by omega) hQ
    nlinarith
  constructor
  · calc j * (k * Q) = k * (j * Q) := by ring
      _ ≤ _ := Nat.mul_le_mul_left k h1
  · calc _ < k * ((j + 1) * Q) := Nat.mul_lt_mul_of_pos_left h2 hk
      _ = _ := by ring

private theorem lo_le_floor {k n q : ℕ} {c : ℝ} (hc : (q : ℝ) / (k + 1) ≤ c) :
    q * n / (k + 1) ≤ ⌊c * n⌋₊ := by
  refine Nat.le_floor ((nat_div_le _ _).trans ?_)
  push_cast
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)

/-- The open bands with the first `h` right endpoints: the other `q - h` bands lose at most one
integer each. -/
theorem bands_direct {k n q h : ℕ} {c : ℝ} (hn : 0 < n) (hkn : k ∣ n) (hhq : h < q) (hqk : q ≤ k)
    (hh : h * (h + 1) < 2 * k) (hc : (q : ℝ) / (k + 1) ≤ c) :
    n * bandVal k q c - (q - h) ≤ F n ⌊c * n⌋₊ := by
  have hk : 0 < k := by omega
  have H := bands_count (c := c) (L := ∅) (lo := fun j => j * n / (k + 1)) hn hkn hhq hh
    (fun I hI => by rw [subset_empty.mp hI]; simp)
    (fun j x hx => Or.inl (by
      have := (Nat.div_lt_iff_lt_mul (by omega)).mp hx; rwa [mul_comm (k + 1) x]))
    (fun j hj => lo_facts hn (by omega) hkn) (lo_le_floor hc)
    (le_trans (by positivity) hc)
  have h1 : ∑ j ∈ range q, (((j + 1 : ℕ) : ℝ) * n / k - ((j + 1 : ℕ) : ℝ) * n / (k + 1)) ≤
      ∑ j ∈ range q, (((j + 1 : ℕ) : ℝ) * n / k - (((j + 1) * n / (k + 1) : ℕ) : ℝ)) :=
    sum_le_sum fun j _ => by
      have := nat_div_le ((j + 1) * n) (k + 1)
      push_cast at this ⊢
      linarith
  rw [← sum_bands hk]
  linarith

/-- The remaining case `k = 10`, seven bands.  If `11 ∣ n`, the left endpoints of index `1, 2` are
restored as well; otherwise the fractional parts of `jn/11`, `1 ≤ j ≤ 7`, are distinct and nonzero,
and save at least `28/11`. -/
theorem bands_ten {n : ℕ} {c : ℝ} (hn : 0 < n) (hkn : 10 ∣ n) (hc : 7 / 11 ≤ c) :
    n * bandVal 10 7 c - 2 ≤ F n ⌊c * n⌋₊ := by
  have hfl := lo_le_floor (k := 10) (n := n) (q := 7) (c := c) (by norm_num; linarith)
  have hS := sum_bands (k := 10) (q := 7) (by norm_num) n c
  by_cases h11 : 11 ∣ n
  · have hj : ∀ j : ℕ, (j * n / 11 : ℕ) = j * (n / 11) := fun j => Nat.mul_div_assoc j h11
    have H := bands_count (k := 10) (q := 7) (h := 3) (c := c) (L := {1, 2})
      (lo := fun j => if j = 1 ∨ j = 2 then j * (n / 11) - 1 else j * (n / 11)) hn hkn
      (by norm_num) (by norm_num) (fun I hI => by
        have : ∀ I ∈ ({1, 2} : Finset ℕ).powerset, ∑ i ∈ I, i ≠ 10 + 1 := by decide
        exact this I (mem_powerset.mpr hI))
      (fun j x hx => by
        split_ifs at hx with h
        · rcases h with rfl | rfl <;> simp <;> omega
        · left
          have : j * n = 11 * (j * (n / 11)) := by
            conv_lhs => rw [← Nat.mul_div_cancel' h11]
            ring
          omega)
      (fun j hj => by interval_cases j <;> norm_num <;> omega)
      (by have := hj 7; norm_num at hfl ⊢; omega) (by linarith)
    refine le_trans ?_ H
    rw [← hS]
    have hr : (((n / 11 : ℕ)) : ℝ) = n / 11 := by rw [Nat.cast_div h11 (by norm_num)]; norm_num
    have h1 : 1 ≤ n / 11 := Nat.div_pos (Nat.le_of_dvd hn h11) (by norm_num)
    simp only [sum_range_succ, sum_range_zero]
    norm_num
    rw [Nat.cast_sub h1, Nat.cast_sub (by omega), Nat.cast_mul, hr]
    norm_num
    linarith
  · have H := bands_count (k := 10) (q := 7) (h := 3) (c := c) (L := ∅)
      (lo := fun j => j * n / (10 + 1)) hn hkn (by norm_num) (by norm_num)
      (fun I hI => by rw [subset_empty.mp hI]; simp)
      (fun j x hx => Or.inl (by
        have := (Nat.div_lt_iff_lt_mul (by omega)).mp hx; rwa [mul_comm (10 + 1) x]))
      (fun j hj => lo_facts hn (by omega) hkn) hfl (by linarith)
    refine le_trans ?_ H
    rw [← hS]
    have hmod : ∀ r < 11, r ≠ 0 → 28 ≤ ∑ j ∈ range 7, (j + 1) * r % 11 := by decide
    have hr := hmod (n % 11) (Nat.mod_lt _ (by norm_num)) (fun h => h11 (Nat.dvd_of_mod_eq_zero h))
    have hsum : 11 * ∑ j ∈ range 7, (j + 1) * n / (10 + 1) + 28 ≤ ∑ j ∈ range 7, (j + 1) * n := by
      calc _ ≤ 11 * ∑ j ∈ range 7, (j + 1) * n / (10 + 1) +
            ∑ j ∈ range 7, (j + 1) * (n % 11) % 11 := by omega
        _ = _ := by
          rw [mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun j _ => ?_
          rw [Nat.mul_mod_mod]; exact Nat.div_add_mod _ 11
    have hsum' : 11 * ∑ j ∈ range 7, (((j + 1) * n / (10 + 1) : ℕ) : ℝ) + 28 ≤
        ∑ j ∈ range 7, ((j + 1 : ℕ) : ℝ) * n := by exact_mod_cast hsum
    simp only [sum_sub_distrib, ← sum_div] at *
    norm_num at *
    linarith

/-- A staircase with several bands.  `q` is the number of bands below `d`. -/
theorem bands_loss {k q r n : ℕ} {c d : ℝ} (hn : 0 < n) (hkn : k ∣ n) (hqr : q + r = k)
    (hq : 0 < q) (hq' : (q - 1) * q < 2 * k) (h1 : (q : ℝ) / (k + 1) ≤ d)
    (hr : c = 1 - d → n * bandVal k r c - 2 ≤ F n ⌊c * n⌋₊) : Loss c d n (bandVal k q d) := by
  constructor
  · rintro rfl
    have := bands_direct (h := q - 1) hn hkn (by omega) (by omega)
      (by rwa [Nat.sub_add_cancel hq]) h1
    rw [Nat.cast_sub hq] at this
    push_cast at this
    linarith
  · intro e
    have := hr e
    rw [e, bandVal_reflect (by omega) hqr] at this
    rw [e]
    refine le_trans (le_of_eq ?_) this
    ring

/-! ## The whole interval staircase -/

private theorem env_le {D B d : ℝ} (hD : envelope D ≤ B) (h0 : 0 ≤ D) :
    (d ≤ D → envelope d ≤ B) ∧ (D ≤ d → envelope d ≤ d - (D - B)) :=
  ⟨fun h => (envelope_mono h).trans hD, fun h => by linarith [Num.envelope_lip h0 h]⟩

/-- The interval staircase, when no prime staircase is larger. -/
theorem envelope_loss {c d : ℝ} {n : ℕ} (hn : 0 < n) (hc : 0 < c) (hd : 0 < d) (hd2 : d ≤ 1 / 2)
    (hP : ∀ p : ℕ, p.Prime → ¬ p ∣ n → stair p d ≤ envelope d) : Loss c d n (envelope d) := by
  have C := Window.corners_envelope
  -- a prime `p ≤ k` not dividing `n` would give `P_p(d) ≥ P_k(d) > S_k(d)`
  have hdvd : ∀ k q p : ℕ, 0 < q → q ≤ k → envelope d ≤ bandVal k q d → p.Prime → p ≤ k →
      p ∣ n := by
    intro k q p hq hqk h hp hpk
    by_contra hpn
    have h1 := bandVal_lt_stair (hp.two_le.trans hpk) hq hqk (by linarith : d < 1)
    have h2 := stair_anti hp.two_le hpk (by linarith : d ≤ 1)
    linarith [hP p hp hpn]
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
    have e : envelope d ≤ bandVal 7 2 d := by
      exact le_bandVal (by norm_num; linarith) (by norm_num; linarith)
    have h7 := hdvd 7 2 7 (by norm_num) (by norm_num) e (by norm_num) le_rfl
    exact (bands_loss (r := 5) hn h7 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num; linarith) fun hcd => by
        have := bands_direct (k := 7) (q := 5) (h := 3) (c := c) hn h7 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num; linarith)
        norm_num at this ⊢; linarith).mono e
  rcases le_total d (67 / 220) with h | h7
  · have e1 := (env_le C.c3 (by norm_num)).1 h
    have e2 := (env_le C.c2 (by norm_num)).2 h6
    have e : envelope d ≤ bandVal 10 3 d := by
      exact le_bandVal (by norm_num; linarith) (by norm_num; linarith)
    have d2 := hdvd 10 3 2 (by norm_num) (by norm_num) e (by norm_num) (by norm_num)
    have d5 := hdvd 10 3 5 (by norm_num) (by norm_num) e (by norm_num) (by norm_num)
    exact (bands_loss (r := 7) hn (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num; linarith) fun hcd => bands_ten hn (by omega) (by linarith)).mono e
  rcases le_total d (23 / 60) with h | h8
  · have e1 := (env_le C.c4 (by norm_num)).1 h
    have e2 := (env_le C.c3 (by norm_num)).2 h7
    refine (band_loss 2 hn hc hd hd2).mono ?_
    rw [le_sub_iff_add_le]
    refine le_min (by norm_num; linarith) (by norm_num; linarith)
  rcases le_total d (59 / 140) with h | h9
  · have e1 := (env_le C.c5 (by norm_num)).1 h
    have e2 := (env_le C.c4 (by norm_num)).2 h8
    have e : envelope d ≤ bandVal 5 2 d := by
      exact le_bandVal (by norm_num; linarith) (by norm_num; linarith)
    have h5 := hdvd 5 2 5 (by norm_num) (by norm_num) e (by norm_num) le_rfl
    exact (bands_loss (r := 3) hn h5 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num; linarith) fun hcd => by
        have := bands_direct (k := 5) (q := 3) (h := 2) (c := c) hn h5 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num; linarith)
        norm_num at this ⊢; linarith).mono e
  rcases le_total d (37 / 84) with h | h10
  · have e1 := (env_le C.c6 (by norm_num)).1 h
    have e2 := (env_le C.c5 (by norm_num)).2 h9
    have e : envelope d ≤ bandVal 7 3 d := by
      exact le_bandVal (by norm_num; linarith) (by norm_num; linarith)
    have h7 := hdvd 7 3 7 (by norm_num) (by norm_num) e (by norm_num) le_rfl
    exact (bands_loss (r := 4) hn h7 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num; linarith) fun hcd => by
        have := bands_direct (k := 7) (q := 4) (h := 3) (c := c) hn h7 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num; linarith)
        norm_num at this ⊢; linarith).mono e
  · have e2 := (env_le C.c6 (by norm_num)).2 h10
    refine (band_loss 1 hn hc hd hd2).mono ?_
    rw [min_eq_left (by norm_num; linarith)]; norm_num; linarith

end Erdos361.Paper.Sharp
end
