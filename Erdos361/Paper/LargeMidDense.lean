import Erdos361.Paper.NumBasic

/-!
# Large prime kernels, `3 < r`, dense case (§11, with the two-prefix estimate of §7)

The first part (`Mid`) is the two-prefix estimate: splitting off the complementary pairs, formula
(B), and the arithmetic sums `F ≤ f`.  It is shared with `LargeMidSparse`.  The endpoint checks of
(D) are done by a "convex in each coordinate" lemma for sums of `b²/(2A)` with multi-affine `A`, `b`.
-/

set_option autoImplicit false
noncomputable section

namespace Erdos361.Paper.Mid
open Finset

/-! ## The arithmetic sums -/

/-- `F(A,b) = z ∑_{i=1}^N (b - i z A)₊`. -/
def F (z : ℝ) (N : ℕ) (A b : ℝ) : ℝ := z * ∑ i ∈ range N, max 0 (b - ((i : ℝ) + 1) * (z * A))

/-- `b²/(2A)`. -/
def q (A b : ℝ) : ℝ := b ^ 2 / (2 * A)

theorem F_nonneg {z : ℝ} (hz : 0 ≤ z) (N : ℕ) (A b : ℝ) : 0 ≤ F z N A b :=
  mul_nonneg hz (sum_nonneg fun _ _ => le_max_left _ _)

theorem q_nonneg {A : ℝ} (hA : 0 ≤ A) (b : ℝ) : 0 ≤ q A b := by unfold q; positivity

theorem F_anti {z : ℝ} (hz : 0 ≤ z) (N : ℕ) {A A' : ℝ} (h : A ≤ A') (b : ℝ) :
    F z N A' b ≤ F z N A b := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => max_le_max le_rfl ?_) hz
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hz) (by positivity : (0:ℝ) ≤ (i:ℝ) + 1)
  linarith

theorem F_zero {z : ℝ} (hz : 0 ≤ z) (N : ℕ) {A b : ℝ} (hA : 0 ≤ A) (hb : b ≤ 0) : F z N A b = 0 := by
  unfold F
  rw [sum_eq_zero, mul_zero]
  intro i _
  have : 0 ≤ ((i : ℝ) + 1) * (z * A) := by positivity
  exact max_eq_left (by linarith)

theorem arith_le {u : ℝ} (hu : 0 ≤ u) (N : ℕ) : ∀ b : ℝ,
    2 * u * ∑ i ∈ range N, max 0 (b - ((i : ℝ) + 1) * u) ≤ (max 0 (b - u / 2)) ^ 2 := by
  induction N with
  | zero => intro b; simp
  | succ N ih =>
    intro b
    rw [sum_range_succ']
    have e : ∑ i ∈ range N, max 0 (b - (((i + 1 : ℕ) : ℝ) + 1) * u) =
        ∑ i ∈ range N, max 0 ((b - u) - ((i : ℝ) + 1) * u) :=
      sum_congr rfl fun i _ => by congr 1; push_cast; ring
    rw [e, mul_add]
    have := ih (b - u)
    push_cast
    rw [show b - (0 + 1) * u = b - u by ring]
    refine (add_le_add_left this _).trans ?_
    rcases le_total (b - u) 0 with h | h
    · rw [max_eq_left h, max_eq_left (by linarith : b - u - u / 2 ≤ 0)]
      simp
    · rw [max_eq_right h, max_eq_right (by linarith : 0 ≤ b - u / 2)]
      rcases le_total (b - u - u / 2) 0 with h' | h'
      · rw [max_eq_left h']; nlinarith [sq_nonneg (b - u - u / 2)]
      · rw [max_eq_right h']; nlinarith

theorem F_le_q {z A : ℝ} (hz : 0 < z) (hA : 0 < A) (N : ℕ) (b : ℝ) :
    F z N A b ≤ q A (b - z * A / 2) := by
  have h := arith_le (mul_pos hz hA).le N b
  have h2 : (max 0 (b - z * A / 2)) ^ 2 ≤ (b - z * A / 2) ^ 2 := by
    rcases le_total (b - z * A / 2) 0 with h | h
    · rw [max_eq_left h]; simpa using sq_nonneg (b - z * A / 2)
    · rw [max_eq_right h]
  unfold F q
  rw [le_div_iff₀ (by positivity)]
  nlinarith

theorem arith_ge {u : ℝ} (hu : 0 ≤ u) (N : ℕ) : ∀ w : ℝ, 0 ≤ w → w ≤ ((N : ℝ) + 1) * u →
    w ^ 2 - u * w ≤ 2 * u * ∑ i ∈ range N, max 0 (w - ((i : ℝ) + 1) * u) := by
  induction N with
  | zero => intro w h0 h; simp at h ⊢; nlinarith
  | succ N ih =>
    intro w h0 h
    push_cast at h
    rcases le_total w u with h1 | h1
    · have : 0 ≤ ∑ i ∈ range (N + 1), max 0 (w - ((i : ℝ) + 1) * u) :=
        sum_nonneg fun _ _ => le_max_left _ _
      have := mul_nonneg (by linarith : 0 ≤ 2 * u) this
      nlinarith
    · rw [sum_range_succ']
      have e : ∑ i ∈ range N, max 0 (w - (((i + 1 : ℕ) : ℝ) + 1) * u) =
          ∑ i ∈ range N, max 0 ((w - u) - ((i : ℝ) + 1) * u) :=
        sum_congr rfl fun i _ => by congr 1; push_cast; ring
      rw [e, mul_add]
      have := ih (w - u) (by linarith) (by linarith)
      push_cast
      rw [show w - (0 + 1) * u = w - u by ring, max_eq_right (by linarith : 0 ≤ w - u)]
      nlinarith

/-- `F(A,w) + zw/2 ≥ w²/(2A)` as soon as all terms are present. -/
theorem F_ge {z A w : ℝ} (hz : 0 < z) (hA : 0 < A) (N : ℕ) (hw : 0 ≤ w)
    (h : w ≤ ((N : ℝ) + 1) * (z * A)) : w ^ 2 / (2 * A) - z * w / 2 ≤ F z N A w := by
  have h := arith_ge (mul_pos hz hA).le N w hw h
  unfold F
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  nlinarith

/-- Positive parts over a prefix, controlled by the prefix sums. -/
theorem prefix_pos (b c : ℕ → ℝ) (hb : Monotone b) (X : ℝ) (n : ℕ)
    (h : ∀ k ≤ n, ∑ i ∈ range k, c i ≤ ∑ i ∈ range k, b i) :
    ∑ i ∈ range n, max 0 (X - b i) ≤ ∑ i ∈ range n, max 0 (X - c i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases le_total (X - b n) 0 with h1 | h1
    · rw [sum_range_succ, sum_range_succ, max_eq_left h1]
      have := ih fun k hk => h k (by omega)
      linarith [le_max_left 0 (X - c n)]
    · calc ∑ i ∈ range (n + 1), max 0 (X - b i) = ∑ i ∈ range (n + 1), (X - b i) :=
            sum_congr rfl fun i hi => max_eq_right (by
              have := hb (Nat.lt_succ_iff.mp (mem_range.mp hi)); linarith)
        _ ≤ ∑ i ∈ range (n + 1), (X - c i) := by
            rw [sum_sub_distrib, sum_sub_distrib]; linarith [h (n + 1) le_rfl]
        _ ≤ _ := sum_le_sum fun i _ => le_max_right _ _

theorem sum_le_F {z A b : ℝ} (hz : 0 ≤ z) {n N : ℕ} (hn : n ≤ N) :
    z * ∑ i ∈ range n, max 0 (b - ((i : ℝ) + 1) * (z * A)) ≤ F z N A b :=
  mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (range_mono hn)
    fun _ _ _ => le_max_left _ _) hz

/-! ## Convexity -/

/-- Joint convexity on the half plane `A > 0`. -/
def CK (K : ℝ → ℝ → ℝ) : Prop := ∀ A₁ A₂ b₁ b₂ s : ℝ, 0 < A₁ → 0 < A₂ → 0 ≤ s → s ≤ 1 →
  K ((1 - s) * A₁ + s * A₂) ((1 - s) * b₁ + s * b₂) ≤ (1 - s) * K A₁ b₁ + s * K A₂ b₂

/-- Affine functions of one variable. -/
def Af (g : ℝ → ℝ) : Prop := ∀ u v s : ℝ, g ((1 - s) * u + s * v) = (1 - s) * g u + s * g v

theorem max_cvx (x y s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    max 0 ((1 - s) * x + s * y) ≤ (1 - s) * max 0 x + s * max 0 y := by
  have h2 : 0 ≤ 1 - s := by linarith
  refine max_le (by positivity) ?_
  have := mul_le_mul_of_nonneg_left (le_max_right 0 x) h2
  have := mul_le_mul_of_nonneg_left (le_max_right 0 y) h0
  linarith

theorem CK_pos : CK fun _ b => max 0 b := fun _ _ b₁ b₂ s _ _ h0 h1 => max_cvx b₁ b₂ s h0 h1

theorem CK_F {z : ℝ} (hz : 0 ≤ z) (N : ℕ) : CK (F z N) := by
  intro A₁ A₂ b₁ b₂ s _ _ h0 h1
  unfold F
  have : ∑ i ∈ range N, max 0 ((1 - s) * b₁ + s * b₂ - ((i : ℝ) + 1) * (z * ((1 - s) * A₁ + s * A₂)))
      ≤ ∑ i ∈ range N, ((1 - s) * max 0 (b₁ - ((i : ℝ) + 1) * (z * A₁)) +
        s * max 0 (b₂ - ((i : ℝ) + 1) * (z * A₂))) := by
    refine sum_le_sum fun i _ => le_trans (le_of_eq ?_) (max_cvx _ _ s h0 h1)
    congr 1; ring
  refine (mul_le_mul_of_nonneg_left this hz).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]; ring

theorem CK_q : CK q := by
  intro A₁ A₂ b₁ b₂ s h1 h2 h0 h3
  have h4 : 0 ≤ 1 - s := by linarith
  have hA : 0 < (1 - s) * A₁ + s * A₂ := by
    rcases h0.eq_or_lt with rfl | h
    · simpa using h1
    · have := mul_pos h h2; have := mul_nonneg h4 h1.le; linarith
  unfold q
  have key : (1 - s) * (b₁ ^ 2 / (2 * A₁)) + s * (b₂ ^ 2 / (2 * A₂)) -
      ((1 - s) * b₁ + s * b₂) ^ 2 / (2 * ((1 - s) * A₁ + s * A₂)) =
      (1 - s) * s * (b₁ * A₂ - b₂ * A₁) ^ 2 / (2 * A₁ * A₂ * ((1 - s) * A₁ + s * A₂)) := by
    field_simp; ring
  have : 0 ≤ (1 - s) * s * (b₁ * A₂ - b₂ * A₁) ^ 2 / (2 * A₁ * A₂ * ((1 - s) * A₁ + s * A₂)) := by
    positivity
  linarith

/-- One coordinate: an affine function plus three convex terms is checked at the endpoints. -/
theorem one {K₁ K₂ K₃ : ℝ → ℝ → ℝ} (k₁ : CK K₁) (k₂ : CK K₂) (k₃ : CK K₃)
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    {C A₁ B₁ A₂ B₂ A₃ B₃ : ℝ → ℝ} (aC : Af C) (a₁ : Af A₁) (b₁ : Af B₁) (a₂ : Af A₂) (b₂ : Af B₂)
    (a₃ : Af A₃) (b₃ : Af B₃) {u v x : ℝ} (hu : u ≤ x) (hv : x ≤ v)
    (pu : 0 < A₁ u ∧ 0 < A₂ u ∧ 0 < A₃ u) (pv : 0 < A₁ v ∧ 0 < A₂ v ∧ 0 < A₃ v)
    (eu : C u + c₁ * K₁ (A₁ u) (B₁ u) + c₂ * K₂ (A₂ u) (B₂ u) + c₃ * K₃ (A₃ u) (B₃ u) ≤ 0)
    (ev : C v + c₁ * K₁ (A₁ v) (B₁ v) + c₂ * K₂ (A₂ v) (B₂ v) + c₃ * K₃ (A₃ v) (B₃ v) ≤ 0) :
    C x + c₁ * K₁ (A₁ x) (B₁ x) + c₂ * K₂ (A₂ x) (B₂ x) + c₃ * K₃ (A₃ x) (B₃ x) ≤ 0 := by
  obtain ⟨s, s0, s1, rfl⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = (1 - s) * u + s * v := by
    rcases hu.eq_or_lt with rfl | h
    · exact ⟨0, le_rfl, zero_le_one, by ring⟩
    · have : 0 < v - u := by linarith
      refine ⟨(x - u) / (v - u), div_nonneg (by linarith) this.le,
        (div_le_one this).mpr (by linarith), ?_⟩
      field_simp; ring
  rw [aC, a₁, b₁, a₂, b₂, a₃, b₃]
  have i₁ := mul_le_mul_of_nonneg_left (k₁ _ _ (B₁ u) (B₁ v) s pu.1 pv.1 s0 s1) hc₁
  have i₂ := mul_le_mul_of_nonneg_left (k₂ _ _ (B₂ u) (B₂ v) s pu.2.1 pv.2.1 s0 s1) hc₂
  have i₃ := mul_le_mul_of_nonneg_left (k₃ _ _ (B₃ u) (B₃ v) s pu.2.2 pv.2.2 s0 s1) hc₃
  have j₁ := mul_nonneg (by linarith : 0 ≤ 1 - s) (neg_nonneg.mpr eu)
  have j₂ := mul_nonneg s0 (neg_nonneg.mpr ev)
  linarith

/-- Multi-affine functions of three variables. -/
structure MA (g : ℝ → ℝ → ℝ → ℝ) : Prop where
  fst : ∀ x z, Af fun r => g r x z
  snd : ∀ r z, Af fun x => g r x z
  trd : ∀ r x, Af fun z => g r x z

/-- A box is checked at its eight vertices. -/
theorem box3 {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    {C A₁ B₁ A₂ B₂ A₃ B₃ : ℝ → ℝ → ℝ → ℝ} (aC : MA C) (a₁ : MA A₁) (b₁ : MA B₁) (a₂ : MA A₂)
    (b₂ : MA B₂) (a₃ : MA A₃) (b₃ : MA B₃) {r₁ r₂ x₁ x₂ z₁ z₂ : ℝ}
    (pos : ∀ r x z, r₁ ≤ r → r ≤ r₂ → x₁ ≤ x → x ≤ x₂ → z₁ ≤ z → z ≤ z₂ →
      0 < A₁ r x z ∧ 0 < A₂ r x z ∧ 0 < A₃ r x z)
    (vert : ∀ r x z, (r = r₁ ∨ r = r₂) → (x = x₁ ∨ x = x₂) → (z = z₁ ∨ z = z₂) →
      C r x z + c₁ * q (A₁ r x z) (B₁ r x z) + c₂ * q (A₂ r x z) (B₂ r x z) +
        c₃ * q (A₃ r x z) (B₃ r x z) ≤ 0)
    {r x z : ℝ} (hr₁ : r₁ ≤ r) (hr₂ : r ≤ r₂) (hx₁ : x₁ ≤ x) (hx₂ : x ≤ x₂) (hz₁ : z₁ ≤ z)
    (hz₂ : z ≤ z₂) :
    C r x z + c₁ * q (A₁ r x z) (B₁ r x z) + c₂ * q (A₂ r x z) (B₂ r x z) +
        c₃ * q (A₃ r x z) (B₃ r x z) ≤ 0 := by
  have hr := hr₁.trans hr₂
  have hx := hx₁.trans hx₂
  have hz := hz₁.trans hz₂
  have s1 : ∀ x z, (x = x₁ ∨ x = x₂) → (z = z₁ ∨ z = z₂) →
      C r x z + c₁ * q (A₁ r x z) (B₁ r x z) + c₂ * q (A₂ r x z) (B₂ r x z) +
        c₃ * q (A₃ r x z) (B₃ r x z) ≤ 0 := by
    intro x z h1 h2
    have bx : x₁ ≤ x ∧ x ≤ x₂ := by rcases h1 with rfl | rfl <;> simp [hx]
    have bz : z₁ ≤ z ∧ z ≤ z₂ := by rcases h2 with rfl | rfl <;> simp [hz]
    exact one CK_q CK_q CK_q hc₁ hc₂ hc₃ (aC.fst x z) (a₁.fst x z) (b₁.fst x z) (a₂.fst x z)
      (b₂.fst x z) (a₃.fst x z) (b₃.fst x z) hr₁ hr₂
      (pos _ _ _ le_rfl hr bx.1 bx.2 bz.1 bz.2) (pos _ _ _ hr le_rfl bx.1 bx.2 bz.1 bz.2)
      (vert _ _ _ (.inl rfl) h1 h2) (vert _ _ _ (.inr rfl) h1 h2)
  have s2 : ∀ z, (z = z₁ ∨ z = z₂) →
      C r x z + c₁ * q (A₁ r x z) (B₁ r x z) + c₂ * q (A₂ r x z) (B₂ r x z) +
        c₃ * q (A₃ r x z) (B₃ r x z) ≤ 0 := by
    intro z h2
    have bz : z₁ ≤ z ∧ z ≤ z₂ := by rcases h2 with rfl | rfl <;> simp [hz]
    exact one CK_q CK_q CK_q hc₁ hc₂ hc₃ (aC.snd r z) (a₁.snd r z) (b₁.snd r z) (a₂.snd r z)
      (b₂.snd r z) (a₃.snd r z) (b₃.snd r z) hx₁ hx₂
      (pos _ _ _ hr₁ hr₂ le_rfl hx bz.1 bz.2) (pos _ _ _ hr₁ hr₂ hx le_rfl bz.1 bz.2)
      (s1 _ _ (.inl rfl) h2) (s1 _ _ (.inr rfl) h2)
  exact one CK_q CK_q CK_q hc₁ hc₂ hc₃ (aC.trd r x) (a₁.trd r x) (b₁.trd r x) (a₂.trd r x)
      (b₂.trd r x) (a₃.trd r x) (b₃.trd r x) hz₁ hz₂
      (pos _ _ _ hr₁ hr₂ hx₁ hx₂ le_rfl hz) (pos _ _ _ hr₁ hr₂ hx₁ hx₂ hz le_rfl)
      (s2 _ (.inl rfl)) (s2 _ (.inr rfl))

/-! ## The two prefixes -/

theorem exists_support {l : ℕ → ℝ} (h0 : ∀ i, 0 ≤ l i) (ha : Antitone l) {N : ℕ} (hN : l N = 0) :
    ∃ n ≤ N, l n = 0 ∧ ∀ i, 0 < l i ↔ i < n := by
  classical
  have ex : ∃ n, l n = 0 := ⟨N, hN⟩
  refine ⟨Nat.find ex, Nat.find_min' ex hN, Nat.find_spec ex, fun i => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra h'
    have := ha (not_lt.mp h'); rw [Nat.find_spec ex] at this; linarith
  · exact lt_of_le_of_ne (h0 i) (Ne.symm (Nat.find_min ex h))

/-- Splitting off the doubly positive complementary pairs. -/
theorem split {m : ℕ} {l v : ℕ → ℝ} {P : ℝ} (hP : 0 ≤ P) (hl : ∀ i, 0 ≤ l i) (hv : ∀ i, 0 ≤ v i)
    {a b : ℕ} (ha : a ≤ m + 1) (hb : b ≤ m + 1) (la : ∀ i, 0 < l i ↔ i < a)
    (vb : ∀ i, 0 < v i ↔ i < b)
    (pair : ∀ i j, 0 < l i → 0 < v j → i + j = m → l i + v j ≤ P) :
    ∑ i ∈ range (m + 1), (l i + v i) ≤ ((m : ℝ) + 1) * P +
      ∑ i ∈ range (min a (m + 1 - b)), (l i - P) + ∑ j ∈ range (min b (m + 1 - a)), (v j - P) := by
  have e1 : ∑ i ∈ range (min a (m + 1 - b)), (l i - P) =
      ∑ i ∈ range (m + 1), if i < min a (m + 1 - b) then l i - P else 0 := by
    rw [← sum_filter]; congr 1; ext i; simp; omega
  have e2 : ∑ i ∈ range (min b (m + 1 - a)), (v i - P) =
      ∑ i ∈ range (m + 1), if i < min b (m + 1 - a) then v i - P else 0 := by
    rw [← sum_filter]; congr 1; ext i; simp; omega
  have e3 : ((m : ℝ) + 1) * P = ∑ i ∈ range (m + 1), P := by simp
  rw [e1, e2, e3, sum_add_distrib, ← sum_range_reflect v,
    ← sum_range_reflect (fun i => if i < min b (m + 1 - a) then v i - P else 0), ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hi := mem_range.mp hi
  simp only [show m + 1 - 1 - i = m - i by omega]
  by_cases h1 : i < a <;> by_cases h2 : m - i < b
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    linarith [pair i (m - i) ((la i).mpr h1) ((vb _).mpr h2) (by omega)]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    have : v (m - i) = 0 := le_antisymm (not_lt.mp (mt (vb _).mp h2)) (hv _)
    linarith
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have : l i = 0 := le_antisymm (not_lt.mp (mt (la _).mp h1)) (hl _)
    linarith
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have : v (m - i) = 0 := le_antisymm (not_lt.mp (mt (vb _).mp h2)) (hv _)
    have : l i = 0 := le_antisymm (not_lt.mp (mt (la _).mp h1)) (hl _)
    linarith

theorem sum_pair (β : ℕ → ℝ) (n : ℕ) : 2 * ∑ i ∈ range n, β (i + 1) =
    ∑ i ∈ range n, (β (i + 1) + β (n - i)) := by
  have : ∑ i ∈ range n, β (n - i) = ∑ i ∈ range n, β (i + 1) := by
    rw [← sum_range_reflect (fun i => β (i + 1)) n]
    exact sum_congr rfl fun i hi => by
      have := mem_range.mp hi; congr 1; omega
  rw [sum_add_distrib, this, two_mul]

/-- The averages `∑_{i≤n} β_i / (n(n+1))` decrease. -/
theorem beta_avg {m : ℕ} {β : ℕ → ℝ} (hadd : ∀ i j, i + j ≤ m → β (i + j) ≤ β i + β j) (n : ℕ)
    (n' : ℕ) (h : n ≤ n') (h' : n' ≤ m) :
    (∑ i ∈ range n', β (i + 1)) * (n * (n + 1)) ≤ (∑ i ∈ range n, β (i + 1)) * (n' * (n' + 1)) := by
  induction n', h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have ih := ih (by omega)
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h1 : (k : ℝ) * β (k + 1) ≤ 2 * ∑ i ∈ range k, β (i + 1) := by
      rw [sum_pair]
      calc (k : ℝ) * β (k + 1) = ∑ i ∈ range k, β (k + 1) := by simp
        _ ≤ _ := sum_le_sum fun i hi => by
          have := mem_range.mp hi
          have := hadd (i + 1) (k - i) (by omega)
          rwa [show i + 1 + (k - i) = k + 1 by omega] at this
    rw [sum_range_succ]
    push_cast
    have hn' : (0 : ℝ) ≤ n * (n + 1) := by positivity
    refine le_of_mul_le_mul_left ?_ hk0
    calc (k : ℝ) * ((∑ i ∈ range k, β (i + 1) + β (k + 1)) * (n * (n + 1)))
        = (k * ∑ i ∈ range k, β (i + 1) + k * β (k + 1)) * (n * (n + 1)) := by ring
      _ ≤ (k * ∑ i ∈ range k, β (i + 1) + 2 * ∑ i ∈ range k, β (i + 1)) * (n * (n + 1)) := by
          gcongr
      _ = ((k : ℝ) + 2) * ((∑ i ∈ range k, β (i + 1)) * (n * (n + 1))) := by ring
      _ ≤ ((k : ℝ) + 2) * ((∑ i ∈ range n, β (i + 1)) * (k * (k + 1))) := by gcongr
      _ = _ := by ring

theorem sum_arith (c : ℝ) (n : ℕ) : ∑ i ∈ range n, ((i : ℝ) + 1) * c = c * (n * (n + 1) / 2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Splitting and formula (B) of §7. -/
theorem two_prefixes {m : ℕ} {r W z : ℝ} {Q : Prop} {l v β : ℕ → ℝ}
    (h : Rows (m + 1) r W Q l v β) (hW : 0 ≤ W) (hz : z * m = 1) {P : ℝ} (hP : 0 ≤ P)
    (pair : ∀ i j, 0 < l i → 0 < v j → i + j = m → l i + v j ≤ P) :
    ∃ (a e : ℕ) (A : ℝ), e ≤ a + 1 ∧ a + 1 ≤ m ∧ (∀ i ≤ a, 0 < l i) ∧ r - 1 ≤ A ∧
      (∀ n ≤ a, ∑ i ∈ range n, ((i : ℝ) + 1) * (z * A) ≤ ∑ i ∈ range n, β (i + 1)) ∧
      (∀ j < e, v j ≤ 1 - r + A - j * (z * A)) ∧
      ∑ i ∈ range (m + 1), (l i + v i) ≤ ((m : ℝ) + 1) * P + ∑ i ∈ range (a + 1), (l i - P) +
        ∑ j ∈ range e, (v j - P) := by
  have hl0 : 0 < l 0 := lt_of_le_of_lt hW h.l0
  obtain ⟨a, ha, -, la⟩ := exists_support h.l_nonneg h.l_anti (h.l_zero (m + 1) le_rfl)
  obtain ⟨b, hb, -, vb⟩ := exists_support h.v_nonneg h.v_anti (h.v_top m (by simp))
  have a0 := (la 0).mp hl0
  have b0 := (vb 0).mp h.v0
  have ba : b ≤ a := by
    by_contra h'
    have h1 := (vb a).mpr (by omega)
    have h2 := (la a).mp (h1.trans_le (h.v_le_l a))
    omega
  have hm : 0 < m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hz0 : 0 < z := pos_of_mul_pos_left (by rw [hz]; exact one_pos) hm'.le
  have sp := split (m := m) hP h.l_nonneg h.v_nonneg ha (by omega) la vb pair
  obtain ⟨a', ha'⟩ : ∃ a', min a (m + 1 - b) = a' + 1 := ⟨min a (m + 1 - b) - 1, by omega⟩
  have refl : ∀ j, 0 < v j → j + a' + 1 ≤ m →
      ((m - j - 1 : ℕ) : ℝ) * (r - 1 + v j) ≤ 2 * ∑ i ∈ range (m - j - 1), β (i + 1) := by
    intro j hj hja
    rw [sum_pair]
    calc ((m - j - 1 : ℕ) : ℝ) * (r - 1 + v j) = ∑ i ∈ range (m - j - 1), (r - 1 + v j) := by
          rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun i hi => by
        have := mem_range.mp hi
        exact h.beta_reflect _ j _ hj (by simp; omega)
  rw [ha'] at sp
  rcases Nat.eq_zero_or_pos a' with rfl | ha0
  · refine ⟨0, min b (m + 1 - a), r, by omega, by omega, fun i hi => (la i).mpr (by omega),
      by linarith, fun n hn => ?_, fun j hj => ?_, sp⟩
    · obtain rfl : n = 0 := by omega
      simp
    · obtain rfl : j = 0 := by omega
      have := (h.v_le_l 0).trans (h.l_le_one 0)
      push_cast; linarith
  · have ha0' : (0 : ℝ) < a' := by exact_mod_cast ha0
    set s := ∑ i ∈ range a', β (i + 1) with hs
    set A := 2 * s * m / (a' * (a' + 1)) with hA
    have hsA : z * A * (a' * (a' + 1) / 2) = s := by
      rw [hA]; field_simp; linear_combination s * hz
    have bd : ∀ j, 0 < v j → j + a' + 1 ≤ m → v j ≤ 1 - r + A - j * (z * A) := by
      intro j hj hja
      have h1 := refl j hj hja
      have h2 := beta_avg h.beta_add a' (m - j - 1) (by omega) (by simp; omega)
      rw [← hs, ← hsA] at h2
      have hM : ((m - j - 1 : ℕ) : ℝ) = m - j - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      have hM0 : (0 : ℝ) < ((m - j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - j - 1)
      generalize (∑ i ∈ range (m - j - 1), β (i + 1)) = s' at h1 h2
      have h3 : s' ≤ z * A * (((m - j - 1 : ℕ) : ℝ) * (((m - j - 1 : ℕ) : ℝ) + 1) / 2) := by
        have hp : (0 : ℝ) < a' * (a' + 1) := by positivity
        refine le_of_mul_le_mul_right ?_ hp
        linarith
      have h4 : r - 1 + v j ≤ z * A * (((m - j - 1 : ℕ) : ℝ) + 1) := by
        refine le_of_mul_le_mul_left ?_ hM0
        linarith
      rw [hM] at h4
      have : z * A * ((m : ℝ) - j - 1 + 1) = A - j * (z * A) := by linear_combination A * hz
      linarith
    refine ⟨a', min b (m + 1 - a), A, by omega, by omega, fun i hi => (la i).mpr (by omega), ?_,
      fun n hn => ?_, fun j hj => bd j ((vb j).mpr (by omega)) (by omega), sp⟩
    · have := bd 0 h.v0 (by omega)
      have := h.v0
      push_cast at *; linarith
    · have h2 := beta_avg h.beta_add n a' hn (by simp; omega)
      rw [sum_arith]
      rw [← hs, ← hsA] at h2
      have hp : (0 : ℝ) < a' * (a' + 1) := by positivity
      refine le_of_mul_le_mul_right ?_ hp
      linarith

/-- The safe prefix for small `A`. -/
theorem second_small {m e : ℕ} {z A r P : ℝ} {v : ℕ → ℝ} (hz : 0 ≤ z) (he : e ≤ m)
    (hv : ∀ j < e, v j ≤ 1 - r + A - j * (z * A)) :
    z * ∑ j ∈ range e, (v j - P) ≤ z * max 0 (1 - r + A - P) + F z m A (1 - r + A - P) := by
  have h1 : ∑ j ∈ range e, (v j - P) ≤
      ∑ j ∈ range (m + 1), max 0 (1 - r + A - P - (j : ℝ) * (z * A)) :=
    (sum_le_sum fun j hj => by
      have := hv j (mem_range.mp hj)
      exact (show v j - P ≤ 1 - r + A - P - (j : ℝ) * (z * A) by linarith).trans
        (le_max_right 0 _)).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => le_max_left _ _)
  refine (mul_le_mul_of_nonneg_left h1 hz).trans (le_of_eq ?_)
  rw [sum_range_succ']; unfold F; push_cast; simp; ring

/-- The safe prefix for intermediate `A`, with the loss caused by the cap `y`. -/
theorem second_mid {m e : ℕ} {z A r P y : ℝ} {v : ℕ → ℝ} (hz : 0 ≤ z) (he : e ≤ m)
    (hv : ∀ j < e, v j ≤ 1 - r + A - j * (z * A)) (hy : ∀ j, v j ≤ y) (hP : P ≤ y) :
    z * ∑ j ∈ range e, (v j - P) ≤
      z * (y - P) + F z m A (1 - r + A - P) - F z m A (1 - r + A - y) := by
  have key : ∀ j : ℕ, 0 ≤ max 0 (1 - r + A - P - ((j : ℝ) + 1) * (z * A)) -
      max 0 (1 - r + A - y - ((j : ℝ) + 1) * (z * A)) := fun j =>
    sub_nonneg.mpr (max_le_max le_rfl (by linarith))
  have h1 : ∑ j ∈ range e, (v j - P) ≤ (y - P) +
      ∑ j ∈ range m, (max 0 (1 - r + A - P - ((j : ℝ) + 1) * (z * A)) -
        max 0 (1 - r + A - y - ((j : ℝ) + 1) * (z * A))) := by
    rcases e with _ | e
    · have := sum_nonneg fun j (_ : j ∈ range m) => key j
      simp only [range_zero, sum_empty]; linarith
    · rw [sum_range_succ', add_comm]
      refine add_le_add (by linarith [hy 0]) ?_
      refine le_trans (sum_le_sum fun j hj => ?_)
        (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : e ≤ m)) fun j _ _ => key j)
      have h1 := hv (j + 1) (by have := mem_range.mp hj; omega)
      push_cast at h1
      rcases le_total (1 - r + A - y - ((j : ℝ) + 1) * (z * A)) 0 with h | h
      · rw [max_eq_left h]
        linarith [le_max_right 0 (1 - r + A - P - ((j : ℝ) + 1) * (z * A))]
      · rw [max_eq_right h]
        linarith [le_max_right 0 (1 - r + A - P - ((j : ℝ) + 1) * (z * A)), hy (j + 1)]
  refine (mul_le_mul_of_nonneg_left h1 hz).trans (le_of_eq ?_)
  rw [sum_sub_distrib]; unfold F; ring

/-- The safe prefix for large `A`: compare with the unsafe one. -/
theorem second_large {e : ℕ} {P x y : ℝ} {l v : ℕ → ℝ} (hvl : ∀ i, v i ≤ l i) (hl : l 0 = x)
    (hy : v 0 ≤ y) (hP : P ≤ y) {a : ℕ} (he : e ≤ a + 1) {z U : ℝ} (hz : 0 ≤ z)
    (hU : ∀ n ≤ a + 1, z * ∑ i ∈ range n, (l i - P) ≤ U) :
    z * ∑ j ∈ range e, (v j - P) ≤ z * (y - x) + U := by
  rcases e with _ | e
  · have := hU 1 (by omega)
    simp [hl] at this ⊢
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hP)]
  · have := hU (e + 1) he
    rw [sum_range_succ'] at this ⊢
    have h2 : ∑ j ∈ range e, (v (j + 1) - P) ≤ ∑ j ∈ range e, (l (j + 1) - P) :=
      sum_le_sum fun j _ => by linarith [hvl (j + 1)]
    have h3 := mul_le_mul_of_nonneg_left h2 hz
    have h4 := mul_le_mul_of_nonneg_left hy hz
    rw [hl] at this
    linarith

/-! ## Dense case: the prefix estimate -/

/-- `U(A)` of §7 with `P = 0`, exact sums. -/
def UF (z : ℝ) (m : ℕ) (θ x A : ℝ) : ℝ :=
  z * x + (F z m (θ * A) (x - (1 - θ) * (1 - x)) + F z m A (2 - x)) / 2

theorem UF_anti {z : ℝ} (hz : 0 ≤ z) (m : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (x : ℝ) {A A' : ℝ} (h : A ≤ A') :
    UF z m θ x A' ≤ UF z m θ x A := by
  unfold UF
  linarith [F_anti hz m (mul_le_mul_of_nonneg_left h hθ) (x - (1 - θ) * (1 - x)),
    F_anti hz m h (2 - x)]

theorem first_dense {m a : ℕ} {z A θ x : ℝ} {l β : ℕ → ℝ} (hz : 0 ≤ z) (ham : a ≤ m) (hl0 : l 0 = x)
    (hx0 : 0 ≤ x) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hβ : Monotone β)
    (hl : ∀ i ≤ a, 2 * l i ≤ max 0 (x - max (1 - x) (β i)) + (2 - x - max (1 - x) (β i)))
    (gr : ∀ n ≤ a, ∑ i ∈ range n, ((i : ℝ) + 1) * (z * A) ≤ ∑ i ∈ range n, β (i + 1)) :
    ∀ n ≤ a + 1, z * ∑ i ∈ range n, (l i - 0) ≤ UF z m θ x A := by
  intro n hn
  have e1 := F_nonneg hz m (θ * A) (x - (1 - θ) * (1 - x))
  have e2 := F_nonneg hz m A (2 - x)
  rcases n with _ | n
  · simp only [range_zero, sum_empty, mul_zero]; unfold UF; nlinarith [mul_nonneg hz hx0]
  have hn : n ≤ a := by omega
  rw [sum_range_succ', hl0]
  simp only [sub_zero]
  have h1 : 2 * ∑ i ∈ range n, l (i + 1) ≤
      ∑ i ∈ range n, max 0 (x - max (1 - x) (β (i + 1))) +
        ∑ i ∈ range n, (2 - x - max (1 - x) (β (i + 1))) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i hi => hl (i + 1) (by have := mem_range.mp hi; omega)
  have h2 : ∑ i ∈ range n, max 0 (x - max (1 - x) (β (i + 1))) ≤
      ∑ i ∈ range n, max 0 (x - ((1 - θ) * (1 - x) + ((i : ℝ) + 1) * (z * (θ * A)))) := by
    refine prefix_pos (fun i => max (1 - x) (β (i + 1))) _
      (fun i j hij => max_le_max le_rfl (hβ (by omega))) x n fun k hk => ?_
    calc ∑ i ∈ range k, ((1 - θ) * (1 - x) + ((i : ℝ) + 1) * (z * (θ * A)))
        = (1 - θ) * ∑ i ∈ range k, (1 - x) + θ * ∑ i ∈ range k, ((i : ℝ) + 1) * (z * A) := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
      _ ≤ (1 - θ) * ∑ i ∈ range k, max (1 - x) (β (i + 1)) +
            θ * ∑ i ∈ range k, max (1 - x) (β (i + 1)) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => le_max_left _ _) (by linarith))
            (mul_le_mul_of_nonneg_left ((gr k (by omega)).trans
              (sum_le_sum fun _ _ => le_max_right _ _)) hθ0)
      _ = _ := by ring
  have h3 : ∑ i ∈ range n, (2 - x - max (1 - x) (β (i + 1))) ≤
      ∑ i ∈ range n, max 0 (2 - x - ((i : ℝ) + 1) * (z * A)) := by
    have : ∑ i ∈ range n, (2 - x - max (1 - x) (β (i + 1))) ≤
        ∑ i ∈ range n, (2 - x - ((i : ℝ) + 1) * (z * A)) := by
      have := (gr n hn).trans (sum_le_sum fun i (_ : i ∈ range n) => le_max_right (1 - x) (β (i + 1)))
      exact (sum_sub_distrib _ _).le.trans ((sub_le_sub_left this _).trans (sum_sub_distrib _ _).ge)
    exact this.trans (sum_le_sum fun _ _ => le_max_right _ _)
  have h4 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add h2 h3)) hz
  rw [mul_add] at h4
  have h5 : z * ∑ i ∈ range n, max 0 (x - ((1 - θ) * (1 - x) + ((i : ℝ) + 1) * (z * (θ * A)))) ≤
      F z m (θ * A) (x - (1 - θ) * (1 - x)) := by
    refine le_trans (le_of_eq ?_) (sum_le_F hz (hn.trans ham))
    congr 1; exact sum_congr rfl fun i _ => by congr 1; ring
  have h6 := sum_le_F (A := A) (b := 2 - x) hz (hn.trans ham)
  unfold UF
  linarith

/-- The four inequalities (D) of §7 with `P = 0`, `H = r`, `t = 0`, exact sums. -/
structure DF (z : ℝ) (m : ℕ) (θ r x y Q : ℝ) : Prop where
  d1 : z * (y - x) + 2 * UF z m θ x r ≤ Q
  d2 : UF z m θ x (r - 1) ≤ Q
  d3 : UF z m θ x (r - 1 + y) + z * y + F z m (r - 1 + y) y ≤ Q
  d4 : UF z m θ x r + z * y + F z m r 1 ≤ Q

theorem dense_of_DF {m : ℕ} {r W z θ y : ℝ} {Q : Prop} {l v β : ℕ → ℝ}
    (h : Rows (m + 1) r W Q l v β) (hW : 0 ≤ W) (hz : z * m = 1) (hm : 0 < m) (hr : 3 < r)
    (hx : 1 / 2 < l 0) (hy : v 0 ≤ y) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (D : DF z m θ r (l 0) y ((1 + z) * W)) :
    ∑ i ∈ range (m + 1), (l i + v i) ≤ ((m + 1 : ℕ) : ℝ) * W := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hz0 : 0 < z := pos_of_mul_pos_left (by rw [hz]; exact one_pos) hm'.le
  have hx1 := h.l_le_one 0
  have hphi := Num.phi_dense hx.le hx1
  have y0 : 0 ≤ y := (h.v_nonneg 0).trans hy
  obtain ⟨a, e, A, hea, ham, la, hA, gr, hv, sp⟩ := two_prefixes h hW hz (le_refl 0)
    (by
      intro i j hi hj hij
      exfalso
      have := h.word j [i] (by simp) hj (by simpa using hi) (by simp; omega)
      rw [hphi] at this
      simp at this
      rw [max_eq_left (by linarith)] at this
      linarith)
  have hl : ∀ i ≤ a, 2 * l i ≤
      max 0 (l 0 - max (1 - l 0) (β i)) + (2 - l 0 - max (1 - l 0) (β i)) := by
    intro i hi
    have b1 := h.beta_le i (la i hi)
    have b2 := h.l_anti (Nat.zero_le i)
    have b3 := la i hi
    rw [Num.phi_two (by linarith) (by linarith), max_eq_right (by linarith)] at b1
    have b4 := le_max_right 0 (l 0 - max (1 - l 0) (β i))
    have b5 := le_max_left 0 (l 0 - max (1 - l 0) (β i))
    rcases le_total (β i) (1 - l 0) with c | c
    · rw [max_eq_left c] at *; linarith
    · rw [max_eq_right c] at *
      rcases le_total (1 - l i - l 0) 0 with c' | c'
      · rw [max_eq_left c'] at b1; linarith
      · rw [max_eq_right c'] at b1; linarith
  have U := first_dense (z := z) (A := A) (θ := θ) (m := m) hz0.le (by omega) rfl (by linarith)
    hθ0.le hθ1 h.beta_mono hl gr
  have U1 := U (a + 1) le_rfl
  have hvy : ∀ j, v j ≤ y := fun j => (h.v_anti (Nat.zero_le j)).trans hy
  -- it suffices to bound the two prefixes
  suffices z * ∑ i ∈ range (a + 1), (l i - 0) + z * ∑ j ∈ range e, (v j - 0) ≤ (1 + z) * W by
    have h2 := mul_le_mul_of_nonneg_left sp hz0.le
    refine le_of_mul_le_mul_left (h2.trans ?_) hz0
    push_cast
    have : z * (((m : ℝ) + 1) * W) = (1 + z) * W := by linear_combination W * hz
    linarith
  rcases le_total r A with c | c
  · have s := second_large h.v_le_l rfl hy y0 hea hz0.le U
    have := UF_anti hz0.le m hθ0.le (l 0) c
    linarith [D.d1]
  have aθ : Af fun s => θ * s := fun u v s => by ring
  have aid : Af fun s => s := fun u v s => by ring
  have ac : ∀ c : ℝ, Af fun _ => c := fun c u v s => by ring
  rcases le_total A (r - 1 + y) with c' | c'
  · have s := second_small (P := 0) hz0.le (by omega : e ≤ m) hv
    have k := one (CK_F hz0.le m) (CK_F hz0.le m) (CK_F hz0.le m) (c₁ := 1 / 2) (c₂ := 1 / 2)
      (c₃ := 1) (by norm_num) (by norm_num) (by norm_num)
      (C := fun A => z * l 0 - (1 + z) * W + z * (1 - r + A)) (A₁ := fun A => θ * A)
      (A₂ := fun A => A) (A₃ := fun A => A) (B₁ := fun _ => l 0 - (1 - θ) * (1 - l 0))
      (B₂ := fun _ => 2 - l 0) (B₃ := fun A => 1 - r + A)
      (fun u v s => by ring) aθ (ac _) aid (ac _) aid (fun u v s => by ring) hA c'
      ⟨mul_pos hθ0 (by linarith), by linarith, by linarith⟩
      ⟨mul_pos hθ0 (by linarith), by linarith, by linarith⟩
      (by
        have := D.d2
        rw [F_zero hz0.le m (by linarith) (by linarith : 1 - r + (r - 1) ≤ 0)]
        unfold UF at this; linarith)
      (by
        have := D.d3
        rw [show 1 - r + (r - 1 + y) = y by ring]
        unfold UF at this; linarith)
    simp only [sub_zero] at s ⊢ 
    simp only [sub_zero] at U1
    rw [max_eq_right (by linarith)] at s
    unfold UF at U1
    linarith
  · have s := second_mid (P := 0) hz0.le (by omega : e ≤ m) hv hvy y0
    have f0 := F_nonneg hz0.le m A (1 - r + A - y)
    have k := one (CK_F hz0.le m) (CK_F hz0.le m) (CK_F hz0.le m) (c₁ := 1 / 2) (c₂ := 1 / 2)
      (c₃ := 1) (by norm_num) (by norm_num) (by norm_num)
      (C := fun A => z * l 0 - (1 + z) * W + z * y) (A₁ := fun A => θ * A)
      (A₂ := fun A => A) (A₃ := fun A => A) (B₁ := fun _ => l 0 - (1 - θ) * (1 - l 0))
      (B₂ := fun _ => 2 - l 0) (B₃ := fun A => 1 - r + A)
      (ac _) aθ (ac _) aid (ac _) aid (fun u v s => by ring) c' c
      ⟨mul_pos hθ0 (by linarith), by linarith, by linarith⟩
      ⟨mul_pos hθ0 (by linarith), by linarith, by linarith⟩
      (by
        have := D.d3
        rw [show 1 - r + (r - 1 + y) = y by ring]
        unfold UF at this; linarith)
      (by
        have := D.d4
        rw [show 1 - r + r = 1 by ring]
        unfold UF at this; linarith)
    simp only [sub_zero] at s ⊢ 
    simp only [sub_zero] at U1
    unfold UF at U1
    linarith

/-! ## Dense case: endpoint checks -/

def d1 (θ w r x y z : ℝ) : ℝ := (z * (x + y) - (1 + z) * w) +
  1 * q (θ * r) (x - (1 - θ) * (1 - x) - z * (θ * r) / 2) + 1 * q r (2 - x - z * r / 2) + 0 * q 1 0

def d2 (θ w r x z : ℝ) : ℝ := (z * x - (1 + z) * w) +
  1 / 2 * q (θ * (r - 1)) (x - (1 - θ) * (1 - x) - z * (θ * (r - 1)) / 2) +
    1 / 2 * q (r - 1) (2 - x - z * (r - 1) / 2) + 0 * q 1 0

def d3 (θ w r x y z : ℝ) : ℝ := (z * (x + y) - (1 + z) * w) +
  1 / 2 * q (θ * (r - 1 + y)) (x - (1 - θ) * (1 - x) - z * (θ * (r - 1 + y)) / 2) +
    1 / 2 * q (r - 1 + y) (2 - x - z * (r - 1 + y) / 2) +
    1 * q (r - 1 + y) (y - z * (r - 1 + y) / 2)

def d4 (θ w r x y z : ℝ) : ℝ := (z * (x + y) - (1 + z) * w) +
  1 / 2 * q (θ * r) (x - (1 - θ) * (1 - x) - z * (θ * r) / 2) +
    1 / 2 * q r (2 - x - z * r / 2) + 1 * q r (1 - z * r / 2)

/-- The four inequalities with real integrals instead of sums. -/
def DQ (θ w r x y z : ℝ) : Prop :=
  d1 θ w r x y z ≤ 0 ∧ d2 θ w r x z ≤ 0 ∧ d3 θ w r x y z ≤ 0 ∧ d4 θ w r x y z ≤ 0

theorem DF_of_DQ {z : ℝ} (hz : 0 < z) (m : ℕ) {θ w W r x y : ℝ} (hθ : 0 < θ) (hr : 3 ≤ r) (hy : 0 ≤ y)
    (hw : w ≤ W) (h : DQ θ w r x y z) : DF z m θ r x y ((1 + z) * W) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold d1 at h1; unfold d2 at h2; unfold d3 at h3; unfold d4 at h4
  have hw' : (1 + z) * w ≤ (1 + z) * W := mul_le_mul_of_nonneg_left hw (by linarith)
  have f1 := fun A (hA : 0 < A) => F_le_q hz (mul_pos hθ hA) m (x - (1 - θ) * (1 - x))
  have f2 := fun A (hA : 0 < A) b => F_le_q hz hA m b
  constructor <;> unfold UF
  · linarith [f1 r (by linarith), f2 r (by linarith) (2 - x)]
  · linarith [f1 (r - 1) (by linarith), f2 (r - 1) (by linarith) (2 - x)]
  · linarith [f1 (r - 1 + y) (by linarith), f2 (r - 1 + y) (by linarith) (2 - x),
      f2 (r - 1 + y) (by linarith) y]
  · linarith [f1 r (by linarith), f2 r (by linarith) (2 - x), f2 r (by linarith) 1]

/-- `x`, `y` are bilinear in `(r,s)`; the inequalities are checked at eight vertices. -/
theorem DQ_box {θ w₀ w₁ a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ r₁ r₂ s₁ s₂ z₁ z₂ : ℝ} (hθ : 0 < θ) (hr : 3 ≤ r₁)
    (hy : ∀ r s, r₁ ≤ r → r ≤ r₂ → s₁ ≤ s → s ≤ s₂ → 0 ≤ b₀ + b₁ * r + b₂ * s + b₃ * (r * s))
    (vert : ∀ r s z, (r = r₁ ∨ r = r₂) → (s = s₁ ∨ s = s₂) → (z = z₁ ∨ z = z₂) →
      DQ θ (w₀ + w₁ * r) r (a₀ + a₁ * r + a₂ * s + a₃ * (r * s))
        (b₀ + b₁ * r + b₂ * s + b₃ * (r * s)) z)
    {r s z : ℝ} (hr₁ : r₁ ≤ r) (hr₂ : r ≤ r₂) (hs₁ : s₁ ≤ s) (hs₂ : s ≤ s₂) (hz₁ : z₁ ≤ z)
    (hz₂ : z ≤ z₂) :
    DQ θ (w₀ + w₁ * r) r (a₀ + a₁ * r + a₂ * s + a₃ * (r * s))
        (b₀ + b₁ * r + b₂ * s + b₃ * (r * s)) z := by
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact box3 zero_le_one zero_le_one le_rfl
      (C := fun r s z => z * ((a₀ + a₁ * r + a₂ * s + a₃ * (r * s)) +
        (b₀ + b₁ * r + b₂ * s + b₃ * (r * s))) - (1 + z) * (w₀ + w₁ * r))
      (A₁ := fun r _ _ => θ * r) (A₂ := fun r _ _ => r) (A₃ := fun _ _ _ => 1)
      (B₁ := fun r s z => (a₀ + a₁ * r + a₂ * s + a₃ * (r * s)) -
        (1 - θ) * (1 - (a₀ + a₁ * r + a₂ * s + a₃ * (r * s))) - z * (θ * r) / 2)
      (B₂ := fun r s z => 2 - (a₀ + a₁ * r + a₂ * s + a₃ * (r * s)) - z * r / 2)
      (B₃ := fun _ _ _ => 0)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (fun r s z h1 _ _ _ _ _ => ⟨mul_pos hθ (by linarith), by linarith, one_pos⟩)
      (fun r s z h1 h2 h3 => (vert r s z h1 h2 h3).1) hr₁ hr₂ hs₁ hs₂ hz₁ hz₂
  · exact box3 hh hh le_rfl
      (C := fun r s z => z * (a₀ + a₁ * r + a₂ * s + a₃ * (r * s)) - (1 + z) * (w₀ + w₁ * r))
      (A₁ := fun r _ _ => θ * (r - 1)) (A₂ := fun r _ _ => r - 1) (A₃ := fun _ _ _ => 1)
      (B₁ := fun r s z => (a₀ + a₁ * r + a₂ * s + a₃ * (r * s)) -
        (1 - θ) * (1 - (a₀ + a₁ * r + a₂ * s + a₃ * (r * s))) - z * (θ * (r - 1)) / 2)
      (B₂ := fun r s z => 2 - (a₀ + a₁ * r + a₂ * s + a₃ * (r * s)) - z * (r - 1) / 2)
      (B₃ := fun _ _ _ => 0)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (fun r s z h1 _ _ _ _ _ => ⟨mul_pos hθ (by linarith), by linarith, one_pos⟩)
      (fun r s z h1 h2 h3 => (vert r s z h1 h2 h3).2.1) hr₁ hr₂ hs₁ hs₂ hz₁ hz₂
  · exact box3 hh hh zero_le_one
      (C := fun r s z => z * ((a₀ + a₁ * r + a₂ * s + a₃ * (r * s)) +
        (b₀ + b₁ * r + b₂ * s + b₃ * (r * s))) - (1 + z) * (w₀ + w₁ * r))
      (A₁ := fun r s _ => θ * (r - 1 + (b₀ + b₁ * r + b₂ * s + b₃ * (r * s))))
      (A₂ := fun r s _ => r - 1 + (b₀ + b₁ * r + b₂ * s + b₃ * (r * s)))
      (A₃ := fun r s _ => r - 1 + (b₀ + b₁ * r + b₂ * s + b₃ * (r * s)))
      (B₁ := fun r s z => (a₀ + a₁ * r + a₂ * s + a₃ * (r * s)) -
        (1 - θ) * (1 - (a₀ + a₁ * r + a₂ * s + a₃ * (r * s))) -
        z * (θ * (r - 1 + (b₀ + b₁ * r + b₂ * s + b₃ * (r * s)))) / 2)
      (B₂ := fun r s z => 2 - (a₀ + a₁ * r + a₂ * s + a₃ * (r * s)) -
        z * (r - 1 + (b₀ + b₁ * r + b₂ * s + b₃ * (r * s))) / 2)
      (B₃ := fun r s z => (b₀ + b₁ * r + b₂ * s + b₃ * (r * s)) -
        z * (r - 1 + (b₀ + b₁ * r + b₂ * s + b₃ * (r * s))) / 2)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (fun r s z h1 h2 h3 h4 _ _ => by
        have := hy r s h1 h2 h3 h4
        exact ⟨mul_pos hθ (by linarith), by linarith, by linarith⟩)
      (fun r s z h1 h2 h3 => (vert r s z h1 h2 h3).2.2.1) hr₁ hr₂ hs₁ hs₂ hz₁ hz₂
  · exact box3 hh hh zero_le_one
      (C := fun r s z => z * ((a₀ + a₁ * r + a₂ * s + a₃ * (r * s)) +
        (b₀ + b₁ * r + b₂ * s + b₃ * (r * s))) - (1 + z) * (w₀ + w₁ * r))
      (A₁ := fun r _ _ => θ * r) (A₂ := fun r _ _ => r) (A₃ := fun r _ _ => r)
      (B₁ := fun r s z => (a₀ + a₁ * r + a₂ * s + a₃ * (r * s)) -
        (1 - θ) * (1 - (a₀ + a₁ * r + a₂ * s + a₃ * (r * s))) - z * (θ * r) / 2)
      (B₂ := fun r s z => 2 - (a₀ + a₁ * r + a₂ * s + a₃ * (r * s)) - z * r / 2)
      (B₃ := fun r _ z => 1 - z * r / 2)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (fun r s z h1 _ _ _ _ _ => ⟨mul_pos hθ (by linarith), by linarith, by linarith⟩)
      (fun r s z h1 h2 h3 => (vert r s z h1 h2 h3).2.2.2) hr₁ hr₂ hs₁ hs₂ hz₁ hz₂

/-- The budget line `w₀ + w₁ r` on `[r₁,r₂]`. -/
def Piece (r₁ r₂ w₀ w₁ r W : ℝ) : Prop := r₁ ≤ r ∧ r ≤ r₂ ∧ w₀ + w₁ * r ≤ W

/-- The budget `W_*` for `3 ≤ r ≤ 6`. -/
def Budget (r W : ℝ) : Prop :=
  Piece 3 (220 / 67) 2 (-1 / 2) r W ∨ Piece (220 / 67) 4 (28 / 69) (-1 / 69) r W ∨
  Piece 4 (30 / 7) 2 (-2 / 5) r W ∨ Piece (30 / 7) 5 0 (1 / 15) r W ∨
  Piece 5 (21 / 4) 2 (-1 / 3) r W ∨ Piece (21 / 4) 6 0 (1 / 21) r W

open Erdos361.W0Contract in
theorem budget {r W : ℝ} (h3 : 3 ≤ r) (h6 : r ≤ 6) (hW : 2 * (r * envelope (1 / r)) ≤ W) :
    Budget r W := by
  have hr : 0 < r := by linarith
  unfold Budget Piece
  rcases le_total r 4 with h4 | h4
  · obtain ⟨a, b, -⟩ := Num.W_three h3 h4 hW
    rcases le_total r (220 / 67) with h | h
    · left; exact ⟨h3, h, by linarith⟩
    · right; left; exact ⟨h, h4, by linarith⟩
  rcases le_total r 5 with h5 | h5
  · have a := Num.W_ge_line hr hW 4 (by norm_num) (by norm_num; exact h4) (by norm_num; exact h5)
    have b := Num.W_ge_band hr hW 4 (by norm_num; exact h5)
    norm_num at a b
    rcases le_total r (30 / 7) with h | h
    · right; right; left; exact ⟨h4, h, by linarith⟩
    · right; right; right; left; exact ⟨h, h5, by linarith⟩
  · have a := Num.W_ge_line hr hW 5 (by norm_num) (by norm_num; exact h5) (by norm_num; exact h6)
    have b := Num.W_ge_band hr hW 5 (by norm_num; exact h6)
    norm_num at a b
    rcases le_total r (21 / 4) with h | h
    · right; right; right; right; left; exact ⟨h5, h, by linarith⟩
    · right; right; right; right; right; exact ⟨h, h6, by linarith⟩

/-- Exact rational evaluation at the eight vertices. -/
macro "dense_vertices" : tactic => `(tactic|
  (intro r s z h1 h2 h3
   rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> subst h1 <;>
     subst h2 <;> subst h3 <;> norm_num [DQ, d1, d2, d3, d4, q]))

theorem piece_box {θ w₀ w₁ r₁ r₂ s₁ s₂ z₁ z₂ r s z W : ℝ} (h : Piece r₁ r₂ w₀ w₁ r W)
    (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) (hθ : 0 < θ) (hr : 3 ≤ r₁)
    (hy : ∀ r s, r₁ ≤ r → r ≤ r₂ → s₁ ≤ s → s ≤ s₂ → 0 ≤ b₀ + b₁ * r + b₂ * s + b₃ * (r * s))
    (hs₁ : s₁ ≤ s) (hs₂ : s ≤ s₂) (hz₁ : z₁ ≤ z) (hz₂ : z ≤ z₂) {x y : ℝ}
    (hx : x = a₀ + a₁ * r + a₂ * s + a₃ * (r * s)) (hy' : y = b₀ + b₁ * r + b₂ * s + b₃ * (r * s))
    (vert : ∀ r s z, (r = r₁ ∨ r = r₂) → (s = s₁ ∨ s = s₂) → (z = z₁ ∨ z = z₂) →
      DQ θ (w₀ + w₁ * r) r (a₀ + a₁ * r + a₂ * s + a₃ * (r * s))
        (b₀ + b₁ * r + b₂ * s + b₃ * (r * s)) z) : ∃ w ≤ W, DQ θ w r x y z := by
  subst hx hy'
  exact ⟨_, h.2.2, DQ_box hθ hr hy vert h.1 h.2.1 hs₁ hs₂ hz₁ hz₂⟩

/-- First row of the table. -/
theorem dense_row1 {r W x z : ℝ} (hb : Budget r W) (hx : 1 / 2 ≤ x) (hx' : x ≤ 3 / 5) (hz : 0 ≤ z)
    (hz' : z ≤ 1 / 10) :
    ∃ w ≤ W, DQ (1 / 3) w r x x z := by
  rcases hb with h | h | h | h | h | h <;>
  · refine piece_box h 0 0 1 0 0 0 1 0 (by norm_num) (by norm_num) (fun r s _ _ _ _ => by linarith)
      hx hx' hz hz' (by ring) (by ring) ?_
    dense_vertices

/-- Second and third rows. -/
theorem dense_row2 {r W x z : ℝ} (hb : Budget r W) (hx : 3 / 5 ≤ x) (hx' : x ≤ 1) (hz : 0 ≤ z)
    (hz' : z ≤ 1 / 16) :
    ∃ w ≤ W, DQ 1 w r x x z := by
  rcases hb with h | h | h | h | h | h <;>
  · refine piece_box h 0 0 1 0 0 0 1 0 (by norm_num) (by norm_num) (fun r s _ _ _ _ => by linarith)
      hx hx' hz hz' (by ring) (by ring) ?_
    dense_vertices

/-- Second row alone. -/
theorem dense_left {r W z : ℝ} (hb : Budget r W) (hz : 0 ≤ z) (hz' : z ≤ 1 / 10) :
    ∃ w ≤ W, DQ 1 w r (3 / 5) (3 / 5) z := by
  rcases hb with h | h | h | h | h | h <;>
  · refine piece_box h (3 / 5) 0 0 0 (3 / 5) 0 0 0 (by norm_num) (by norm_num) (fun r s _ _ _ _ => by linarith)
      (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) hz hz' (by ring) (by ring) ?_
    dense_vertices

set_option maxHeartbeats 1000000 in
/-- `p = 11`, `ν ∈ pG`, between the second and the last row. -/
theorem dense_short_left11 {r W s : ℝ} (hb : Budget r W) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∃ w ≤ W, DQ 1 w r (3 / 5 + s * (2 / 5 - r / 22)) (3 / 5 + s * (2 / 5 - r / 22)) (1 / 10) := by
  rcases hb with h | h | h | h | h | h <;>
  · refine piece_box h (3 / 5) 0 (2 / 5) (-1 / 22) (3 / 5) 0 (2 / 5) (-1 / 22) (by norm_num) (by norm_num) (fun r s _ _ _ _ => by nlinarith)
      hs hs' (le_refl (1 / 10 : ℝ)) (le_refl (1 / 10 : ℝ)) (by ring) (by ring) ?_
    dense_vertices

set_option maxHeartbeats 1000000 in
/-- `p = 11`, `ν ∈ pG`, last row. -/
theorem dense_short_right11 {r W s : ℝ} (hb : Budget r W) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∃ w ≤ W, DQ 1 w r (1 - s * r / 22) (1 - r / 11 + s * r / 22) (1 / 10) := by
  rcases hb with h | h | h | h | h | h <;>
  · refine piece_box h 1 0 0 (-1 / 22) 1 (-1 / 11) 0 (1 / 22) (by norm_num) (by norm_num) (fun r s _ _ _ _ => by nlinarith)
      hs hs' (le_refl (1 / 10 : ℝ)) (le_refl (1 / 10 : ℝ)) (by ring) (by ring) ?_
    dense_vertices

set_option maxHeartbeats 1000000 in
/-- `p = 13`, `ν ∈ pG`, between the second and the last row. -/
theorem dense_short_left13 {r W s : ℝ} (hb : Budget r W) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∃ w ≤ W, DQ 1 w r (3 / 5 + s * (2 / 5 - r / 26)) (3 / 5 + s * (2 / 5 - r / 26)) (1 / 12) := by
  rcases hb with h | h | h | h | h | h <;>
  · refine piece_box h (3 / 5) 0 (2 / 5) (-1 / 26) (3 / 5) 0 (2 / 5) (-1 / 26) (by norm_num) (by norm_num) (fun r s _ _ _ _ => by nlinarith)
      hs hs' (le_refl (1 / 12 : ℝ)) (le_refl (1 / 12 : ℝ)) (by ring) (by ring) ?_
    dense_vertices

set_option maxHeartbeats 1000000 in
/-- `p = 13`, `ν ∈ pG`, last row. -/
theorem dense_short_right13 {r W s : ℝ} (hb : Budget r W) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∃ w ≤ W, DQ 1 w r (1 - s * r / 26) (1 - r / 13 + s * r / 26) (1 / 12) := by
  rcases hb with h | h | h | h | h | h <;>
  · refine piece_box h 1 0 0 (-1 / 26) 1 (-1 / 13) 0 (1 / 26) (by norm_num) (by norm_num) (fun r s _ _ _ _ => by nlinarith)
      hs hs' (le_refl (1 / 12 : ℝ)) (le_refl (1 / 12 : ℝ)) (by ring) (by ring) ?_
    dense_vertices

/-- `x = 1`: the second inequality. -/
theorem dense_right_d2 {r W z : ℝ} (hb : Budget r W) (hz : 0 ≤ z) (hz' : z ≤ 1 / 10) :
    ∃ w ≤ W, d2 1 w r 1 z ≤ 0 := by
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have key : ∀ r₁ r₂ w₀ w₁ : ℝ, 3 ≤ r₁ → Piece r₁ r₂ w₀ w₁ r W →
      (∀ r s z, (r = r₁ ∨ r = r₂) → (s = (0 : ℝ) ∨ s = 0) → (z = 0 ∨ z = 1 / 10) →
        d2 1 (w₀ + w₁ * r) r 1 z ≤ 0) → ∃ w ≤ W, d2 1 w r 1 z ≤ 0 := by
    intro r₁ r₂ w₀ w₁ h3 h vert
    refine ⟨_, h.2.2, ?_⟩
    exact box3 hh hh le_rfl (C := fun r _ z => z * 1 - (1 + z) * (w₀ + w₁ * r))
      (A₁ := fun r _ _ => 1 * (r - 1)) (A₂ := fun r _ _ => r - 1) (A₃ := fun _ _ _ => 1)
      (B₁ := fun r _ z => 1 - (1 - 1) * (1 - 1) - z * (1 * (r - 1)) / 2)
      (B₂ := fun r _ z => 2 - 1 - z * (r - 1) / 2) (B₃ := fun _ _ _ => 0)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring) (by constructor <;> intro _ _ u v t <;> ring)
      (by constructor <;> intro _ _ u v t <;> ring)
      (fun r s z h1 _ _ _ _ _ => ⟨by linarith, by linarith, one_pos⟩)
      vert h.1 h.2.1 (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) hz hz'
  rcases hb with h | h | h | h | h | h <;>
  · refine key _ _ _ _ (by norm_num) h ?_
    dense_vertices

/-! ## Dense case: conclusion -/

/-- `2 P_p(1/r) r` is the exact sum at `x = y = 1`. -/
theorem stair_eq {m : ℕ} (hm : 0 < m) {z r : ℝ} (hz : z * m = 1) (hr1 : 1 ≤ r) :
    (1 + z) * (2 * (r * Erdos361.Final.stair (m + 1) (1 / r))) = 2 * z + 2 * F z m r 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hz' : z = 1 / m := by field_simp; linarith
  have hr : 0 < r := by linarith
  have e : r * ∑ j ∈ range m, max 0 (1 / r - (j : ℝ) / (m : ℕ)) =
      ∑ j ∈ range m, max 0 (1 - (j : ℝ) * (z * r)) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_max_of_nonneg _ _ hr.le, mul_zero, hz']
    congr 1; field_simp
  have e2 : ∑ j ∈ range m, max 0 (1 - (j : ℝ) * (z * r)) =
      1 + ∑ i ∈ range m, max 0 (1 - ((i : ℝ) + 1) * (z * r)) := by
    have h1 := sum_range_succ (fun j : ℕ => max 0 (1 - (j : ℝ) * (z * r))) m
    have h2 := sum_range_succ' (fun j : ℕ => max 0 (1 - (j : ℝ) * (z * r))) m
    have h3 : 1 - (m : ℝ) * (z * r) ≤ 0 := by
      have : (m : ℝ) * (z * r) = r := by linear_combination r * hz
      linarith
    rw [max_eq_left h3] at h1
    push_cast at h2
    rw [zero_mul, sub_zero, max_eq_right (zero_le_one)] at h2
    linarith
  unfold Erdos361.Final.stair F
  rw [Nat.add_sub_cancel, mul_div_assoc', e, e2]
  have e3 : (1 + z) / ((m + 1 : ℕ) : ℝ) = z := by
    push_cast; rw [div_eq_iff (by positivity)]; linear_combination -hz
  calc _ = 2 * ((1 + z) / ((m + 1 : ℕ) : ℝ)) *
        (1 + ∑ i ∈ range m, max 0 (1 - ((i : ℝ) + 1) * (z * r))) := by ring
    _ = _ := by rw [e3]; ring

/-- For `θ = 1`, `y = x` the four inequalities are convex in `x`. -/
theorem DF_interp {m : ℕ} {z r Q x : ℝ} (hz : 0 ≤ z) (hr : 3 ≤ r) (hx : 3 / 5 ≤ x) (hx' : x ≤ 1)
    (D0 : DF z m 1 r (3 / 5) (3 / 5) Q) (D1 : DF z m 1 r 1 1 Q) : DF z m 1 r x x Q := by
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have k := CK_F hz m
  obtain ⟨a1, a2, a3, a4⟩ := D0
  obtain ⟨b1, b2, b3, b4⟩ := D1
  unfold UF at *
  constructor <;> unfold UF
  · have := one k k k (c₁ := 1) (c₂ := 1) (c₃ := 0) zero_le_one zero_le_one le_rfl (C := fun x => z * (x - x) + 2 * (z * x) - Q)
      (A₁ := fun _ => 1 * r) (A₂ := fun _ => r) (A₃ := fun _ => 1)
      (B₁ := fun x => x - (1 - 1) * (1 - x)) (B₂ := fun x => 2 - x) (B₃ := fun _ => 0)
      (fun u v s => by ring) (fun u v s => by ring) (fun u v s => by ring) (fun u v s => by ring)
      (fun u v s => by ring) (fun u v s => by ring) (fun u v s => by ring) hx hx'
      ⟨by linarith, by linarith, one_pos⟩ ⟨by linarith, by linarith, one_pos⟩
      (le_trans (le_of_eq (by ring)) (sub_nonpos.mpr a1))
      (le_trans (le_of_eq (by ring)) (sub_nonpos.mpr b1))
    exact sub_nonpos.mp (le_trans (le_of_eq (by ring)) this)
  · have := one k k k hh hh le_rfl (C := fun x => z * x - Q)
      (A₁ := fun _ => 1 * (r - 1)) (A₂ := fun _ => r - 1) (A₃ := fun _ => 1)
      (B₁ := fun x => x - (1 - 1) * (1 - x)) (B₂ := fun x => 2 - x) (B₃ := fun _ => 0)
      (fun u v s => by ring) (fun u v s => by ring) (fun u v s => by ring) (fun u v s => by ring)
      (fun u v s => by ring) (fun u v s => by ring) (fun u v s => by ring) hx hx'
      ⟨by linarith, by linarith, one_pos⟩ ⟨by linarith, by linarith, one_pos⟩
      (by linarith) (by linarith)
    linarith
  · have := one k k k hh hh zero_le_one (C := fun x => z * x + z * x - Q)
      (A₁ := fun x => 1 * (r - 1 + x)) (A₂ := fun x => r - 1 + x) (A₃ := fun x => r - 1 + x)
      (B₁ := fun x => x - (1 - 1) * (1 - x)) (B₂ := fun x => 2 - x) (B₃ := fun x => x)
      (fun u v s => by ring) (fun u v s => by ring) (fun u v s => by ring) (fun u v s => by ring)
      (fun u v s => by ring) (fun u v s => by ring) (fun u v s => by ring) hx hx'
      ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩
      (by linarith) (by linarith)
    linarith
  · have := one k k k hh hh zero_le_one (C := fun x => z * x + z * x - Q)
      (A₁ := fun _ => 1 * r) (A₂ := fun _ => r) (A₃ := fun _ => r)
      (B₁ := fun x => x - (1 - 1) * (1 - x)) (B₂ := fun x => 2 - x) (B₃ := fun _ => 1)
      (fun u v s => by ring) (fun u v s => by ring) (fun u v s => by ring) (fun u v s => by ring)
      (fun u v s => by ring) (fun u v s => by ring) (fun u v s => by ring) hx hx'
      ⟨by linarith, by linarith, by linarith⟩ ⟨by linarith, by linarith, by linarith⟩
      (by linarith) (by linarith)
    linarith

/-- The right end `x = y = 1` when the prime staircase is paid. -/
theorem DF_right {m : ℕ} {z r W : ℝ} (hm : 0 < m) (hz : z * m = 1) (hz0 : 0 < z)
    (hz' : z ≤ 1 / 10) (hr : 3 ≤ r) (hb : Budget r W)
    (hW : 2 * (r * Erdos361.Final.stair (m + 1) (1 / r)) ≤ W) :
    DF z m 1 r 1 1 ((1 + z) * W) := by
  have s := mul_le_mul_of_nonneg_left hW (by linarith : 0 ≤ 1 + z)
  rw [stair_eq hm hz (by linarith)] at s
  obtain ⟨w, hw, h2⟩ := dense_right_d2 hb hz0.le hz'
  have hw' : (1 + z) * w ≤ (1 + z) * W := mul_le_mul_of_nonneg_left hw (by linarith)
  have e : UF z m 1 1 r = z + F z m r 1 := by unfold UF; norm_num
  have e' : r - 1 + 1 = r := by ring
  constructor
  · rw [e]; linarith
  · unfold d2 at h2; unfold UF
    have f1 := F_le_q hz0 (by linarith : 0 < 1 * (r - 1)) m (1 - (1 - 1) * (1 - 1))
    have f2 := F_le_q hz0 (by linarith : 0 < r - 1) m (2 - 1)
    linarith
  · rw [e', e]; linarith
  · rw [e]; linarith

end Erdos361.Paper.Mid

namespace Erdos361.Paper
open Mid

/-- §11, dense case: `3 < r ≤ 6`, `p ≥ 11`, `l 0 > 1/2`. -/
theorem lowCount_mid_dense : ∀ (p : ℕ) (r W : ℝ) (A : Prop) (l v β : ℕ → ℝ),
    LowRows p r W A l v β → 11 ≤ p → r ≤ 6 → 1 / 2 < l 0 →
    ∑ i ∈ Finset.range p, (l i + v i) ≤ p * W := by
  intro p r W A l v β h hp hr6 hx
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have hr3 := h.lt_r
  have hb := budget hr3.le hr6 h.env
  have hW : 0 ≤ W := by
    have := Num.W_ge_band (by linarith) h.env 5 (by norm_num; exact hr6)
    exact le_trans (by positivity) this
  have hm : 0 < m := by omega
  have hm' : (10 : ℝ) ≤ m := by exact_mod_cast (by omega : 10 ≤ m)
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = 1 / m := ⟨_, rfl⟩
  have hzm : z * m = 1 := by rw [hz]; field_simp
  have hz0 : 0 < z := by rw [hz]; positivity
  have hz1 : z ≤ 1 / 10 := by rw [hz]; exact one_div_le_one_div_of_le (by norm_num) hm'
  have hx1 := h.l_le_one 0
  have hvl := h.v_le_l 0
  have fin := fun (θ y : ℝ) (hy : v 0 ≤ y) (h0 : 0 < θ) (h1 : θ ≤ 1)
    (D : ∃ w ≤ W, DQ θ w r (l 0) y z) =>
    show ∑ i ∈ Finset.range (m + 1), (l i + v i) ≤ ((m + 1 : ℕ) : ℝ) * W by
      obtain ⟨w, hw, D⟩ := D
      exact dense_of_DF h.toRows hW hzm hm hr3 hx hy h0 h1
        (DF_of_DQ hz0 m h0 hr3.le ((h.v_nonneg 0).trans hy) hw D)
  rcases le_total (l 0) (3 / 5) with hx2 | hx2
  · exact fin (1 / 3) (l 0) hvl (by norm_num) (by norm_num) (dense_row1 hb hx.le hx2 hz0.le hz1)
  by_cases hA : A
  · have sh := h.short hA
    by_cases h17 : 17 ≤ m + 1
    · have : z ≤ 1 / 16 := by
        rw [hz]
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 16 ≤ m))
      exact fin 1 (l 0) hvl one_pos le_rfl (dense_row2 hb hx2 hx1 hz0.le this)
    have hp' := h.prime
    have : m = 10 ∨ m = 12 := by
      have h1 : m < 16 := by omega
      have h2 : 10 ≤ m := by omega
      interval_cases m <;> first | (left; rfl) | (right; rfl) | (exfalso; revert hp'; norm_num)
    rcases this with rfl | rfl <;> norm_num at sh hz
    · rcases le_total (l 0) (1 - r / 22) with c | c
      · refine fin 1 (l 0) hvl one_pos le_rfl ?_
        have hd : 0 < 2 / 5 - r / 22 := by linarith
        have := dense_short_left11 hb (s := (l 0 - 3 / 5) / (2 / 5 - r / 22))
          (div_nonneg (by linarith) hd.le) ((div_le_one hd).mpr (by linarith))
        rw [div_mul_cancel₀ _ hd.ne'] at this
        rw [hz]; convert this using 4 <;> ring
      · refine fin 1 (2 - r / 11 - l 0) ?_ one_pos le_rfl ?_
        · rcases sh with sh | sh <;> linarith [h.v_nonneg 0]
        have hr0 : 0 < r := by linarith
        have := dense_short_right11 hb (s := (1 - l 0) * 22 / r)
          (div_nonneg (by linarith) hr0.le) ((div_le_one hr0).mpr (by linarith))
        rw [div_mul_cancel₀ _ hr0.ne'] at this
        rw [hz]; convert this using 4 <;> ring
    · rcases le_total (l 0) (1 - r / 26) with c | c
      · refine fin 1 (l 0) hvl one_pos le_rfl ?_
        have hd : 0 < 2 / 5 - r / 26 := by linarith
        have := dense_short_left13 hb (s := (l 0 - 3 / 5) / (2 / 5 - r / 26))
          (div_nonneg (by linarith) hd.le) ((div_le_one hd).mpr (by linarith))
        rw [div_mul_cancel₀ _ hd.ne'] at this
        rw [hz]; convert this using 4 <;> ring
      · refine fin 1 (2 - r / 13 - l 0) ?_ one_pos le_rfl ?_
        · rcases sh with sh | sh <;> linarith [h.v_nonneg 0]
        have hr0 : 0 < r := by linarith
        have := dense_short_right13 hb (s := (1 - l 0) * 26 / r)
          (div_nonneg (by linarith) hr0.le) ((div_le_one hr0).mpr (by linarith))
        rw [div_mul_cancel₀ _ hr0.ne'] at this
        rw [hz]; convert this using 4 <;> ring
  · obtain ⟨w, hw, D⟩ := dense_left hb hz0.le hz1
    exact dense_of_DF h.toRows hW hzm hm hr3 hx hvl one_pos le_rfl
      (DF_interp hz0.le hr3.le hx2 hx1 (DF_of_DQ hz0 m one_pos hr3.le (by norm_num) hw D)
        (DF_right hm hzm hz0 hz1 hr3.le hb (h.active hA)))

end Erdos361.Paper
end
