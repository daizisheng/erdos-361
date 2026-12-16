import Erdos361.Paper.Selection
import Erdos361.Entry.Unified.Bridges

/-!
# App. C, Case 1: the prime staircase with restored endpoints

`primeSet p n m J`: the integers `x ≤ m` in the layers `x ≡ -jn (mod p)`, `x > jn/(p-1)`, together
with the endpoints `jn/(p-1)`, `j ∈ J`.  If no subset of `J` sums to `p - 1`, then `n` is not a sum
of distinct elements.

* `primeSet_fAdm`: admissibility; `prime_count`: the count, with the exact loss;
* `prime_case`: `n P_p(c) - 2 ≤ F_c(n)` when the prime staircase is the largest of the three.
-/

set_option autoImplicit false
noncomputable section
open Erdos361.Final Erdos361.W0Contract Erdos361.Entry Finset
namespace Erdos361.Paper.Sharp

open Classical in
def primeSet (p n m : ℕ) (J : Finset ℕ) : Finset ℕ :=
  (Icc 1 m).filter fun x => ∃ j, j < p - 1 ∧ p ∣ x + j * n ∧
    (j * n < (p - 1) * x ∨ ((p - 1) * x = j * n ∧ j ∈ J))

theorem mem_primeSet {p n m x : ℕ} {J : Finset ℕ} : x ∈ primeSet p n m J ↔
    (1 ≤ x ∧ x ≤ m) ∧ ∃ j, j < p - 1 ∧ p ∣ x + j * n ∧
      (j * n < (p - 1) * x ∨ ((p - 1) * x = j * n ∧ j ∈ J)) := by
  unfold primeSet
  rw [mem_filter, mem_Icc]

theorem primeSet_fAdm {p n : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n) (hn : 0 < n) (m : ℕ)
    {J : Finset ℕ} (hJ : ∀ I ⊆ J, ∑ i ∈ I, i ≠ p - 1) : FAdm n m (primeSet p n m J) := by
  refine ⟨fun x hx => mem_Icc.mpr (mem_primeSet.mp hx).1, ?_⟩
  rintro ⟨B, hB, hs⟩
  have h2 := hp.two_le
  have hex : ∀ x ∈ B, ∃ j, p ∣ x + j * n ∧
      (j * n < (p - 1) * x ∨ ((p - 1) * x = j * n ∧ j ∈ J)) := fun x hx => by
    obtain ⟨-, j, -, h⟩ := mem_primeSet.mp (hB hx)
    exact ⟨j, h⟩
  choose! f hf1 hf2 using hex
  set T := ∑ x ∈ B, f x with hT
  have hd : p ∣ (T + 1) * n := by
    have h := dvd_sum hf1
    rw [sum_add_distrib, hs, ← sum_mul, ← hT] at h
    rwa [add_mul, one_mul, add_comm]
  have hge : p ≤ T + 1 := Nat.le_of_dvd (by omega) ((hp.dvd_mul.mp hd).resolve_right hpn)
  have hterm : ∀ x ∈ B, f x * n ≤ (p - 1) * x := fun x hx => by
    rcases hf2 x hx with h | h
    · exact h.le
    · exact h.1.ge
  have e1 : ∑ x ∈ B, f x * n = T * n := (sum_mul _ _ _).symm
  have e2 : ∑ x ∈ B, (p - 1) * x = (p - 1) * n := by rw [← mul_sum, hs]
  have hle := sum_le_sum hterm
  rw [e1, e2] at hle
  have hT' : T = p - 1 := by
    have := Nat.le_of_mul_le_mul_right hle hn
    omega
  have heq := (sum_eq_sum_iff_of_le hterm).mp (by rw [e1, e2, hT'])
  have hmem : ∀ x ∈ B, f x ∈ J := fun x hx => by
    rcases hf2 x hx with h | h
    · exact absurd (heq x hx) h.ne
    · exact h.2
  refine hJ (B.image f) (fun i hi => ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    exact hmem x hx
  · rw [sum_image, ← hT', hT]
    intro x hx y hy hxy
    have h1 := heq x hx
    have h3 := heq y hy
    rw [hxy, h3] at h1
    exact (Nat.eq_of_mul_eq_mul_left (by omega) h1).symm

/-- The count in integers. -/
theorem primeSet_card {p n m a : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n) {J : Finset ℕ}
    (hap : a ≤ p - 1) (hn : 0 < n) (hJa : J ⊆ range a) (hJ0 : 0 ∉ J)
    (hJd : ∀ j ∈ J, p - 1 ∣ j * n) (hm : ∀ j < a, j * n / (p - 1) ≤ m) :
    ∑ j ∈ range a, ((m + j * n) / p - j * n / (p - 1)) + J.card ≤ (primeSet p n m J).card := by
  classical
  have h2 := hp.two_le
  obtain ⟨e, rfl⟩ : ∃ e, p = e + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  have he : 0 < e := by omega
  set K : ℕ → Finset ℕ := fun j =>
    if j ∈ J then Icc (j * n / e) ((m + j * n) / (e + 1))
    else Ioc (j * n / e) ((m + j * n) / (e + 1)) with hK
  have hq : ∀ j < a, j * n / e ≤ (m + j * n) / (e + 1) := fun j hj => by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have := hm j hj
    have := Nat.div_mul_le_self (j * n) e
    rw [mul_add, mul_one]; omega
  have hcard : ∑ j ∈ range a, ((m + j * n) / (e + 1) - j * n / e) + J.card =
      ((range a).sigma K).card := by
    have e1 : J.card = ∑ j ∈ range a, if j ∈ J then 1 else 0 := by
      rw [sum_ite_mem, inter_eq_right.mpr hJa]; simp
    rw [card_sigma, e1, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have := hq j (mem_range.mp hj)
    simp only [hK]
    split_ifs
    · rw [Nat.card_Icc]; omega
    · rw [Nat.card_Ioc]; omega
  rw [hcard]
  refine card_le_card_of_injOn (fun z => (e + 1) * z.2 - z.1 * n) ?_ ?_
  · rintro ⟨j, k⟩ hz
    obtain ⟨hj, hk⟩ := mem_sigma.mp hz
    have hj : j < a := mem_range.mp hj
    simp only at hk ⊢
    have hkm : (e + 1) * k ≤ m + j * n := by
      have : k ≤ (m + j * n) / (e + 1) := by
        simp only [hK] at hk
        split_ifs at hk
        · exact (mem_Icc.mp hk).2
        · exact (mem_Ioc.mp hk).2
      rw [Nat.le_div_iff_mul_le (by omega)] at this
      rwa [mul_comm]
    have hcase : j * n < e * k ∨ (e * k = j * n ∧ j ∈ J) := by
      simp only [hK] at hk
      split_ifs at hk with hjJ
      · obtain ⟨q, hq'⟩ := hJd j hjJ
        have := (mem_Icc.mp hk).1
        rw [hq', Nat.mul_div_cancel_left _ he] at this
        rcases this.eq_or_lt with h | h
        · right; exact ⟨by rw [hq', h], hjJ⟩
        · left; rw [hq']; exact Nat.mul_lt_mul_of_pos_left h he
      · left
        have := (Nat.div_lt_iff_lt_mul he).mp (mem_Ioc.mp hk).1
        rwa [mul_comm e k]
    have e1 : (e + 1) * k = e * k + k := by ring
    have hx : (e + 1) * k - j * n + j * n = (e + 1) * k := by
      have : j * n ≤ e * k := by rcases hcase with h | h <;> omega
      omega
    set x := (e + 1) * k - j * n with hxd
    have hxk : k ≤ x := by
      have : j * n ≤ e * k := by rcases hcase with h | h <;> omega
      omega
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · rcases hcase with h | ⟨h, hjJ⟩
        · simp at h
        · have hj0 : j ≠ 0 := fun h0 => hJ0 (h0 ▸ hjJ)
          have : 0 < j * n := Nat.mul_pos (by omega) hn
          simp at h; omega
      · exact h
    refine mem_coe.mpr (mem_primeSet.mpr ⟨⟨by omega, by omega⟩, j, by omega,
      ⟨k, by rw [hx]⟩, ?_⟩)
    rw [Nat.add_sub_cancel]
    have hmul : e * k ≤ e * x := Nat.mul_le_mul_left e hxk
    rcases hcase with h | ⟨h, hjJ⟩
    · left; omega
    · right
      have : x = k := by omega
      rw [this]; exact ⟨h, hjJ⟩
  · rintro ⟨j, k⟩ hz ⟨j', k'⟩ hz' hxy
    have key : ∀ j k, (⟨j, k⟩ : Σ _ : ℕ, ℕ) ∈ (range a).sigma K →
        j < a ∧ (e + 1) * k - j * n + j * n = (e + 1) * k := by
      intro j k hz
      obtain ⟨hj, hk⟩ := mem_sigma.mp hz
      refine ⟨mem_range.mp hj, Nat.sub_add_cancel ?_⟩
      simp only at hk
      simp only [hK] at hk
      split_ifs at hk with hjJ
      · obtain ⟨q, hq'⟩ := hJd j hjJ
        have := (mem_Icc.mp hk).1
        rw [hq', Nat.mul_div_cancel_left _ he] at this
        rw [hq']; exact Nat.mul_le_mul (by omega) this
      · have := (Nat.div_lt_iff_lt_mul he).mp (mem_Ioc.mp hk).1
        have e1 : (e + 1) * k = k * e + k := by ring
        omega
    obtain ⟨h1, h1'⟩ := key j k hz
    obtain ⟨h3, h3'⟩ := key j' k' hz'
    simp only at hxy
    rw [hxy] at h1'
    have hmod : ∀ i i' x y z : ℕ, i < i' → i' < a → x + i * n = (e + 1) * y →
        x + i' * n = (e + 1) * z → False := by
      intro i i' x y z hi hi' hy hz
      have hd : (e + 1) ∣ (i' - i) * n := by
        have : (i' - i) * n = (e + 1) * z - (e + 1) * y := by
          rw [← hy, ← hz, Nat.sub_mul]; omega
        rw [this]; exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
      have := Nat.le_of_dvd (by omega) ((hp.dvd_mul.mp hd).resolve_right hpn)
      omega
    obtain rfl : j = j' := by
      rcases lt_trichotomy j j' with h | h | h
      · exact (hmod _ _ _ _ _ h h3 h1' h3').elim
      · exact h
      · exact (hmod _ _ _ _ _ h h1 h3' h1').elim
    have : k = k' := Nat.eq_of_mul_eq_mul_left (by omega : 0 < e + 1) (by omega)
    rw [this]

/-- `a` distinct residues modulo `p` sum to at most `(p-1) + ... + (p-a)`. -/
theorem sum_residues_le (p : ℕ) : ∀ S ⊆ range p,
    2 * ∑ x ∈ S, x + S.card * (S.card + 1) ≤ 2 * (S.card * p) := by
  induction p with
  | zero => intro S hS; simp [subset_empty.mp hS]
  | succ p ih =>
    intro S hS
    by_cases hp : p ∈ S
    · have h := ih (S.erase p) fun x hx => by
        have h1 := mem_erase.mp hx
        have := mem_range.mp (hS h1.2)
        exact mem_range.mpr (by omega)
      have hc := card_erase_of_mem hp
      have hpos := card_pos.mpr ⟨p, hp⟩
      rw [← add_sum_erase S _ hp]
      obtain ⟨b, hb⟩ : ∃ b, S.card = b + 1 := ⟨S.card - 1, by omega⟩
      rw [hc, hb, Nat.add_sub_cancel] at h
      rw [hb]; nlinarith
    · have h := ih S fun x hx => by
        have := mem_range.mp (hS hx)
        have : x ≠ p := fun h => hp (h ▸ hx)
        exact mem_range.mpr (by omega)
      nlinarith [Nat.zero_le S.card]

/-- **The count.**  The loss is at most `a - a(a-1)/(2p) - ∑ {jn/(p-1)} - |J|`. -/
theorem prime_count {p n m a : ℕ} {c : ℝ} (hp : p.Prime) (hpn : ¬ p ∣ n) (hn : 0 < n)
    (hcm : c * n ≤ m + 1) {J : Finset ℕ}
    (hap : a ≤ p - 1) (hJa : J ⊆ range a) (hJ0 : 0 ∉ J) (hJ : ∀ I ⊆ J, ∑ i ∈ I, i ≠ p - 1)
    (hJd : ∀ j ∈ J, p - 1 ∣ j * n) (hm : ∀ j < a, j * n / (p - 1) ≤ m) :
    (n : ℝ) * ((∑ j ∈ range a, (c - (j : ℝ) / ((p - 1 : ℕ) : ℝ))) / p) -
        (a - a * (a - 1) / (2 * p)) +
      ((∑ j ∈ range a, ((j * n % (p - 1) : ℕ) : ℝ)) / ((p - 1 : ℕ) : ℝ) + J.card) ≤ F n m := by
  have h2 := hp.two_le
  have hF := (primeSet_card hp hpn hap hn hJa hJ0 hJd hm).trans
    (le_F (primeSet_fAdm hp hpn hn m hJ))
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set e := p - 1 with he
  have hpe : p = e + 1 := by omega
  have heR : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  have hpeR : (p : ℝ) = e + 1 := by exact_mod_cast hpe
  -- the residues
  have hres : 2 * (∑ j ∈ range a, (((m + j * n) % p : ℕ) : ℝ)) + a * (a + 1) ≤ 2 * (a * p) := by
    have hinj : Set.InjOn (fun j => (m + j * n) % p) (range a) := by
      have key : ∀ i j, i < j → j < a → (m + i * n) % p = (m + j * n) % p → False := by
        intro i j hij hj h
        have h1 : p ∣ (m + j * n) - (m + i * n) := (Nat.modEq_iff_dvd' (by
          have := Nat.mul_le_mul_right n hij.le; omega)).mp h
        have e1 : (m + j * n) - (m + i * n) = (j - i) * n := by rw [Nat.sub_mul]; omega
        rw [e1] at h1
        have := Nat.le_of_dvd (by omega) ((hp.dvd_mul.mp h1).resolve_right hpn)
        omega
      intro i hi j hj h
      have hi := mem_range.mp hi
      have hj := mem_range.mp hj
      rcases lt_trichotomy i j with h' | h' | h'
      · exact (key _ _ h' hj h).elim
      · exact h'
      · exact (key _ _ h' hi h.symm).elim
    have h := sum_residues_le p ((range a).image fun j => (m + j * n) % p) fun x hx => by
      obtain ⟨j, -, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.mod_lt _ hp.pos)
    rw [sum_image hinj, card_image_of_injOn hinj, card_range] at h
    exact_mod_cast h
  have hterm : ∀ j ∈ range a, (n : ℝ) * ((c - (j : ℝ) / e) / p) - 1 / p -
      (((m + j * n) % p : ℕ) : ℝ) / p + ((j * n % e : ℕ) : ℝ) / e ≤
      (((m + j * n) / p - j * n / e : ℕ) : ℝ) := by
    intro j _
    have h1 : (((m + j * n) / p : ℕ) : ℝ) - ((j * n / e : ℕ) : ℝ) ≤
        (((m + j * n) / p - j * n / e : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add]; exact_mod_cast (by omega : (m + j * n) / p ≤ (m + j * n) / p - j * n / e + j * n / e)
    refine le_trans ?_ h1
    have d1 : (p : ℝ) * ((m + j * n) / p : ℕ) + ((m + j * n) % p : ℕ) = m + j * n := by
      exact_mod_cast Nat.div_add_mod (m + j * n) p
    have d2 : (e : ℝ) * (j * n / e : ℕ) + (j * n % e : ℕ) = j * n := by
      exact_mod_cast Nat.div_add_mod (j * n) e
    have e1 : (((m + j * n) / p : ℕ) : ℝ) = (m + j * n) / p - ((m + j * n) % p : ℕ) / p := by
      rw [← d1]; field_simp; ring
    have e2 : ((j * n / e : ℕ) : ℝ) = j * n / e - (j * n % e : ℕ) / e := by
      rw [← d2]; field_simp; ring
    rw [e1, e2]
    have e3 : (n : ℝ) * ((c - (j : ℝ) / e) / p) - 1 / p = (c * n - 1 + j * n) / p - j * n / e := by
      rw [hpeR]; field_simp; ring
    rw [e3]
    have : (c * n - 1 + j * n) / p ≤ (m + j * n) / p :=
      div_le_div_of_nonneg_right (by linarith) hpR.le
    linarith
  have hsum := sum_le_sum hterm
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← sum_div, ← sum_div,
    sum_const, card_range, nsmul_eq_mul, ← sum_div _ _ (e : ℝ),
    ← sum_div _ (fun j => (((m + j * n) % p : ℕ) : ℝ)) (p : ℝ)] at hsum
  have hFR : (∑ j ∈ range a, (((m + j * n) / p - j * n / e : ℕ) : ℝ)) + J.card ≤ F n m := by
    exact_mod_cast hF
  have hphi : (a : ℝ) * (1 / p) + (∑ j ∈ range a, (((m + j * n) % p : ℕ) : ℝ)) / p ≤
      a - a * (a - 1) / (2 * p) := by
    have : (∑ j ∈ range a, (((m + j * n) % p : ℕ) : ℝ)) / p ≤
        ((a : ℝ) * p - a * (a + 1) / 2) / p := div_le_div_of_nonneg_right (by linarith) hpR.le
    have e4 : ((a : ℝ) * p - a * (a + 1) / 2) / p = a - a * (a - 1) / (2 * p) - a * (1 / p) := by
      field_simp; ring
    linarith
  rw [mul_div_assoc] at hsum
  generalize (∑ j ∈ range a, (c - (j : ℝ) / (e : ℝ))) / (p : ℝ) = X at hsum ⊢
  generalize (∑ j ∈ range a, (((m + j * n) % p : ℕ) : ℝ)) / (p : ℝ) = R at hsum hphi
  generalize (∑ j ∈ range a, ((j * n % e : ℕ) : ℝ)) / (e : ℝ) = U at hsum ⊢
  generalize (n : ℝ) * X = Y at hsum ⊢
  generalize (a : ℝ) * (1 / p) = Z at hsum hphi
  generalize (a : ℝ) - a * (a - 1) / (2 * p) = W at hphi ⊢
  linarith

/-! ## The endpoints to restore -/

/-- `∑_{0<j<e} w_j = e/2`, `w_j = {jn/e}` if `e ∤ jn`, and `w_j = 1` if `e ∣ jn`, `j ≥ e/2`. -/
private theorem sum_weights {e n : ℕ} (he : 2 ∣ e) (he0 : 0 < e) (hn : 2 ∣ n) :
    (∑ j ∈ range e, ((j * n % e : ℕ) : ℝ)) / e +
      (((range e).filter fun j => e ≤ 2 * j ∧ e ∣ j * n).card : ℝ) = e / 2 := by
  have heR : (0 : ℝ) < e := by exact_mod_cast he0
  obtain ⟨h, rfl⟩ : ∃ h, e = h + 1 := ⟨e - 1, by omega⟩
  set w : ℕ → ℝ := fun j => ((j * n % (h + 1) : ℕ) : ℝ) / ((h + 1 : ℕ) : ℝ) +
    if h + 1 ≤ 2 * j ∧ h + 1 ∣ j * n then 1 else 0 with hw
  have e1 : (∑ j ∈ range (h + 1), ((j * n % (h + 1) : ℕ) : ℝ)) / ((h + 1 : ℕ) : ℝ) +
      (((range (h + 1)).filter fun j => h + 1 ≤ 2 * j ∧ h + 1 ∣ j * n).card : ℝ) =
      ∑ j ∈ range h, w (j + 1) := by
    rw [card_filter, Nat.cast_sum, sum_div, ← sum_add_distrib, sum_range_succ']
    simp [hw]
  rw [e1]
  have hpair : ∀ j ∈ range h, w (j + 1) + w (h - 1 - j + 1) =
      1 + if 2 * (j + 1) = h + 1 then 1 else 0 := by
    intro j hj
    have hj := mem_range.mp hj
    have e2 : h - 1 - j + 1 = h + 1 - (j + 1) := by omega
    rw [e2]
    set i := j + 1 with hi
    have hsum : i * n + (h + 1 - i) * n = (h + 1) * n := by rw [← add_mul]; congr 1; omega
    by_cases hd : h + 1 ∣ i * n
    · have hd' : h + 1 ∣ (h + 1 - i) * n := (Nat.dvd_add_right hd).mp (hsum ▸ dvd_mul_right _ _)
      simp only [hw, Nat.mod_eq_zero_of_dvd hd, Nat.mod_eq_zero_of_dvd hd', hd, hd', and_true,
        Nat.cast_zero, zero_div, zero_add]
      split_ifs <;> first | omega | norm_num
    · have hd' : ¬ h + 1 ∣ (h + 1 - i) * n := fun h' =>
        hd ((Nat.dvd_add_left h').mp (hsum ▸ dvd_mul_right _ _))
      have hne : 2 * i ≠ h + 1 := fun h2 => hd (by
        obtain ⟨k, hk⟩ := hn
        exact ⟨k, by rw [← h2, hk]; ring⟩)
      simp only [hw, hd, hd', and_false, ite_false, add_zero, hne]
      rw [← add_div, ← Nat.cast_add]
      have hmod : i * n % (h + 1) + (h + 1 - i) * n % (h + 1) = h + 1 := by
        have a1 : h + 1 ∣ i * n % (h + 1) + (h + 1 - i) * n % (h + 1) := by
          rw [Nat.dvd_iff_mod_eq_zero, ← Nat.add_mod, hsum, Nat.mul_mod_right]
        have a2 := Nat.mod_lt (i * n) (Nat.succ_pos h)
        have a3 := Nat.mod_lt ((h + 1 - i) * n) (Nat.succ_pos h)
        have a4 : 0 < i * n % (h + 1) :=
          Nat.pos_of_ne_zero fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)
        obtain ⟨k, hk⟩ := a1
        have : k = 1 := by
          have : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; omega)
          have : k < 2 := by
            by_contra hk2
            have := Nat.mul_le_mul_left (h + 1) (not_lt.mp hk2)
            simp only [Nat.succ_eq_add_one] at a2 a3
            omega
          omega
        rw [hk, this, mul_one]
      rw [hmod, div_self heR.ne']
  clear hw
  clear_value w
  have h1 := sum_congr rfl hpair
  rw [sum_add_distrib, sum_range_reflect (fun j => w (j + 1)) h, sum_add_distrib, sum_const,
    card_range, nsmul_eq_mul, mul_one] at h1
  have h2 : (∑ j ∈ range h, if 2 * (j + 1) = h + 1 then (1 : ℝ) else 0) = 1 := by
    obtain ⟨k, hk⟩ := he
    rw [sum_eq_single (k - 1)]
    · rw [ite_eq_left (by omega)]
    · intro j _ hj
      rw [ite_eq_right (by omega)]
    · intro h'
      exact absurd (mem_range.mpr (by omega)) h'
  rw [h2] at h1
  push_cast
  linarith

private theorem filter_dvd {n : ℕ} {J : Finset ℕ} {e : ℕ} (h : ∀ j ∈ J, e ∣ j * n)
    (h' : ∀ I ∈ J.powerset, ∑ i ∈ I, i ≠ e) :
    (∀ I ⊆ J, ∑ i ∈ I, i ≠ e) ∧ ∀ j ∈ J, e ∣ j * n :=
  ⟨fun I hI => h' I (mem_powerset.mpr hI), h⟩

/-- The choice of `J`: at most two units are lost. -/
theorem exists_endpoints {p n a : ℕ} (hp : p.Prime) (hdvd : ∀ q : ℕ, q.Prime → q < p → q ∣ n)
    (h13 : p = 13 → 4 ∣ n) (h17 : 17 ≤ p → a ≤ 2 ∨ p ≤ a + 2) (hap : a ≤ p - 1) :
    ∃ J ⊆ range a, 0 ∉ J ∧ ((∀ I ⊆ J, ∑ i ∈ I, i ≠ p - 1) ∧ ∀ j ∈ J, p - 1 ∣ j * n) ∧
      (a - a * (a - 1) / (2 * p) : ℝ) - 2 ≤
        (∑ j ∈ range a, ((j * n % (p - 1) : ℕ) : ℝ)) / ((p - 1 : ℕ) : ℝ) + J.card := by
  have h2 := hp.two_le
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast h2
  have hu : (0 : ℝ) ≤ (∑ j ∈ range a, ((j * n % (p - 1) : ℕ) : ℝ)) / ((p - 1 : ℕ) : ℝ) := by
    positivity
  by_cases ha2 : a ≤ 2
  · refine ⟨∅, empty_subset _, notMem_empty _, ⟨?_, by simp⟩, ?_⟩
    · intro I hI
      rw [subset_empty.mp hI, sum_empty]; omega
    · have h1 : (0 : ℝ) ≤ a * (a - 1) / (2 * p) := by
        rcases Nat.eq_zero_or_pos a with rfl | h0
        · simp
        · have : (1 : ℝ) ≤ a := by exact_mod_cast h0
          exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have h3 : (a : ℝ) ≤ 2 := by exact_mod_cast ha2
      simp only [card_empty, Nat.cast_zero, add_zero]
      linarith
  have small : ∀ J : Finset ℕ, (∀ j ∈ J, j < a) → 0 ∉ J → (∀ j ∈ J, p - 1 ∣ j * n) →
      (∀ I ∈ J.powerset, ∑ i ∈ I, i ≠ p - 1) →
      (a - a * (a - 1) / (2 * p) : ℝ) - 2 ≤ J.card →
      ∃ J ⊆ range a, 0 ∉ J ∧ ((∀ I ⊆ J, ∑ i ∈ I, i ≠ p - 1) ∧ ∀ j ∈ J, p - 1 ∣ j * n) ∧
      (a - a * (a - 1) / (2 * p) : ℝ) - 2 ≤
        (∑ j ∈ range a, ((j * n % (p - 1) : ℕ) : ℝ)) / ((p - 1 : ℕ) : ℝ) + J.card :=
    fun J h1 h2 h3 h4 h5 => ⟨J, fun j hj => mem_range.mpr (h1 j hj), h2, filter_dvd h3 h4,
      by linarith⟩
  by_cases hp17 : 17 ≤ p
  · -- the general case
    have hpa : p ≤ a + 2 := (h17 hp17).resolve_left ha2
    have he2 : 2 ∣ p - 1 := by
      rcases hp.eq_two_or_odd with h | h <;> omega
    have hn2 : 2 ∣ n := hdvd 2 Nat.prime_two (by omega)
    have hw := sum_weights he2 (by omega) hn2
    set e := p - 1 with he
    have hpe : (p : ℝ) = e + 1 := by exact_mod_cast (by omega : p = e + 1)
    have heR : (16 : ℝ) ≤ e := by exact_mod_cast (by omega : 16 ≤ e)
    refine ⟨(range a).filter fun j => e ≤ 2 * j ∧ e ∣ j * n, filter_subset _ _, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro h; have := (mem_filter.mp h).2.1; omega
    · intro I hI hs
      have hlt : ∀ i ∈ I, i < e ∧ e ≤ 2 * i := fun i hi => by
        have h := mem_filter.mp (hI hi)
        exact ⟨lt_of_lt_of_le (mem_range.mp h.1) hap, h.2.1⟩
      rcases lt_or_ge 1 I.card with hc | hc
      · obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hc
        have : x + y ≤ ∑ i ∈ I, i := by
          rw [← sum_pair (f := fun i => i) hxy]
          exact sum_le_sum_of_subset (by
            intro z hz; rcases mem_insert.mp hz with rfl | hz
            · exact hx
            · rw [mem_singleton.mp hz]; exact hy)
        have := hlt x hx
        have := hlt y hy
        omega
      · rcases card_le_one_iff_subset_singleton.mp hc with ⟨x, hx⟩
        rcases subset_singleton_iff.mp hx with rfl | rfl
        · simp at hs; omega
        · rw [sum_singleton] at hs
          have := (hlt x (mem_singleton_self x)).1
          omega
    · exact fun j hj => (mem_filter.mp hj).2.2
    · -- at most one index is missing
      obtain rfl | hae : a = e ∨ e = a + 1 := by omega
      · rw [hw, hpe]
        have : (0 : ℝ) ≤ e / (e + 1) := by positivity
        have e1 : (e : ℝ) * (e - 1) / (2 * (e + 1)) = e / 2 - e / (e + 1) := by field_simp; ring
        have e2 : (e : ℝ) / (e + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        rw [e1]; linarith
      · have haR : (e : ℝ) = a + 1 := by exact_mod_cast hae
        rw [hae] at hw
        rw [sum_range_succ, range_add_one, filter_insert] at hw
        have hnot : a ∉ (range a).filter fun j => a + 1 ≤ 2 * j ∧ a + 1 ∣ j * n := by simp
        have hlast : ((a * n % (a + 1) : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ) +
            (if a + 1 ≤ 2 * a ∧ a + 1 ∣ a * n then (1 : ℝ) else 0) ≤ 1 := by
          split_ifs with h
          · rw [Nat.mod_eq_zero_of_dvd h.2]; simp
          · rw [add_zero, div_le_one (by positivity)]
            exact_mod_cast (Nat.mod_lt _ (Nat.succ_pos a)).le
        have hw' : (∑ j ∈ range a, ((j * n % (a + 1) : ℕ) : ℝ)) / ((a + 1 : ℕ) : ℝ) +
            (((range a).filter fun j => a + 1 ≤ 2 * j ∧ a + 1 ∣ j * n).card : ℝ) +
            (((a * n % (a + 1) : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ) +
            (if a + 1 ≤ 2 * a ∧ a + 1 ∣ a * n then (1 : ℝ) else 0)) = ((a + 1 : ℕ) : ℝ) / 2 := by
          rw [← hw]
          split_ifs
          · rw [card_insert_of_notMem hnot]; push_cast; ring
          · ring
        rw [hae]
        have hp2 : (p : ℝ) = a + 2 := by linarith
        have ha0 : (15 : ℝ) ≤ a := by linarith
        have e1 : (a : ℝ) * (a - 1) / (2 * p) = a / 2 - 3 * a / (2 * (a + 2)) := by
          rw [hp2]; field_simp; ring
        have e2 : 3 * (a : ℝ) / (2 * (a + 2)) ≤ 3 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        rw [e1]
        push_cast at hw' hlast ⊢
        linarith
  · -- `p ≤ 13`
    have d2 : 5 ≤ p → 2 ∣ n := fun h => hdvd 2 Nat.prime_two (by omega)
    have d3 : 5 ≤ p → 3 ∣ n := fun h => hdvd 3 Nat.prime_three (by omega)
    have d5 : 7 ≤ p → 5 ∣ n := fun h => hdvd 5 Nat.prime_five (by omega)
    have hp16 : p ≤ 16 := by omega
    interval_cases p <;> try (exfalso; revert hp; norm_num; done)
    · omega
    · omega
    · have := d2 (by norm_num)
      refine small {2} (by simp; omega) (by simp) ?_ (by decide) ?_
      · simp only [mem_singleton, forall_eq]; omega
      · interval_cases a <;> norm_num
    · have := d2 (by norm_num)
      have := d3 (by norm_num)
      refine small {1, 2} (by simp; omega) (by simp) ?_ (by decide) ?_
      · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; omega
      · interval_cases a <;> norm_num
    · have := d2 (by norm_num)
      have := d5 (by norm_num)
      by_cases h3 : a = 3
      · refine small {1, 2} (by simp; omega) (by simp) ?_ (by decide) ?_
        · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; omega
        · rw [h3]; norm_num
      by_cases h6 : a ≤ 6
      · refine small {1, 2, 3} (by simp; omega) (by simp) ?_ (by decide) ?_
        · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; omega
        · interval_cases a <;> first | omega | norm_num
      · refine small {1, 2, 5, 6} (by simp; omega) (by simp) ?_ (by decide) ?_
        · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; omega
        · interval_cases a <;> first | omega | norm_num
    · have := h13 rfl
      have := d3 (by norm_num)
      by_cases h4 : a ≤ 4
      · refine small {1, 2} (by simp; omega) (by simp) ?_ (by decide) ?_
        · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; omega
        · interval_cases a <;> first | omega | norm_num
      by_cases h8 : a ≤ 8
      · refine small {1, 2, 3, 4} (by simp; omega) (by simp) ?_ (by decide) ?_
        · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; omega
        · interval_cases a <;> first | omega | norm_num
      · refine small {1, 2, 6, 7, 8} (by simp; omega) (by simp) ?_ (by decide) ?_
        · simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]; omega
        · interval_cases a <;> first | omega | norm_num

/-! ## Case 1 -/

/-- `P_p(c)` as a sum over the nonempty layers. -/
private theorem stair_eq_active {p a : ℕ} {c : ℝ} (hap : a ≤ p - 1)
    (h1 : ∀ j < a, (j : ℝ) / ((p - 1 : ℕ) : ℝ) ≤ c)
    (h2 : ∀ j, a ≤ j → c ≤ (j : ℝ) / ((p - 1 : ℕ) : ℝ)) :
    stair p c = (∑ j ∈ range a, (c - (j : ℝ) / ((p - 1 : ℕ) : ℝ))) / p := by
  unfold stair
  congr 1
  rw [← sum_subset (range_mono hap)]
  · exact sum_congr rfl fun j hj => max_eq_right (by linarith [h1 j (mem_range.mp hj)])
  · intro j _ hj
    exact max_eq_left (by linarith [h2 j (by simpa using hj)])

/-- App. C, Case 1. -/
theorem prime_case {n : ℕ} (hn : 0 < n) {c d : ℝ} (hc1 : c < 1) (hd : 0 < d)
    (hd2 : d ≤ 1 / 2) (hcd : d = c ∨ d = 1 - c)
    (hS : envelope d < stair (leastPrime n) d) (hg : d / snd n < stair (leastPrime n) d) :
    (n : ℝ) * stair (leastPrime n) c - 2 ≤ F n ⌊c * n⌋₊ := by
  obtain ⟨hp, hpn⟩ := leastPrime_spec hn
  have hdvd : ∀ q : ℕ, q.Prime → q < leastPrime n → q ∣ n :=
    fun q hq h => dvd_of_lt_leastPrime hn hq h
  set p := leastPrime n with hpdef
  have h2 := hp.two_le
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have heR : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
  set a := ⌈((p - 1 : ℕ) : ℝ) * c⌉₊ with ha
  have hap : a ≤ p - 1 := Nat.ceil_le.mpr (by nlinarith)
  have a1 : ((p - 1 : ℕ) : ℝ) * c ≤ a := Nat.le_ceil _
  have hlt : ∀ j < a, (j : ℝ) / ((p - 1 : ℕ) : ℝ) < c := fun j hj => by
    rw [div_lt_iff₀ heR, mul_comm]; exact Nat.lt_ceil.mp hj
  -- `4 ∣ n` for `p = 13`
  have h13 : p = 13 → 4 ∣ n := by
    intro h13
    by_contra h4
    have h4' : d / 4 ≤ d / snd n := by
      have hs := (snd_spec hn).1
      exact div_le_div_of_nonneg_left hd.le (by exact_mod_cast hs)
        (by exact_mod_cast snd_le hn (by norm_num) h4)
    rw [h13] at hS hg
    have e13 : ∀ x : ℝ, stair 13 x = (∑ j ∈ range 12, max 0 (x - (j : ℝ) / 12)) / 13 := by
      intro x; unfold stair; norm_num
    have hD : stair 13 (37 / 84) = 3 / 28 := by
      rw [e13]; norm_num [sum_range_succ, max_def]
    rcases le_total d (37 / 84) with h | h
    · -- convexity through `0`
      have : stair 13 d ≤ d / (37 / 84) * (3 / 28) := by
        rw [← hD, e13, e13, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        rw [mul_sum]
        have ht : d / (37 / 84) ≤ 1 := by rw [div_le_one (by norm_num)]; exact h
        have ht0 : 0 ≤ d / (37 / 84) := by positivity
        refine sum_le_sum fun j _ => max_le (mul_nonneg ht0 (le_max_left _ _)) ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
        have e1 : d / (37 / 84) * (37 / 84 - (j : ℝ) / 12) = d - d / (37 / 84) * ((j : ℝ) / 12) := by
          field_simp
        have : d / (37 / 84) * ((j : ℝ) / 12) ≤ 1 * ((j : ℝ) / 12) :=
          mul_le_mul_of_nonneg_right ht (by positivity)
        rw [e1]; linarith
      linarith
    · have h1 := stair_lip 13 h
      have h3 := Num.envelope_lip hd.le hd2
      linarith [Num.S_one_two]
  -- `(p-1) d < 2` for `p ≥ 17`
  have h17 : 17 ≤ p → a ≤ 2 ∨ p ≤ a + 2 := by
    intro h17
    have hsel : ¬ (2 * ⌊1 / d⌋₊ + 1 ≤ p) := fun h =>
      absurd (finite_selection hd hd2 (by omega) h) (not_le.mpr hS)
    have h3 : (p : ℝ) ≤ 2 * (1 / d) := by
      have h4 : (⌊1 / d⌋₊ : ℝ) ≤ 1 / d := Nat.floor_le (by positivity)
      have h5 : (p : ℝ) ≤ 2 * ⌊1 / d⌋₊ := by exact_mod_cast (by omega : p ≤ 2 * ⌊1 / d⌋₊)
      linarith
    have h4 : (p : ℝ) * d ≤ 2 := by
      have := mul_le_mul_of_nonneg_right h3 hd.le
      rwa [mul_assoc, one_div, inv_mul_cancel₀ hd.ne', mul_one] at this
    have hpe : (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : p = p - 1 + 1)
    rcases hcd with h | h
    · left
      refine Nat.ceil_le.mpr ?_
      rw [← h]; push_cast; rw [hpe] at h4; nlinarith
    · right
      have h5 : (p : ℝ) < a + 3 := by
        have : c = 1 - d := by linarith
        rw [this] at a1; rw [hpe] at h4 ⊢; nlinarith
      have : p < a + 3 := by exact_mod_cast h5
      omega
  obtain ⟨J, hJa, hJ0, ⟨hJ, hJd⟩, hloss⟩ := exists_endpoints hp hdvd h13 h17 hap
  have hcount := prime_count (m := ⌊c * n⌋₊) (c := c) hp hpn hn (Nat.lt_floor_add_one _).le hap
    hJa hJ0 hJ hJd (fun j hj => by
      refine Nat.le_floor ?_
      have h1 : ((j * n / (p - 1) : ℕ) : ℝ) ≤ ((j * n : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) :=
        Nat.cast_div_le
      have h3 := mul_le_mul_of_nonneg_right (hlt j hj).le hnR.le
      rw [div_mul_eq_mul_div] at h3
      push_cast at h1
      exact h1.trans h3)
  rw [stair_eq_active hap (fun j hj => (hlt j hj).le) (fun j hj => by
    rw [le_div_iff₀ heR, mul_comm]
    exact a1.trans (by exact_mod_cast hj))]
  linarith

end Erdos361.Paper.Sharp
end
