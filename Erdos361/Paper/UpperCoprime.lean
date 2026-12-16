import Erdos361.Paper.UpperThree
import Erdos361.Paper.Vacancy
import Erdos361.Paper.Budget
import Erdos361.Paper.Statements

/-!
# §9: quotients of order prime to 3 (`lem:up-coprime3`)

For `3 ∤ |G|`, `ν ∈ 2G` and an admissible budget `B` on `1/3 ≤ d ≤ 1/2`, `R⁺_G(ν;d) ≤ B`.

* `low_claim`: the claim `μ(P[s]) + μ(J₀[s]) ≤ s/2` for a target in `6H` at time `1/2 ≥ 3s`;
* `two_kernel`: one step along a subgroup of order 2;
* `relSup_coprime_three`: the induction on the group order.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open Erdos361.Final Erdos361.W0Contract
open CoreJia.RealFiniteGrowth (mass)
open CoreJiaR7 (RelSource InMul relSup safe)
open CoreJiaR7Counted hiding layer_add_zero
open Shortcut.W8UP

namespace Erdos361.Paper

/-! ## The claim on the short interval -/

/-- `Φ_a(1 - a) + Φ_a(1 - c) < 3` for `a ≥ c > 0` and `a + c > 1/2`. -/
theorem phi_sum_lt {a c : ℝ} (hc : 0 < c) (hca : c ≤ a) (h : 1 / 2 < a + c) :
    Phi a (1 - a) + Phi a (1 - c) < 3 := by
  have ha : 0 < a := by linarith
  rw [Phi_eq_sum ha (N := 3) (by push_cast; linarith),
    Phi_eq_sum ha (N := 3) (by push_cast; linarith)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, zero_mul,
    sub_zero, Nat.cast_one, one_mul, Nat.cast_ofNat]
  rcases max_cases 0 (1 - a) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
  rcases max_cases 0 (1 - a - a) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
  rcases max_cases 0 (1 - a - 2 * a) with ⟨e3, _⟩ | ⟨e3, _⟩ <;>
  rcases max_cases 0 (1 - c) with ⟨e4, _⟩ | ⟨e4, _⟩ <;>
  rcases max_cases 0 (1 - c - a) with ⟨e5, _⟩ | ⟨e5, _⟩ <;>
  rcases max_cases 0 (1 - c - 2 * a) with ⟨e6, _⟩ | ⟨e6, _⟩ <;>
  rw [e1, e2, e3, e4, e5, e6] <;> linarith

/-- Let `A ⊆ P` absorb the monoid `P`, with no points of `A` and `P` summing to `(1/2, θ)`,
`θ ∈ 6H`.  Then `μ(P[s]) + μ(A[s]) ≤ s/2` for `0 < s ≤ 1/6`. -/
theorem low_claim {H : Type*} [AddCommGroup H] [Fintype H] {P A : H → Set ℝ} (hP : RelSource P)
    (hAm : ∀ q, MeasurableSet (A q)) (hAP : ∀ q, A q ⊆ P q)
    (hadd : ∀ g h s t, s ∈ A g → t ∈ P h → s + t ∈ A (g + h)) {θ : H} (hθ : InMul 6 θ)
    (hno : ∀ g s, s ∈ A g → 1 / 2 - s ∉ P (θ - g)) {s : ℝ} (hs : 0 < s) (hs6 : s ≤ 1 / 6)
    {t₀ : ℝ} {g₀ : H} (ht₀ : t₀ ∈ A g₀) (hts : t₀ ≤ 1 / 2 - s) :
    prefixMass P s + prefixMass A s ≤ s / 2 := by
  classical
  rcases (CoreJia.prefixMass_nonneg A s).eq_or_lt with hz | hz
  · have := half_of_hole hP (h := s) (t := 1 / 2 - t₀) hs.le (by linarith) (hno g₀ t₀ ht₀)
    linarith
  by_contra hcon
  push Not at hcon
  have hle : prefixMass A s ≤ prefixMass P s := prefixMass_mono_set hAP s
  set K := labels P s with hK
  let _ : Fintype K := Fintype.ofFinite K
  have hsP : ∀ g, (P g ∩ Icc 0 s).Nonempty → g ∈ K := fun g ⟨t, ht, hts⟩ => labels_mem ht hts
  -- the labels generate a subgroup of index at most 3, which contains `6H`
  have hi0 : 0 < K.index := Nat.pos_of_ne_zero K.index_ne_zero_of_finite
  have hi4 : K.index < 4 := by
    by_contra h4
    have h4' : (4 : ℝ) ≤ K.index := by exact_mod_cast not_lt.mp h4
    have hcap := CoreJiaOrdinaryThird.support_capacity (Ω := P) K hs.le hsP
    linarith [div_le_div_of_nonneg_left hs.le (by norm_num) h4']
  have hθK : θ ∈ K := by
    obtain ⟨g, rfl⟩ := hθ
    have h6 : K.index ∣ 6 := by interval_cases K.index <;> norm_num
    obtain ⟨m, hm⟩ := h6
    rw [hm, mul_comm, mul_nsmul']
    exact K.nsmul_mem (K.nsmul_index_mem g) m
  have eP := restrict_mass' K hsP
  have eA := restrict_mass' K (X := A) (d := s) fun g ⟨t, ht, hts⟩ => hsP g ⟨t, hAP g ht, hts⟩
  have hi := one_le_index K
  have hP' := restrict_rel hP K
  have hgen : labels (fun k : K => P k) s = ⊤ := AddSubgroup.closure_preimage_eq_top _
  set a := prefixMass (fun k : K => P k) s with ha
  set c := prefixMass (fun k : K => A k) s with hc
  have hc0 : 0 < c := by rw [eA]; positivity
  have hca : c ≤ a := prefixMass_mono_set (fun k : K => hAP k) s
  have hac : s / 2 < a + c := by rw [eP, eA, ← mul_add]; nlinarith
  have ha0 : 0 < a := hc0.trans_le hca
  -- the deficits of both sets up to time `1/2`
  have v1 := vacancy_phi hP' hs hgen ha0 (fun q => (hP'.closed q).measurableSet)
    (fun _ => subset_rfl) hP'.additive ha0 (1 / 2)
  have v2 := vacancy_phi hP' hs hgen ha0 (B := fun k : K => A k) (fun q => hAm q)
    (fun q => hAP q) (fun g h s t hs ht => hadd g h s t hs ht) hc0 (1 / 2)
  have h1 := reflect_pair (X := fun k : K => A k) (Y := fun k : K => P k) (fun q => hAm q)
    (fun q => (hP'.closed q).measurableSet) (by norm_num : (0 : ℝ) ≤ 1 / 2) ⟨θ, hθK⟩
    (fun g x y hx hy _ _ hxy => hno g x hx (by
      rw [show (1 : ℝ) / 2 - x = y by linarith]; simpa using hy))
  have h2 := phi_sum_lt (a := a / s) (c := c / s) (by positivity)
    (div_le_div_of_nonneg_right hca hs.le) (by rw [← add_div, lt_div_iff₀ hs]; linarith)
  have h3 := mul_lt_mul_of_pos_left h2 hs
  rw [mul_add] at h3
  linarith

/-! ## Kernels of order 2 -/

variable {G H : Type} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

theorem two_kernel {π : G →+ H} (hπ : Function.Surjective π) (hk : Nat.card π.ker = 2)
    (h3 : ¬ 3 ∣ Fintype.card H) {ν : G} (hν : InMul 2 ν) {d B : ℝ} (hd1 : 1 / 3 ≤ d)
    (hd2 : d ≤ 1 / 2) (hPay : Pays ν d B) (hH : relSup (π ν) d ≤ B) : relSup ν d ≤ B := by
  have hL := upLow_of_env hd1 hd2 hPay.env
  have hd0 := hL.d_pos
  have hB0 := hL.B_pos
  refine relSup_le hB0.le fun M hM hJ => ?_
  by_contra hcon
  push Not at hcon
  have hp : (Nat.card π.ker).Prime := by rw [hk]; norm_num
  have hP : RelSource (layer π M 0) := layer_rel hM hp
  have hMm : ∀ g, MeasurableSet (M g) := fun g => (hM.closed g).measurableSet
  -- the four masses
  have hex := exact_S (d := d) (η := ν) hπ hM
  rw [hk] at hex
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_ofNat] at hex
  have hu := V0_pos hπ hM hJ
  have hb : 2 * B < L π M d 0 := by
    by_contra hn
    push Not at hn
    have := qt hπ hM (η := ν) hd0.le (by linarith)
    have := max_le (by linarith : 2 * relSup (π ν) d ≤ 2 * B) hn
    linarith
  have hw : V π M ν d 1 = 0 := by
    rcases (V_nonneg (π := π) (M := M) (η := ν) (d := d) 1).eq_or_lt with h | h
    · exact h.symm
    · have := pair_safe hM hd0.le (by linarith) (r := 1) (by omega) h
      rw [hk] at this
      norm_num at this
      linarith
  have hαm : ∀ r q, MeasurableSet (layer π (safe M ν) r q) :=
    layer_measurable π (safe_measurable hM)
  -- `x > 0` is impossible by full-fibre reflection
  have hx : L π M d 1 = 0 := by
    rcases (L_nonneg (π := π) (M := M) (d := d) 1).eq_or_lt with h | h
    · exact h.symm
    exfalso
    have hpair := pair_le hP hd1 hd2 (by unfold L at hb; linarith [hL.c1])
      (label_of_relSup hd0.le hH (by unfold L at hb; linarith)) (hαm 0)
      (layer_measurable π hMm 1)
      (fun q t ht _ => layer_mono_source π (CoreJiaR7.safe_subset M ν) 0 q ht)
      (fun q t ht _ => layer_anti π M (Nat.zero_le 1) q ht) hu h
      (fun g k s t hs ht _ _ => safe_top hp hM (by rw [hk]) hs ht)
    have c2 := hL.c2
    have c3 := hL.c3
    unfold Pi at hpair
    unfold L V at *
    rcases max_cases 0 (d - 2 * prefixMass (layer π M 0) d) with ⟨e, _⟩ | ⟨e, _⟩ <;>
      rw [e] at hpair <;> linarith
  have hbu : 4 * B < L π M d 0 + V π M ν d 0 := by linarith
  -- the half target
  have hhalf : ∀ ξ : G, 2 • ξ = ν → ∀ g s, s ∈ layer π (safe M ν) 0 g →
      1 / 2 - s ∉ layer π M 0 (π ξ - g) := fun ξ hξ g s hs hc =>
    short_point hM hp.pos (g₁ := ξ) (by rw [hk]; exact hξ) hs (by
      rw [hk, Nat.cast_ofNat]; exact hc)
  rcases le_or_gt (d / 4) B with hB4 | hB4
  · -- `b > d/2`: a ray
    obtain ⟨ξ, hξ⟩ := hν
    have hc := conductor hM hp hd0 (by linarith)
    have e1 := prefix_full (H := H) (a := d) (b := 1 / 2) hd0.le hc (by linarith) hd2
    have e2 := reflect_pair (hαm 0) (layer_measurable π hMm 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (π ξ) (fun h a b ha hb _ _ hab => hhalf ξ hξ h a ha (by
        rw [show (1 : ℝ) / 2 - a = b by linarith]; exact hb))
    have e3 := CoreJia.prefixMass_monotone (layer π (safe M ν) 0) hd2
    unfold L V at *
    linarith
  · -- the target is a fourth multiple, hence its half lies in `6H`
    have hlt : d < 1 / 2 := by
      by_contra hn
      linarith [hL.right]
    obtain ⟨g, hg⟩ := inMul_of_budget hd0 (n := 4) (by norm_num) hPay.index (by
      rw [Nat.cast_ofNat]; exact hB4)
    have hξ : 2 • (2 • g) = ν := by rw [← mul_nsmul]; exact hg
    have hθ : InMul 6 (π (2 • g)) := by
      obtain ⟨y, hy⟩ := inMul_of_not_dvd Nat.prime_three h3 (π g)
      exact ⟨y, by rw [show 6 = 3 * 2 by rfl, mul_nsmul, hy, map_nsmul]⟩
    obtain ⟨g₀, t₀, ht₀, htd⟩ := exists_point_of_pos hu
    have hA := low_claim hP (hαm 0)
      (fun q => layer_mono_source π (CoreJiaR7.safe_subset M ν) 0 q)
      (fun g h s t hs ht => by
        have := layer_add π hp (fun g g' s u hs hu => CoreJiaR7.safe_add hM hs hu) hs ht
        simpa using this) hθ (hhalf _ hξ) (s := 1 / 2 - d) (by linarith) (by linarith) ht₀
      (by linarith [htd.2])
    have hwin := reflect_window (hαm 0) (layer_measurable π hMm 0) (a := 1 / 2 - d) (c := d)
      (τ := 1 / 2) (by linarith) (by ring) (π (2 • g)) (fun g s t hs ht _ _ hst =>
        hhalf _ hξ g s hs (by rw [show (1 : ℝ) / 2 - s = t by linarith]; exact ht))
    have s1 := prefixMass_split (layer π M 0) (1 / 2 - d) d
    have s2 := prefixMass_split (layer π (safe M ν) 0) (1 / 2 - d) d
    have c4 := hL.c4
    unfold L V at *
    linarith

/-! ## The induction -/

/-- **Quotients of order prime to 3** (`lem:up-coprime3`). -/
theorem relSup_coprime_three (hS : ScalarRelative) (hU : UpperKernel) {d B : ℝ} (hd1 : 1 / 3 ≤ d)
    (hd2 : d ≤ 1 / 2) : ∀ (N : ℕ) (G : Type) [AddCommGroup G] [Fintype G], Fintype.card G = N →
      ¬ 3 ∣ N → ∀ ν : G, InMul 2 ν → Pays ν d B → relSup ν d ≤ B := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro G _ _ hN h3 ν hν hP
  have hd0 : 0 < d := by linarith
  by_cases hN1 : N = 1
  · exact ((relSup_le_unit (hN.trans hN1) ν hd0.le).trans (hS d hd0 hd2)).trans hP.env
  -- a kernel of prime order and the induction hypothesis on the quotient
  have key : ∀ p : ℕ, p.Prime → p ∣ N → ∃ (H : Type) (_ : AddCommGroup H) (_ : Fintype H)
      (π : G →+ H), Function.Surjective π ∧ Nat.card π.ker = p ∧ ¬ 3 ∣ Fintype.card H ∧
      relSup (π ν) d ≤ B := by
    intro p hp hpN
    obtain ⟨H, _, _, π, hs, hk, he⟩ := exists_kernel (G := G) hp (hN ▸ hpN)
    have hposH : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨0⟩
    have hNH : N = p * Fintype.card H := hN ▸ he
    have h3H : ¬ 3 ∣ Fintype.card H := fun h => h3 (hNH ▸ h.mul_left p)
    exact ⟨H, _, _, π, hs, hk, h3H, ih _ (hNH ▸ lt_mul_of_one_lt_left hposH hp.one_lt) H rfl h3H
      (π ν) (CoreJiaR7.inMul_map π hν) (hP.map π hs)⟩
  by_cases h2 : 2 ∣ N
  · obtain ⟨H, _, _, π, hs, hk, h3H, hH⟩ := key 2 Nat.prime_two h2
    exact two_kernel hs hk h3H hν hd1 hd2 hP hH
  · obtain ⟨p, hp, hpN⟩ := Nat.exists_prime_and_dvd hN1
    obtain ⟨H, _, _, π, hs, hk, -, hH⟩ := key p hp hpN
    have hp5 : 5 ≤ p := by
      have h2' : p ≠ 2 := fun h => h2 (h ▸ hpN)
      have h3' : p ≠ 3 := fun h => h3 (h ▸ hpN)
      have := hp.two_le
      by_contra hlt
      obtain rfl : p = 4 := by omega
      exact absurd hp (by norm_num)
    have h6 : Nat.Coprime N 6 :=
      Nat.Coprime.mul_right (n := 3) (m := 2)
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2).symm
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3).symm
    refine (hU p hp hp5 G H π hs hk (hN ▸ h6) ν d hd1 hd2).trans (max_le hH ?_)
    split_ifs with ha
    · exact hP.env
    · exact hP.prime p hp (hN ▸ hpN) ha

end Erdos361.Paper
end

#print axioms Erdos361.Paper.low_claim
#print axioms Erdos361.Paper.two_kernel
#print axioms Erdos361.Paper.relSup_coprime_three
