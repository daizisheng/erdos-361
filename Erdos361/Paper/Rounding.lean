import Erdos361.Model.Final.Models
import Erdos361.Entry.Basic
import Erdos361.Axioms.Check

/-!
# App. A: the reverse rounding inequality (`prop:reverse-rounding`)

An admissible family over `ZMod q` is rounded to a set of integers for every `n ≡ ν (mod q)`.  The
last sentence of the proposition (`V_q(ν;d) ≤ B(ν;d)`) is part of `ordinarySup_eq_budget`.
-/

set_option autoImplicit false
noncomputable section
open Erdos361.Final Erdos361.W0Contract Erdos361.W0Foundations Erdos361.Entry MeasureTheory Finset
namespace Erdos361.Paper

variable {q : ℕ} [NeZero q] {Ω : ZMod q → Set ℝ} {ν : ZMod q}

omit [NeZero q] in
/-- A gap above the target exists, because `Ω_ν` is closed. -/
theorem exists_gap (hΩ : TargetAdmissible Ω ν) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ t, 1 ≤ t → t ≤ 1 + ρ → t ∉ Ω ν := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.mp (hΩ.closed ν).isOpen_compl 1 hΩ.avoids
  refine ⟨min (ε / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num),
    fun t h1 h2 => h ?_⟩
  have := min_le_left (ε / 2) (1 / 2)
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

/-- The rounded set. -/
def roundSet (Ω : ZMod q → Set ℝ) (ρ : ℝ) (n m : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun x => (q : ℝ) / ρ ≤ x ∧ ∃ s ∈ Ω (x : ZMod q), (x : ℝ) ≤ n * s ∧ n * s < x + q)
    (Classical.decPred _) (Icc 1 m)

omit [NeZero q] in
theorem mem_roundSet {ρ : ℝ} {n m x : ℕ} : x ∈ roundSet Ω ρ n m ↔ (1 ≤ x ∧ x ≤ m) ∧
    (q : ℝ) / ρ ≤ x ∧ ∃ s ∈ Ω (x : ZMod q), (x : ℝ) ≤ n * s ∧ n * s < x + q := by
  classical
  simp only [roundSet, mem_filter, mem_Icc]

omit [NeZero q] in
theorem roundSet_gAdm (hΩ : TargetAdmissible Ω ν) {ρ : ℝ} (hρ : 0 < ρ)
    (hgap : ∀ t, 1 ≤ t → t ≤ 1 + ρ → t ∉ Ω ν) {n : ℕ} (hn : 0 < n) (hν : (n : ZMod q) = ν)
    (m : ℕ) : GAdm n m (roundSet Ω ρ n m) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun x hx => mem_Icc.mpr (mem_roundSet.mp hx).1, fun hmem => ?_⟩
  let T : AddSubmonoid ℕ :=
    { carrier := {y | ∃ s ∈ Ω (y : ZMod q), (y : ℝ) ≤ n * s ∧ n * s ≤ (1 + ρ) * y}
      zero_mem' := ⟨0, by simpa using hΩ.origin, by simp, by simp⟩
      add_mem' := by
        rintro x y ⟨s, hs, h1, h2⟩ ⟨t, ht, h3, h4⟩
        refine ⟨s + t, ?_, ?_, ?_⟩
        · rw [Nat.cast_add]; exact hΩ.additive _ _ _ _ hs ht
        · push_cast; linarith
        · push_cast; linarith }
  have hle : AddSubmonoid.closure (roundSet Ω ρ n m : Set ℕ) ≤ T := by
    rw [AddSubmonoid.closure_le]
    intro x hx
    obtain ⟨-, h1, s, hs, h2, h3⟩ := mem_roundSet.mp (mem_coe.mp hx)
    rw [div_le_iff₀ hρ] at h1
    exact ⟨s, hs, h2, by linarith⟩
  obtain ⟨s, hs, h1, h2⟩ := hle hmem
  rw [hν] at hs
  exact hgap s (by nlinarith) (by nlinarith) hs

/-- `prop:reverse-rounding`: if `[1, 1+ρ] ∩ Ω_ν = ∅` and `n ≡ ν (mod q)`, then
`μ_q(Ω;d) ≤ G(n,⌊dn⌋)/n + (q/ρ + q)/n`. -/
theorem reverse_rounding (hΩ : TargetAdmissible Ω ν) {d : ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hgap : ∀ t, 1 ≤ t → t ≤ 1 + ρ → t ∉ Ω ν) {n : ℕ} (hn : 1 ≤ n)
    (hν : (n : ZMod q) = ν) :
    prefixMass Ω d ≤ (G n ⌊d * n⌋₊ : ℝ) / n + (q / ρ + q) / n := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : 0 < q := NeZero.pos q
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  set m := ⌊d * n⌋₊ with hm
  set A := roundSet Ω ρ n m with hA
  set δ : ℝ := (q / ρ + q) / n with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hG : (A.card : ℝ) ≤ G n m := by exact_mod_cast le_G (roundSet_gAdm hΩ hρ hgap hn hν m)
  have hfib : ∀ g : ZMod q, intervalMass (Ω g) d ≤
      δ + ((A.filter fun x : ℕ => (x : ZMod q) = g).card : ℝ) * (q / n) := by
    intro g
    set Ag := A.filter fun x : ℕ => (x : ZMod q) = g with hAg
    have hcover : Ω g ∩ Set.Icc 0 d ⊆ Set.Icc 0 δ ∪
        ⋃ x ∈ Ag, Set.Ico ((x : ℝ) / n) (((x : ℝ) + q) / n) := by
      rintro s ⟨hs, hs0, hsd⟩
      rcases le_or_gt s δ with h | h
      · exact Or.inl ⟨hs0, h⟩
      right
      have hns : q / ρ + q < n * s := by
        rw [hδ, div_lt_iff₀ hnR] at h; linarith
      set y := ⌊(n : ℝ) * s⌋₊ with hy
      have hy1 : (y : ℝ) ≤ n * s := Nat.floor_le (by positivity)
      have hy2 : n * s < y + 1 := Nat.lt_floor_add_one _
      set r := (y + (q - g.val)) % q with hr
      have hrq : r < q := Nat.mod_lt _ hq
      have hgq : g.val < q := ZMod.val_lt g
      have hqy : q ≤ y := Nat.le_floor (by have : 0 ≤ (q : ℝ) / ρ := by positivity
                                           linarith)
      have hx : y - r + r = y := by omega
      have hxr : ((y - r : ℕ) : ℝ) = y - r := by rw [Nat.cast_sub (by omega)]
      have hrR : (r : ℝ) + 1 ≤ q := by exact_mod_cast hrq
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      have hxg : ((y - r : ℕ) : ZMod q) = g := by
        have h1 : ((y - r : ℕ) : ZMod q) + (r : ZMod q) = y := by exact_mod_cast congrArg _ hx
        have h2 : (r : ZMod q) = y - g := by
          rw [hr, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hgq.le, ZMod.natCast_self,
            ZMod.natCast_zmod_val]
          ring
        rw [h2] at h1
        linear_combination h1
      have hle : ((y - r : ℕ) : ℝ) ≤ n * s := by rw [hxr]; linarith
      have hlt : n * s < ((y - r : ℕ) : ℝ) + q := by rw [hxr]; linarith
      have hbig : (q : ℝ) / ρ < ((y - r : ℕ) : ℝ) := by linarith
      have hpos : 0 < y - r := by
        have : (0 : ℝ) < ((y - r : ℕ) : ℝ) := lt_of_le_of_lt (by positivity) hbig
        exact_mod_cast this
      simp only [Set.mem_iUnion]
      refine ⟨y - r, ?_, ?_, ?_⟩
      · refine mem_filter.mpr ⟨mem_roundSet.mpr ⟨⟨hpos, Nat.le_floor ?_⟩, hbig.le,
          s, by rw [hxg]; exact hs, hle, hlt⟩, hxg⟩
        nlinarith
      · rw [div_le_iff₀ hnR]; linarith
      · rw [lt_div_iff₀ hnR]; linarith
    have hvol : volume (Ω g ∩ Set.Icc 0 d) ≤ ENNReal.ofReal (δ + (Ag.card : ℝ) * (q / n)) := by
      refine (measure_mono hcover).trans ((measure_union_le _ _).trans ?_)
      rw [ENNReal.ofReal_add hδ0 (by positivity)]
      refine add_le_add (by rw [Real.volume_Icc, sub_zero]) ?_
      refine (measure_biUnion_finset_le _ _).trans ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul,
        ← sum_const]
      refine sum_le_sum fun x _ => ?_
      rw [Real.volume_Ico]
      exact le_of_eq (by congr 1; ring)
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hvol
  have hsum := sum_le_sum fun g (_ : g ∈ (univ : Finset (ZMod q))) => hfib g
  rw [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← sum_mul, ← Nat.cast_sum,
    ← card_eq_sum_card_fiberwise (f := fun x : ℕ => (x : ZMod q)) (t := univ)
      (fun _ _ => mem_coe.mpr (mem_univ _))] at hsum
  unfold prefixMass
  rw [ZMod.card, div_le_iff₀ hqR]
  refine hsum.trans ?_
  have : (A.card : ℝ) / n ≤ (G n m : ℝ) / n := div_le_div_of_nonneg_right hG hnR.le
  have e : (A.card : ℝ) * (q / n) = A.card / n * q := by ring
  rw [e]
  nlinarith

end Erdos361.Paper
end

run_cmd Erdos361.Final.requireStandardAxioms ``Erdos361.Paper.reverse_rounding
#print axioms Erdos361.Paper.reverse_rounding
