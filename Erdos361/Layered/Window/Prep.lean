import Erdos361.Layered.Window.IndexAux
import Erdos361.Layered.Reduction.Basic
import Erdos361.Layered.Low.Low.Rows
import Erdos361.Layered.Low.Low.Conductor
import Erdos361.Layered.Low.Cyc.CyclicOrdinary
import Erdos361.Layered.Low.Low.WinQuot

/-! # P6: ordinary window preprocessing (E361_Window §1)

* `radical_of_trunc`: it suffices to treat families whose positive times are `≥ ε > 0` and whose time `0`
  occurs only at label `0` (W8RED `trunc`);
* `clock_of_excess`: such a family with positive excess has a first clock `(a, σ)`, `a ≤ d`;
* `fmax_of_excess`: 8.36 (`Cyc.cyclic_ordinary_upper`) and the budget give `F(d) ≤ d/(n+1)`,
  hence every subgroup avoiding `ν` has index `≥ n+2` (`idx_of_excess`). -/

set_option autoImplicit false
open scoped Pointwise Classical
open Finset MeasureTheory Erdos361.Final Erdos361.W0Contract
namespace Shortcut.WIN.Prep
open Shortcut.WIN.Summit

/-- The radical statement for truncated families. -/
def RadicalTrunc : Prop :=
  ∀ (q : ℕ) [NeZero q] (ν : ZMod q) (A : ZMod q → Set ℝ), TargetAdmissible A ν → ν ≠ 0 →
    (∀ p : ℕ, p.Prime → p ∣ q → p ∣ ν.val) →
    (∃ ε : ℝ, 0 < ε ∧ ∀ g t, t ∈ A g → 0 < t → ε ≤ t) → (∀ x, (0 : ℝ) ∈ A x → x = 0) →
    ∀ d : ℝ, 0 < d → d ≤ 1/3 → prefixMass A d ≤ cyclicCandidate q ν.val d

theorem radical_of_trunc (h : RadicalTrunc) : Radical := by
  intro q _ ν A hA hν rad d hd h3
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := Shortcut.W8.prefixMass_le_trunc_add A hε.le d
  have h2 := h q ν _ (Shortcut.W8.trunc_admissible hε.le hA) hν rad
    ⟨ε, hε, fun g t ht h0 => by
      rcases ht with ⟨-, ht⟩ | ⟨-, rfl⟩
      · exact ht
      · exact absurd h0 (lt_irrefl 0)⟩
    (Shortcut.W8.trunc_zero hε A) d hd h3
  linarith

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- The first clock of a truncated family with positive mass. -/
theorem clock_of_excess {Ω : Q → Set ℝ} {ν : Q} (hΩ : TargetAdmissible Ω ν)
    (hε : ∃ ε : ℝ, 0 < ε ∧ ∀ g t, t ∈ Ω g → 0 < t → ε ≤ t) {d : ℝ}
    (hpos : 0 < prefixMass Ω d) :
    ∃ (a : ℝ) (σ : Q), Shortcut.W8LOW.Low.Clock Ω ν σ a d := by
  obtain ⟨ε, hε0, hεt⟩ := hε
  obtain ⟨g, t, ht, ht0, htd⟩ := Shortcut.W8LOW.Cond.prefix_positive_point Ω hpos
  rcases Shortcut.W8LOW.Cond.small_clocks_or_minimum Ω hΩ.closed ⟨g, t, ht0, ht⟩ with hs | hmin
  · obtain ⟨g', t', ht'0, ht'ε, ht'⟩ := hs ε hε0
    exact absurd (hεt g' t' ht' ht'0) (not_le.mpr ht'ε)
  · obtain ⟨a, σ, ha, haσ, hleast⟩ := hmin
    exact ⟨a, σ, ⟨hΩ, ha, (hleast g t ht ht0).trans htd, haσ, hleast⟩⟩

/-- `h(d) := sup_k (2(k+1)d-1)/((k+1)(k+2)) ≤ d/(n+1)` when `n d ≤ 1`. -/
theorem hd_le {n : ℕ} {d : ℝ} (hd : 0 < d) (hnd : (n : ℝ) * d ≤ 1) (k : ℕ) :
    (2 * ((k : ℝ) + 1) * d - 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ d / ((n : ℝ) + 1) := by
  have hk : (0 : ℝ) < ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
  rw [div_le_div_iff₀ hk (by positivity)]
  -- `d (k+1)(k-2n) + (n+1) ≥ 0`
  have key : 0 ≤ d * ((k : ℝ) + 1) * ((k : ℝ) - 2 * n) + ((n : ℝ) + 1) := by
    rcases le_total (2 * (n : ℝ)) k with h | h
    · have : 0 ≤ d * ((k : ℝ) + 1) * ((k : ℝ) - 2 * n) := by
        apply mul_nonneg (by positivity); linarith
      linarith
    · -- `(k+1)(2n-k) ≤ n(n+1)`
      have hz : ((n : ℤ) - k) ≤ ((n : ℤ) - k) ^ 2 := by
        rcases le_or_gt ((n : ℤ) - k) 0 with h' | h'
        · nlinarith
        · nlinarith
      have hz' : ((n : ℝ) - k) ≤ ((n : ℝ) - k) ^ 2 := by exact_mod_cast hz
      have h1 : ((k : ℝ) + 1) * (2 * n - k) ≤ (n : ℝ) * (n + 1) := by nlinarith
      have h2 : d * (((k : ℝ) + 1) * (2 * n - k)) ≤ d * ((n : ℝ) * (n + 1)) :=
        mul_le_mul_of_nonneg_left h1 hd.le
      have h3 : d * ((n : ℝ) * (n + 1)) ≤ (n : ℝ) + 1 := by nlinarith
      nlinarith
  nlinarith

/-- **`F(d) ≤ d/(n+1)`** under strict excess over a budget that pays every avoiding index. -/
theorem fmax_of_excess [IsAddCyclic Q] {Ω : Q → Set ℝ} {ν : Q} (hΩ : TargetAdmissible Ω ν)
    {d b : ℝ} (hd : 0 < d) {n : ℕ} (hnd : (n : ℝ) * d ≤ 1)
    (hdiv : ∀ K : AddSubgroup Q, ν ∉ K → d / (K.index : ℝ) ≤ b) (hb0 : 0 ≤ b)
    (hex : b < prefixMass Ω d) : prefixMass Ω d ≤ d / ((n : ℝ) + 1) := by
  have h836 := Shortcut.W8LOW.Cyc.cyclic_ordinary_upper ‹IsAddCyclic Q› Ω ν hΩ.origin hΩ.additive
    (hΩ.closed ν) hΩ.avoids d hd
  have hpm : prefixMass Ω d = (∑ g, volume.real (Ω g ∩ Set.Icc 0 d)) / (Fintype.card Q : ℝ) := rfl
  rw [← hpm] at h836
  have hfirst : sSup (Set.range fun k : ℕ =>
      (2 * ((k : ℝ) + 1) * d - 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ≤ d / ((n : ℝ) + 1) :=
    csSup_le (Set.range_nonempty _) (by rintro x ⟨k, rfl⟩; exact hd_le hd hnd k)
  have hsecond : sSup ({0} ∪ {x : ℝ | ∃ H : AddSubgroup Q,
      ν ∉ H ∧ x = (Nat.card H : ℝ) / (Nat.card Q : ℝ)}) * d ≤ b := by
    have : sSup ({0} ∪ {x : ℝ | ∃ H : AddSubgroup Q,
        ν ∉ H ∧ x = (Nat.card H : ℝ) / (Nat.card Q : ℝ)}) ≤ b / d := by
      apply csSup_le ⟨0, Or.inl rfl⟩
      rintro x (hx | ⟨H, hH, rfl⟩)
      · rw [Set.mem_singleton_iff.mp hx]; exact div_nonneg hb0 hd.le
      · have hi := H.index_mul_card
        have hI : (0 : ℝ) < H.index := by
          exact_mod_cast Nat.pos_of_ne_zero H.index_ne_zero_of_finite
        have hQ : (0 : ℝ) < Nat.card Q := by exact_mod_cast Nat.card_pos
        have e : (Nat.card H : ℝ) / Nat.card Q = 1 / H.index := by
          rw [div_eq_div_iff hQ.ne' hI.ne', one_mul, ← hi]; push_cast; ring
        rw [e, le_div_iff₀ hd]
        have := hdiv H hH
        calc 1 / (H.index : ℝ) * d = d / H.index := by ring
          _ ≤ b := this
    calc _ ≤ b / d * d := mul_le_mul_of_nonneg_right this hd.le
      _ = b := by field_simp
  rcases le_total (d / ((n : ℝ) + 1)) b with h | h
  · exfalso
    have := h836.trans (max_le (hfirst.trans h) hsecond)
    linarith
  · exact h836.trans (max_le hfirst (hsecond.trans h))

/-- Every subgroup avoiding the target has index `≥ n+2`. -/
theorem idx_of_excess {ν : Q} {Ω : Q → Set ℝ} {d b : ℝ} (hd : 0 < d) {n : ℕ}
    (hdiv : ∀ K : AddSubgroup Q, ν ∉ K → d / (K.index : ℝ) ≤ b)
    (hex : b < prefixMass Ω d) (hf : prefixMass Ω d ≤ d / ((n : ℝ) + 1)) :
    ∀ K : AddSubgroup Q, ν ∉ K → n + 2 ≤ K.index := by
  intro K hK
  have h1 := hdiv K hK
  have hI : (0 : ℝ) < K.index := by exact_mod_cast Nat.pos_of_ne_zero K.index_ne_zero_of_finite
  have : d / (K.index : ℝ) < d / ((n : ℝ) + 1) := by linarith
  rw [div_lt_div_iff_of_pos_left hd hI (by positivity)] at this
  have : (n : ℝ) + 1 < K.index := this
  have : n + 1 < K.index := by exact_mod_cast this
  omega

/-- The radical target, in the form used by the cores. -/
theorem hrad_zmod {q : ℕ} [NeZero q] {ν : ZMod q} (rad : ∀ p : ℕ, p.Prime → p ∣ q → p ∣ ν.val) :
    ∀ p : ℕ, p.Prime → p ∣ Fintype.card (ZMod q) → ∃ x : ZMod q, p • x = ν := by
  intro p hp hpq
  rw [ZMod.card] at hpq
  obtain ⟨k, hk⟩ := rad p hp hpq
  exact ⟨(k : ZMod q), by rw [nsmul_eq_mul, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]⟩

/-- The budget pays every subgroup avoiding the target. -/
theorem div_of_budget {q : ℕ} [NeZero q] {ν : ZMod q} {d B : ℝ} (hb : Budget q ν.val d B) :
    ∀ K : AddSubgroup (ZMod q), ν ∉ K → d / (K.index : ℝ) ≤ B := by
  intro K hK
  obtain ⟨h0, hq, hn⟩ := index_not_dvd K hK
  exact hb.div _ h0 hq hn

theorem intervalMass_le {A : Set ℝ} {d : ℝ} (hd : 0 ≤ d) : intervalMass A d ≤ d := by
  unfold intervalMass
  have : volume (A ∩ Set.Icc 0 d) ≤ volume (Set.Icc (0 : ℝ) d) := measure_mono Set.inter_subset_right
  rw [Real.volume_Icc, sub_zero] at this
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top this
  rwa [ENNReal.toReal_ofReal hd] at h


theorem intervalMass_zero_of_empty {A : Set ℝ} {d : ℝ} (h : ¬ (A ∩ Set.Icc 0 d).Nonempty) :
    intervalMass A d = 0 := by
  unfold intervalMass
  rw [Set.not_nonempty_iff_eq_empty.mp h]; simp

/-- **Generation** (§1): the labels occurring by time `d` generate `Q`. -/
theorem gen_of_excess [IsAddCyclic Q] {Ω : Q → Set ℝ} {ν : Q} (hΩ : TargetAdmissible Ω ν)
    {d b : ℝ} (hd : 0 < d) {n : ℕ} (hn1 : 1 ≤ n) (hnd : (n : ℝ) * d ≤ 1)
    (hdiv : ∀ K : AddSubgroup Q, ν ∉ K → d / (K.index : ℝ) ≤ b) (hb3 : d / ((n : ℝ) + 3) ≤ b)
    (hex : b < prefixMass Ω d) :
    AddSubgroup.closure ((Shortcut.W8LOW.Low.At Ω d : Finset Q) : Set Q) = ⊤ := by
  by_contra hK
  set K := AddSubgroup.closure ((Shortcut.W8LOW.Low.At Ω d : Finset Q) : Set Q) with hKdef
  have hm2 : 2 ≤ K.index := by
    have h0 := K.index_ne_zero_of_finite
    have h1 : K.index ≠ 1 := fun h => hK (AddSubgroup.index_eq_one.mp h)
    omega
  have hsupp : ∀ g, g ∉ K → intervalMass (Ω g) d = 0 := by
    intro g hg
    apply intervalMass_zero_of_empty
    intro hne
    apply hg
    apply AddSubgroup.subset_closure
    simp [Shortcut.W8LOW.Low.At, hne]
  have hQ : (0 : ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have hKQ : (Nat.card K : ℝ) * K.index = Fintype.card Q := by
    have := K.card_mul_index; rw [Nat.card_eq_fintype_card (α := Q)] at this; exact_mod_cast this
  have hKpos : (0 : ℝ) < Nat.card K := by exact_mod_cast Nat.card_pos
  have hIpos : (0 : ℝ) < K.index := by exact_mod_cast (show 0 < K.index by omega)
  -- the total over `Q` is the total over `K`
  have hsumK : ∑ g, intervalMass (Ω g) d = ∑ u : K, intervalMass (Ω (u : Q)) d := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ K)))
      (fun g _ hg => hsupp g (by simpa using hg))]
    exact (Finset.sum_subtype _ (fun g => by simp) _)
  have hf : prefixMass Ω d = (∑ u : K, intervalMass (Ω (u : Q)) d) / Fintype.card Q := by
    unfold prefixMass; rw [hsumK]
  by_cases hνK : ν ∈ K
  · -- restriction to `K`, 8.36 there
    let ΩK : K → Set ℝ := fun u => Ω u
    have h836 := Shortcut.W8LOW.Cyc.cyclic_ordinary_upper (G := K) inferInstance ΩK ⟨ν, hνK⟩
      hΩ.origin (fun g h s t hs ht => hΩ.additive _ _ _ _ hs ht) (hΩ.closed ν) hΩ.avoids d hd
    have hfirst : sSup (Set.range fun k : ℕ =>
        (2 * ((k : ℝ) + 1) * d - 1) / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ≤ b * K.index := by
      apply csSup_le (Set.range_nonempty _)
      rintro x ⟨k, rfl⟩
      refine (hd_le hd hnd k).trans ?_
      have hm : (2 : ℝ) ≤ K.index := by exact_mod_cast hm2
      have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      calc d / ((n : ℝ) + 1) ≤ d / ((n : ℝ) + 3) * 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        _ ≤ b * 2 := by gcongr
        _ ≤ b * K.index := by
            have : 0 ≤ b := le_trans (by positivity) hb3
            gcongr
    have hsecond : sSup ({0} ∪ {x : ℝ | ∃ H : AddSubgroup K,
        (⟨ν, hνK⟩ : K) ∉ H ∧ x = (Nat.card H : ℝ) / (Nat.card K : ℝ)}) * d ≤ b * K.index := by
      have hb0 : 0 ≤ b := le_trans (by positivity) hb3
      have : sSup ({0} ∪ {x : ℝ | ∃ H : AddSubgroup K,
          (⟨ν, hνK⟩ : K) ∉ H ∧ x = (Nat.card H : ℝ) / (Nat.card K : ℝ)}) ≤ b * K.index / d := by
        apply csSup_le ⟨0, Or.inl rfl⟩
        rintro x (hx | ⟨H, hH, rfl⟩)
        · rw [Set.mem_singleton_iff.mp hx]; positivity
        · set H' := H.map K.subtype
          have hH' : ν ∉ H' := by
            rintro ⟨u, hu, hu'⟩
            apply hH
            have : u = ⟨ν, hνK⟩ := Subtype.ext hu'
            rwa [← this]
          have hi := AddSubgroup.index_map_subtype (H := K) H
          have hI : (0 : ℝ) < H.index := by
            exact_mod_cast Nat.pos_of_ne_zero H.index_ne_zero_of_finite
          have hcH := H.card_mul_index
          have e : (Nat.card H : ℝ) / Nat.card K = 1 / H.index := by
            rw [div_eq_div_iff hKpos.ne' hI.ne', one_mul, ← hcH]; push_cast; ring
          rw [e, le_div_iff₀ hd]
          have := hdiv H' hH'
          rw [hi] at this; push_cast at this
          rw [div_le_iff₀ (by positivity)] at this
          rw [div_mul_eq_mul_div, div_le_iff₀ hI]
          nlinarith
      calc _ ≤ b * K.index / d * d := mul_le_mul_of_nonneg_right this hd.le
        _ = b * K.index := by field_simp
    have hmK : (∑ g : K, volume.real (ΩK g ∩ Set.Icc 0 d)) / (Fintype.card K : ℝ) ≤ b * K.index :=
      h836.trans (max_le hfirst hsecond)
    have e1 : (∑ g : K, volume.real (ΩK g ∩ Set.Icc 0 d)) = ∑ u : K, intervalMass (Ω (u : Q)) d := rfl
    rw [e1, Fintype.card_eq_nat_card, div_le_iff₀ hKpos] at hmK
    rw [hf, ← hKQ, lt_div_iff₀ (by positivity)] at hex
    nlinarith
  · -- the target is outside `K`: `F(d) ≤ d/[Q:K] ≤ b`
    have h1 : ∑ u : K, intervalMass (Ω (u : Q)) d ≤ Nat.card K * d := by
      calc _ ≤ ∑ _u : K, d := Finset.sum_le_sum fun u _ => intervalMass_le hd.le
        _ = Nat.card K * d := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Fintype.card_eq_nat_card]
    have h2 := hdiv K hνK
    rw [hf, ← hKQ] at hex
    have h3 : (∑ u : K, intervalMass (Ω (u : Q)) d) / (Nat.card K * K.index) ≤ d / K.index := by
      rw [div_le_div_iff₀ (by positivity) hIpos]
      have := mul_le_mul_of_nonneg_right h1 hIpos.le
      nlinarith
    have h4 : d / K.index ≤ b := h2
    linarith

end Shortcut.WIN.Prep
