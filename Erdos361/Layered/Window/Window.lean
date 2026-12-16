import Erdos361.Layered.Window.Prep
import Erdos361.Layered.Window.DenseOrd
import Erdos361.Layered.Low.Low.FamWord

/-! # P6: the ordinary window input (E361_Window §1)

`WindowInput` bundles what every window argument of §8 receives for ordinary (radical) input:
a class-level clock, a radical nonzero target, zero time only at label `0`, `n = ⌊1/d⌋`, and an
ordinary budget `b` (envelope, every avoiding index) that is strictly exceeded.
The derived facts (generation, `F(d) ≤ d/(n+1)`, avoiding indices `≥ n+2`, familyword, (L3)) are
proved here once.  `radicalTrunc_of_window` reduces `RadicalTrunc` (hence `Radical`) to the
nonexistence of window inputs with `d < 1/3`; the endpoint `d = 1/3` is W8UP's `upper_window`.

The structure name is provisional; it will be aligned with the paper's "window input" definition. -/

set_option autoImplicit false

noncomputable section

open scoped Pointwise Classical
open Finset MeasureTheory Erdos361.Final Erdos361.W0Contract
namespace Shortcut.WIN

variable {Q : Type*} [Fintype Q] [AddCommGroup Q]

/-- The ordinary window input. -/
structure WindowInput (Ω : Q → Set ℝ) (ν σ : Q) (a d b : ℝ) (n : ℕ) : Prop where
  clock : Shortcut.W8LOW.Low.Clock Ω ν σ a d
  ne : ν ≠ 0
  rad : ∀ p : ℕ, p.Prime → p ∣ Fintype.card Q → ∃ x : Q, p • x = ν
  zero : ∀ x : Q, (0 : ℝ) ∈ Ω x → x = 0
  n3 : 3 ≤ n
  nd : (n : ℝ) * d ≤ 1
  nd' : 1 < ((n : ℝ) + 1) * d
  b0 : 0 ≤ b
  env : envelope d ≤ b
  div : ∀ K : AddSubgroup Q, ν ∉ K → d / (K.index : ℝ) ≤ b
  ex : b < prefixMass Ω d

namespace WindowInput

variable {Ω : Q → Set ℝ} {ν σ : Q} {a d b : ℝ} {n : ℕ}

theorem adm (W : WindowInput Ω ν σ a d b n) : TargetAdmissible Ω ν := W.clock.adm

theorem d_pos (W : WindowInput Ω ν σ a d b n) : 0 < d := W.clock.ha.trans_le W.clock.had

theorem d_le_third (W : WindowInput Ω ν σ a d b n) : d ≤ 1 / 3 := by
  have h1 := W.nd
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast W.n3
  have := W.d_pos
  rw [le_div_iff₀ (by norm_num)]; nlinarith

theorem fmax [IsAddCyclic Q] (W : WindowInput Ω ν σ a d b n) :
    prefixMass Ω d ≤ d / ((n : ℝ) + 1) :=
  Prep.fmax_of_excess W.adm W.d_pos W.nd W.div W.b0 W.ex

theorem idx [IsAddCyclic Q] (W : WindowInput Ω ν σ a d b n) :
    ∀ K : AddSubgroup Q, ν ∉ K → n + 2 ≤ K.index :=
  Prep.idx_of_excess W.d_pos W.div W.ex W.fmax

theorem envs (W : WindowInput Ω ν σ a d b n) :
    d / ((n : ℝ) + 3) ≤ b ∧ d - 1 / ((n : ℝ) + 1) ≤ b ∧ 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ b := by
  obtain ⟨h1, h2, h3⟩ := Dense.env_bounds (by have := W.n3; omega) W.d_pos W.nd W.nd'
  exact ⟨h1.trans W.env, h2.trans W.env, h3.trans W.env⟩

/-- generation of `A(d)`. -/
theorem gen [IsAddCyclic Q] (W : WindowInput Ω ν σ a d b n) :
    AddSubgroup.closure ((Shortcut.W8LOW.Low.At Ω d : Finset Q) : Set Q) = ⊤ :=
  Prep.gen_of_excess W.adm W.d_pos (by have := W.n3; omega) W.nd W.div W.envs.1 W.ex

/-- `hf` of the cores. -/
theorem hf (W : WindowInput Ω ν σ a d b n) : d / ((n : ℝ) + 3) < prefixMass Ω d :=
  W.envs.1.trans_lt W.ex

/-- (L3), W8LOW's `hL3` form, for `n ≥ 6`. -/
theorem hL3 [IsAddCyclic Q] (W : WindowInput Ω ν σ a d b n) (hn6 : 6 ≤ n) :
    ∀ U : AddSubgroup Q, σ ∈ U → d / 2 < Shortcut.W8LOW.Low.phi Ω d U 0 →
      n + 3 ≤ (Shortcut.W8LOW.Low.actSet Ω d U).card ∨
        ((n : ℝ) + 1) * (n + 2) < 2 * ((n + 3) * ((Shortcut.W8LOW.Low.actSet Ω d U).card : ℝ) - U.index) :=
  Dense.hL3_ordinary W.clock hn6 W.nd W.nd' W.rad W.idx W.env W.div W.ex

/-- familyword (`hfam` of `unirec_model`): an unpaid window input avoids every legal family word. -/
theorem fam (W : WindowInput Ω ν σ a d b n) :
    ∀ (j : ℕ) (t : ℝ), 0 ≤ t → (j + 2) * t ≤ 1 + a → Shortcut.W8LOW.Low.FamAvoid Ω σ ν j t := by
  intro j t ht hjt
  by_contra hν
  have := Shortcut.W8LOW.Low.familyword W.adm W.zero W.clock.ha W.clock.root W.clock.least ht hjt hν
    W.d_pos (W.d_le_third.trans (by norm_num))
  linarith [W.env, W.ex]

end WindowInput

/-- The endpoint `d = 1/3` of `Radical` (supplied at the root by W8UP's `upper_window`). -/
def ThirdEndpoint : Prop :=
  ∀ (q : ℕ) [NeZero q] (ν : ZMod q) (A : ZMod q → Set ℝ), TargetAdmissible A ν →
    (∀ p : ℕ, p.Prime → p ∣ q → p ∣ ν.val) → prefixMass A (1 / 3) ≤ cyclicCandidate q ν.val (1 / 3)

/-- `RadicalTrunc` from the endpoint `d = 1/3` and the nonexistence of window inputs with `d < 1/3` on `ZMod q`. -/
theorem radicalTrunc_of_window (hthird : ThirdEndpoint)
    (hW : ∀ (q : ℕ) [NeZero q] (Ω : ZMod q → Set ℝ) (ν σ : ZMod q) (a d b : ℝ) (n : ℕ),
      d < 1 / 3 → WindowInput Ω ν σ a d b n → False) :
    Prep.RadicalTrunc := by
  intro q _ ν A hA hν rad hε hz d hd h3
  have hb := Summit.candidate_budget q ν.val d
  rcases eq_or_lt_of_le h3 with rfl | h3'
  · exact hthird q ν A hA rad
  by_contra hex
  push Not at hex
  obtain ⟨a, σ, C⟩ := Prep.clock_of_excess hA hε (hb.zero.trans_lt hex)
  set n := ⌊1 / d⌋₊ with hn
  have hn1 : (n : ℝ) ≤ 1 / d := Nat.floor_le (by positivity)
  have hn2 : 1 / d < n + 1 := Nat.lt_floor_add_one _
  have h3n : 3 ≤ n := by
    rw [hn]; apply Nat.le_floor
    rw [le_div_iff₀ hd]; push_cast; linarith
  exact hW q A ν σ a d _ n h3' ⟨C, hν, Prep.hrad_zmod rad, hz, h3n,
    by rw [le_div_iff₀ hd] at hn1; linarith,
    by rw [div_lt_iff₀ hd] at hn2; linarith,
    hb.zero, hb.env, Prep.div_of_budget hb, hex⟩

end Shortcut.WIN
end
