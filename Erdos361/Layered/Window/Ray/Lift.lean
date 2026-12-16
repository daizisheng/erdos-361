import Erdos361.Layered.Window.MixedRayCore
import Erdos361.Layered.Window.Ray.KneserTools
import Erdos361.Layered.Window.MixedRayArithmetic

/-! # WIN ray-price lemma: coset averages and lifts (§2 "陪集平均", (4), (5))

`φ : G →+ D` surjective; `a z` = average of `(1-w)_+` over the fibre of `z`. -/

set_option autoImplicit false
namespace Shortcut.WIN.Ray
open Finset

variable {G D : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  [AddCommGroup D] [Fintype D] [DecidableEq D]

namespace Avg
variable (φ : G →+ D) (w : G → ℝ)

def fib (z : D) : Finset G := univ.filter (fun x => φ x = z)

def F (x : G) : ℝ := max 0 (1 - w x)

def N : ℕ := (fib φ 0).card

noncomputable def a (z : D) : ℝ := (∑ x ∈ fib φ z, F w x) / N φ

variable {φ w}

theorem mem_fib {z : D} {x : G} : x ∈ fib φ z ↔ φ x = z := by simp [fib]

theorem fib_card (hφ : Function.Surjective φ) (z : D) : (fib φ z).card = N φ := by
  obtain ⟨x0, hx0⟩ := hφ z
  refine Finset.card_nbij' (fun x => x - x0) (fun x => x + x0) ?_ ?_ ?_ ?_
  · intro x hx; simp only [coe_fib, mem_coe, mem_fib] at *; rw [map_sub, hx, hx0, sub_self]
  · intro x hx; simp only [mem_coe, mem_fib] at *; rw [map_add, hx, hx0, zero_add]
  · intro x _; simp
  · intro x _; simp
where coe_fib : True := trivial

theorem N_pos : 0 < N φ := Finset.card_pos.mpr ⟨0, mem_fib.mpr (map_zero φ)⟩

theorem F_nonneg (x : G) : 0 ≤ F w x := le_max_left _ _

theorem F_le_one (hw : ∀ x, 0 ≤ w x) (x : G) : F w x ≤ 1 :=
  max_le (by norm_num) (by linarith [hw x])

theorem total (hφ : Function.Surjective φ) :
    ∑ x, F w x = (N φ : ℝ) * ∑ z, a φ w z := by
  rw [Finset.mul_sum]
  have hN : (0 : ℝ) < N φ := by exact_mod_cast (N_pos (φ := φ))
  simp only [a, mul_div_cancel₀ _ hN.ne']
  rw [← Finset.sum_fiberwise (s := univ) (g := φ) (f := F w)]
  rfl

theorem a_nonneg (z : D) : 0 ≤ a φ w z :=
  div_nonneg (sum_nonneg fun x _ => F_nonneg x) (Nat.cast_nonneg _)

theorem a_le_one (hφ : Function.Surjective φ) (hw : ∀ x, 0 ≤ w x) (z : D) : a φ w z ≤ 1 := by
  have hN : (0 : ℝ) < N φ := by exact_mod_cast (N_pos (φ := φ))
  rw [a, div_le_one hN]
  calc ∑ x ∈ fib φ z, F w x ≤ ∑ _x ∈ fib φ z, (1 : ℝ) := sum_le_sum fun x _ => F_le_one hw x
    _ = N φ := by rw [sum_const, fib_card hφ]; simp

theorem a_off {z : D} (h : ∀ x, φ x = z → 1 ≤ w x) : a φ w z = 0 := by
  have : ∑ x ∈ fib φ z, F w x = 0 :=
    sum_eq_zero fun x hx => max_eq_left (by linarith [h x (mem_fib.mp hx)])
  rw [a, this, zero_div]

theorem active_of_pos {z : D} (h : 0 < a φ w z) : ∃ x, φ x = z ∧ w x < 1 := by
  by_contra hc
  push_neg at hc
  rw [a_off hc] at h; exact lt_irrefl _ h

/-- A lift of cost at most `1 - a z`. -/
theorem lift (hφ : Function.Surjective φ) {z : D} (hz : ∃ x, φ x = z ∧ w x < 1) :
    ∃ x, φ x = z ∧ w x ≤ 1 - a φ w z := by
  obtain ⟨x0, hx0, hw0⟩ := hz
  have hne : (fib φ z).Nonempty := ⟨x0, mem_fib.mpr hx0⟩
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (fib φ z) (F w) hne
  have hN : (0 : ℝ) < N φ := by exact_mod_cast (N_pos (φ := φ))
  have havg : a φ w z ≤ F w x := by
    rw [a, div_le_iff₀ hN]
    calc ∑ y ∈ fib φ z, F w y ≤ ∑ _y ∈ fib φ z, F w x := sum_le_sum fun y hy => hmax y hy
      _ = F w x * N φ := by rw [sum_const, fib_card hφ, nsmul_eq_mul, mul_comm]
  have hpos : 0 < F w x := lt_of_lt_of_le (lt_max_of_lt_right (by linarith)) (hmax x0 (mem_fib.mpr hx0))
  have hF : F w x = 1 - w x := by
    rcases le_total (1 - w x) 0 with h | h
    · exfalso; have : F w x = 0 := max_eq_left h
      linarith
    · exact max_eq_right h
  exact ⟨x, mem_fib.mp hx, by linarith⟩

/-- The paired lift of a given lift `s` of `y + z` (cf. `MixedRay.paired_lift`). -/
theorem pair (hφ : Function.Surjective φ) (hw : ∀ x, 0 ≤ w x) {y z : D}
    (hyz : 1 < a φ w y + a φ w z) {s : G} (hs : φ s = y + z) :
    ∃ x1 x2, x1 + x2 = s ∧ φ x1 = y ∧ φ x2 = z ∧ w x1 + w x2 ≤ 2 - a φ w y - a φ w z := by
  have hN : (0 : ℝ) < N φ := by exact_mod_cast (N_pos (φ := φ))
  have hA : ∑ x ∈ fib φ y, F w x = N φ * a φ w y := by rw [a, mul_div_cancel₀ _ hN.ne']
  have hB : ∑ x ∈ fib φ y, F w (s - x) = N φ * a φ w z := by
    rw [a, mul_div_cancel₀ _ hN.ne']
    refine Finset.sum_nbij' (fun x => s - x) (fun x => s - x) ?_ ?_ ?_ ?_ ?_
    · intro x hx; simp only [mem_coe, mem_fib] at *; rw [map_sub, hs, hx]; abel
    · intro x hx; simp only [mem_coe, mem_fib] at *; rw [map_sub, hs, hx]; abel
    · intro x _; simp
    · intro x _; simp
    · intro x _; rfl
  obtain ⟨y0, hy0⟩ := hφ y
  have hne : (fib φ y).Nonempty := ⟨y0, mem_fib.mpr hy0⟩
  obtain ⟨x, hx, hge⟩ : ∃ x ∈ fib φ y, a φ w y + a φ w z ≤ F w x + F w (s - x) := by
    by_contra hc
    push_neg at hc
    have hlt := Finset.sum_lt_sum_of_nonempty hne hc
    rw [sum_add_distrib, hA, hB, sum_const, fib_card hφ, nsmul_eq_mul] at hlt
    linarith
  have h1 := F_le_one hw x
  have h2 := F_le_one hw (s - x)
  have hF1 : F w x = 1 - w x := by
    rcases le_total (1 - w x) 0 with h | h
    · exfalso; have : F w x = 0 := max_eq_left h
      linarith
    · exact max_eq_right h
  have hF2 : F w (s - x) = 1 - w (s - x) := by
    rcases le_total (1 - w (s - x)) 0 with h | h
    · exfalso; have : F w (s - x) = 0 := max_eq_left h
      linarith
    · exact max_eq_right h
  refine ⟨x, s - x, by abel, mem_fib.mp hx, ?_, by linarith⟩
  rw [map_sub, hs, mem_fib.mp hx]; abel

theorem w_nsmul (hw0 : w 0 = 0) (hsub : ∀ x y, w (x + y) ≤ w x + w y) (x : G) :
    ∀ k : ℕ, w (k • x) ≤ k * w x
  | 0 => by simp [hw0]
  | k + 1 => by
    rw [succ_nsmul]
    have := w_nsmul hw0 hsub x k
    have := hsub (k • x) x
    push_cast; linarith

theorem list_lift (hw0 : w 0 = 0) (hsub : ∀ x y, w (x + y) ≤ w x + w y) {c : ℝ} :
    ∀ L : List D, (∀ y ∈ L, ∃ x, φ x = y ∧ w x ≤ c) → ∃ R, φ R = L.sum ∧ w R ≤ L.length * c
  | [], _ => ⟨0, by simp, by simp [hw0]⟩
  | y :: L, hL => by
    obtain ⟨x, hx, hwx⟩ := hL y (by simp)
    obtain ⟨R, hR, hwR⟩ := list_lift hw0 hsub L (fun y' hy' => hL y' (List.mem_cons_of_mem _ hy'))
    refine ⟨x + R, by rw [map_add, hx, hR, List.sum_cons], ?_⟩
    have := hsub x R
    simp only [List.length_cons]; push_cast; linarith

/-- **(4)**: a class whose `t`-fold is the target. -/
theorem H4 (hφ : Function.Surjective φ) (hw : ∀ x, 0 ≤ w x) (hw0 : w 0 = 0)
    (hsub : ∀ x y, w (x + y) ≤ w x + w y) {ν : G} {h : ℝ} (hwν : h ≤ w ν) :
    ∀ z (t : ℕ), 2 ≤ t → t • z = φ ν → a φ w z ≤ max (1 / 2) (1 - h / t) := by
  intro z t ht htz
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  refine Shortcut.WIN.MixedRay.self_pair ht0 (fun hzz => ?_)
  have hpos : 0 < a φ w z := by linarith
  obtain ⟨x, hx, hwx⟩ := lift hφ (active_of_pos hpos)
  set s := ν - (t - 2) • x
  have hs : φ s = z + z := by
    simp only [s, map_sub, map_nsmul, hx, ← htz]
    rw [show t = (t - 2) + 2 by omega, add_nsmul]
    simp only [show t - 2 + 2 - 2 = t - 2 by omega]
    rw [two_nsmul]; abel
  obtain ⟨x1, x2, h12, -, -, hw12⟩ := pair hφ hw hzz hs
  have hν : ν = (t - 2) • x + (x1 + x2) := by rw [h12]; simp [s]
  have h1 := hsub ((t - 2) • x) (x1 + x2)
  have h2 := hsub x1 x2
  have h3 := w_nsmul hw0 hsub x (t - 2)
  have hcast : ((t - 2 : ℕ) : ℝ) = t - 2 := by rw [Nat.cast_sub ht]; norm_num
  rw [hcast] at h3
  have h4 : ((t : ℝ) - 2) * w x ≤ ((t : ℝ) - 2) * (1 - a φ w z) :=
    mul_le_mul_of_nonneg_left hwx (by have : (2 : ℝ) ≤ t := by exact_mod_cast ht
                                      linarith)
  rw [← hν] at h1
  nlinarith

/-- **(5)**: a target word in active classes; the cheapest letter pays with the zero class. -/
theorem H5 (hφ : Function.Surjective φ) (hw : ∀ x, 0 ≤ w x) (hw0 : w 0 = 0)
    (hsub : ∀ x y, w (x + y) ≤ w x + w y) {ν : G} {h : ℝ} (hwν : h ≤ w ν) :
    ∀ L : List D, L ≠ [] → (∀ y ∈ L, ∃ x, φ x = y ∧ w x < 1) → L.sum = φ ν →
      ∃ z ∈ L, a φ w 0 + a φ w z ≤ 1 + max 0 (1 - h / L.length) := by
  intro L hL hact hsum
  have hne : L.toFinset.Nonempty := by
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil L hL
    exact ⟨y, List.mem_toFinset.mpr hy⟩
  obtain ⟨z, hzL, hmin⟩ := Finset.exists_min_image L.toFinset (a φ w) hne
  rw [List.mem_toFinset] at hzL
  refine ⟨z, hzL, ?_⟩
  set rest := L.erase z
  have hlen : rest.length = L.length - 1 := List.length_erase_of_mem hzL
  have hlen1 : 1 ≤ L.length := List.length_pos_iff.mpr hL
  obtain ⟨R, hR, hwR⟩ := list_lift hw0 hsub (c := 1 - a φ w z) rest (fun y hy => by
    have hyL := List.mem_of_mem_erase hy
    obtain ⟨x, hx, hwx⟩ := lift hφ (hact y hyL)
    exact ⟨x, hx, by linarith [hmin y (List.mem_toFinset.mpr hyL)]⟩)
  have ht0 : (0 : ℝ) < L.length := by exact_mod_cast hlen1
  refine Shortcut.WIN.MixedRay.zero_pair ht0 (a_le_one hφ hw 0) (fun h1 => ?_)
    (by exact_mod_cast hlen1)
  have hs : φ (ν - R) = 0 + z := by
    rw [map_sub, hR, ← hsum, ← List.sum_erase hzL]; abel
  obtain ⟨x1, x2, h12, -, -, hw12⟩ := pair hφ hw h1 hs
  have hν : ν = R + (x1 + x2) := by rw [h12]; abel
  have e1 := hsub R (x1 + x2)
  have e2 := hsub x1 x2
  rw [← hν] at e1
  rw [hlen] at hwR
  have hc : ((L.length - 1 : ℕ) : ℝ) = L.length - 1 := by rw [Nat.cast_sub hlen1]; norm_num
  rw [hc] at hwR
  nlinarith [a_le_one hφ hw z, a_nonneg (φ := φ) (w := w) z]

end Avg
end Shortcut.WIN.Ray
