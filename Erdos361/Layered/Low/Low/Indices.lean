import Mathlib

/-! # W8LOW: lem:cj-d23-indices (ii),(iii) — the Chinese-remainder step (old 8.164)

`Bad n` stands for "some subgroup `K ≤ G` of index `n` with `ν ∉ K` exists" (`G/K` cyclic). The paper's
CRT step is the hypothesis `hcrt`; part (i) and the index-5 argument give `n ≤ 5 → ¬ Bad n`. -/

set_option autoImplicit false

namespace Shortcut.W8LOW.Low

/-- **lem:cj-d23-indices (ii)**: no excluded index divides `60`. -/
theorem indices_ii (Bad : ℕ → Prop)
    (hcrt : ∀ a b : ℕ, Nat.Coprime a b → Bad (a * b) → Bad a ∨ Bad b)
    (hsmall : ∀ n : ℕ, n ≤ 5 → ¬ Bad n) : ∀ n : ℕ, n ∣ 60 → ¬ Bad n := by
  have step : ∀ a b : ℕ, Nat.Coprime a b → ¬ Bad a → ¬ Bad b → ¬ Bad (a * b) :=
    fun a b hab ha hb h => (hcrt a b hab h).elim ha hb
  have s : ∀ n : ℕ, n ≤ 5 → ¬ Bad n := hsmall
  have h6 : ¬ Bad 6 := step 2 3 (by norm_num) (s 2 (by norm_num)) (s 3 (by norm_num))
  have h10 : ¬ Bad 10 := step 2 5 (by norm_num) (s 2 (by norm_num)) (s 5 (by norm_num))
  have h12 : ¬ Bad 12 := step 4 3 (by norm_num) (s 4 (by norm_num)) (s 3 (by norm_num))
  have h15 : ¬ Bad 15 := step 3 5 (by norm_num) (s 3 (by norm_num)) (s 5 (by norm_num))
  have h20 : ¬ Bad 20 := step 4 5 (by norm_num) (s 4 (by norm_num)) (s 5 (by norm_num))
  have h30 : ¬ Bad 30 := step 2 15 (by norm_num) (s 2 (by norm_num)) h15
  have h60 : ¬ Bad 60 := step 4 15 (by norm_num) (s 4 (by norm_num)) h15
  intro n hn
  have hle : n ≤ 60 := Nat.le_of_dvd (by norm_num) hn
  interval_cases n <;> first
    | (exfalso; revert hn; decide) | (refine s _ ?_; decide) | exact h6 | exact h10 | exact h12 | exact h15 | exact h20 | exact h30
    | exact h60

/-- **lem:cj-d23-indices (iii)**: if index `7` is not excluded, no excluded index divides `420`. -/
theorem indices_iii (Bad : ℕ → Prop)
    (hcrt : ∀ a b : ℕ, Nat.Coprime a b → Bad (a * b) → Bad a ∨ Bad b)
    (hsmall : ∀ n : ℕ, n ≤ 5 → ¬ Bad n) (h7 : ¬ Bad 7) : ∀ n : ℕ, n ∣ 420 → ¬ Bad n := by
  have h60 := indices_ii Bad hcrt hsmall
  intro n hn
  by_cases h7n : 7 ∣ n
  · obtain ⟨m, rfl⟩ := h7n
    have hm : m ∣ 60 := by
      have : 7 * m ∣ 7 * 60 := by simpa using hn
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) this
    have hcop : Nat.Coprime 7 m := Nat.Coprime.coprime_dvd_right hm (by norm_num)
    exact fun h => (hcrt 7 m hcop h).elim h7 (h60 m hm)
  · apply h60
    have hc : Nat.Coprime n 7 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by norm_num)]; exact h7n
    have : n ∣ 7 * 60 := by simpa using hn
    exact hc.dvd_of_dvd_mul_left this

end Shortcut.W8LOW.Low

#print axioms Shortcut.W8LOW.Low.indices_ii
#print axioms Shortcut.W8LOW.Low.indices_iii
