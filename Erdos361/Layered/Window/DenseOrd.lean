import Erdos361.Layered.Window.Ray.Main
import Erdos361.Layered.Low.Low.DenseModel
import Erdos361.Layered.Low.Low.Norm

/-! # P5: E361_Window §3 — the dense zero class for ORDINARY input

Replaces the only layered step of prop:cj-lowcut (8.56): W8LOW's `ray_le_bound` (layered capacity) by the
ray-price lemma `Ray.ray_price` on `C = Q/U` with `h = 1/d`, `B = b/d`, `w = p/(d P')`.

* `ray_ordinary`: `raySum Ω d U P' ≤ J b` for `0 < P' < p(ν̄)`;
* `L3_ordinary`: every `U` with `φ_0 > d/2` (any such `U`, no selection; `ν ∉ U` from 8.17 `kernel_ray`) has
  `(n+1)(n+2) < 2((n+3) r - J)`, i.e. W8LOW's hypothesis `hL3` (second branch), with an ordinary budget `b`.
No layered prime, no `Model`. -/

set_option autoImplicit false
open scoped Pointwise Classical
open Finset Erdos361.Final Erdos361.W0Contract
namespace Shortcut.WIN.Dense
open Shortcut.W8LOW.Low

variable {Q : Type*} [Fintype Q] [AddCommGroup Q] {Ω : Q → Set ℝ} {ν σ : Q} {a d : ℝ}

theorem ray_ordinary (C : Clock Ω ν σ a d) [IsAddCyclic Q] {n : ℕ} (hn6 : 6 ≤ n)
    (hnd : (n : ℝ) * d ≤ 1)
    (hrad : ∀ p : ℕ, p.Prime → p ∣ Fintype.card Q → ∃ x : Q, p • x = ν)
    (hidx : ∀ K : AddSubgroup Q, ν ∉ K → n + 2 ≤ K.index) {b : ℝ}
    (hb1 : d / ((n : ℝ) + 3) ≤ b) (hb2 : d - 1 / ((n : ℝ) + 1) ≤ b)
    (hdiv : ∀ K : AddSubgroup Q, ν ∉ K → d / (K.index : ℝ) ≤ b)
    {U : AddSubgroup Q} (hνU : ν ∉ U) :
    ∀ P', 0 < P' → P' < wcost Ω d U (ν : Q ⧸ U) → raySum Ω d U P' ≤ U.index * b := by
  intro P' hP' hlt
  have hd : 0 < d := C.ha.trans_le C.had
  haveI : IsAddCyclic (Q ⧸ U) :=
    isAddCyclic_of_surjective (QuotientAddGroup.mk' U) (QuotientAddGroup.mk'_surjective U)
  have hmk := QuotientAddGroup.mk'_surjective U
  have hcard : Fintype.card (Q ⧸ U) = U.index := by
    rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hdP : 0 < d * P' := mul_pos hd hP'
  set w : Q ⧸ U → ℝ := fun y => wcost Ω d U y / (d * P') with hwdef
  have key := Shortcut.WIN.Ray.ray_price (G := Q ⧸ U) (ν := (ν : Q ⧸ U))
    (by rw [Ne, QuotientAddGroup.eq_zero_iff]; exact hνU)
    (by
      intro p hp hpC
      have hpQ : p ∣ Fintype.card Q := by
        have := U.index_mul_card
        rw [Nat.card_eq_fintype_card (α := Q), ← hcard] at this
        rw [← this]; exact Dvd.dvd.mul_right hpC _
      obtain ⟨x, hx⟩ := hrad p hp hpQ
      exact ⟨(x : Q ⧸ U), by rw [← hx]; rfl⟩)
    hn6
    (by
      intro L hL
      rw [← AddSubgroup.index_comap_of_surjective L hmk]
      exact hidx _ (by simpa [AddSubgroup.mem_comap] using hL))
    (h := 1 / d) (B := b / d)
    (by rw [le_div_iff₀ hd]; linarith)
    (by
      rw [le_div_iff₀ hd]
      have : 1 / ((n : ℝ) + 3) * d = d / ((n : ℝ) + 3) := by ring
      rw [this]; exact hb1)
    (by
      rw [le_div_iff₀ hd]
      have : (1 - 1 / d / ((n : ℝ) + 1)) * d = d - 1 / ((n : ℝ) + 1) := by field_simp
      rw [this]; exact hb2)
    (by
      intro L hL
      rw [← AddSubgroup.index_comap_of_surjective L hmk]
      have := hdiv (L.comap (QuotientAddGroup.mk' U)) (by
        rw [AddSubgroup.mem_comap]; exact hL)
      rw [le_div_iff₀ hd]
      have hI : (0 : ℝ) < (L.comap (QuotientAddGroup.mk' U)).index := index_pos _
      calc 1 / ((L.comap (QuotientAddGroup.mk' U)).index : ℝ) * d
          = d / (L.comap (QuotientAddGroup.mk' U)).index := by ring
        _ ≤ b := this)
    (w := w)
    (fun y => div_nonneg (wcost_nonneg C y) hdP.le)
    (by simp only [hwdef, wcost_zero C, zero_div])
    (fun y z => by
      simp only [hwdef]; rw [← add_div]; exact div_le_div_of_nonneg_right (wcost_add C y z) hdP.le)
    (by
      simp only [hwdef]
      rw [div_le_div_iff₀ hd hdP]
      nlinarith)
  -- rescale
  unfold raySum
  have hterm : ∀ y : Q ⧸ U, max 0 (d - wcost Ω d U y / P') = d * max 0 (1 - w y) := by
    intro y
    rw [mul_max_of_nonneg _ _ hd.le, mul_zero]
    congr 1
    simp only [hwdef]; field_simp
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  calc d * ∑ y, max 0 (1 - w y) ≤ d * (b / d * Fintype.card (Q ⧸ U)) :=
        mul_le_mul_of_nonneg_left (by convert key) hd.le
    _ = U.index * b := by rw [hcard]; field_simp

/-- `ν ∉ U` whenever the zero `U`-class is dense (8.17: kernel ray `[2E,∞)` with `2E < d ≤ 1`). -/
theorem not_mem_of_dense (C : Clock Ω ν σ a d) (hd1 : d ≤ 1) {U : AddSubgroup Q}
    (hφ : d / 2 < phi Ω d U 0) : ν ∉ U := by
  intro hνU
  have hray := kernel_ray C hφ ν hνU
  have hd : 0 < d := C.ha.trans_le C.had
  apply C.adm.avoids
  apply hray
  rw [Set.mem_Ici]; linarith

/-- `d/(n+3) ≤ S(d)` and `d - 1/(n+1) ≤ S(d)` for `n = ⌊1/d⌋`. -/
theorem env_bounds {n : ℕ} (hn1 : 1 ≤ n) {d : ℝ} (hd : 0 < d) (hnd : (n : ℝ) * d ≤ 1)
    (hnd' : 1 < ((n : ℝ) + 1) * d) :
    d / ((n : ℝ) + 3) ≤ envelope d ∧ d - 1 / ((n : ℝ) + 1) ≤ envelope d ∧
      1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ envelope d := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hn1
  have hA := env_ge_band n (d := d) (by rw [div_le_iff₀ (by positivity)]; linarith)
  have hB := env_ge_gap hn1 (d := d) (by rw [div_le_iff₀ (by positivity)]; linarith)
    (by rw [le_div_iff₀ hn]; linarith)
  refine ⟨?_, hB, hA⟩
  set D : ℝ := ((n : ℝ) + 1) * ((n : ℝ) + 2)
  have hD : 0 < D := by positivity
  rcases le_total d (((n : ℝ) + 3) / D) with h | h
  · calc d / ((n : ℝ) + 3) ≤ ((n : ℝ) + 3) / D / ((n : ℝ) + 3) :=
          div_le_div_of_nonneg_right h (by positivity)
      _ = 1 / D := by field_simp
      _ ≤ envelope d := hA
  · have : d / ((n : ℝ) + 3) ≤ d - 1 / ((n : ℝ) + 1) := by
      rw [div_le_iff₀ (by positivity)]
      have h' : ((n : ℝ) + 3) ≤ d * D := by rw [div_le_iff₀ hD] at h; linarith
      have e : (d - 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 3) = d * ((n : ℝ) + 3) - ((n : ℝ) + 3) / ((n : ℝ) + 1) := by
        ring
      rw [e]
      have : ((n : ℝ) + 3) / ((n : ℝ) + 1) ≤ d * ((n : ℝ) + 2) := by
        rw [div_le_iff₀ (by positivity)]; simp only [D] at h'; nlinarith
      nlinarith
    linarith

/-- **(L3) for ordinary input** (E361_Window §3): for every `U` with dense zero class,
`(n+1)(n+2) < 2((n+3) r - J)`. -/
theorem L3_ordinary (C : Clock Ω ν σ a d) [IsAddCyclic Q] {n : ℕ} (hn6 : 6 ≤ n)
    (hnd : (n : ℝ) * d ≤ 1) (hnd' : 1 < ((n : ℝ) + 1) * d)
    (hrad : ∀ p : ℕ, p.Prime → p ∣ Fintype.card Q → ∃ x : Q, p • x = ν)
    (hidx : ∀ K : AddSubgroup Q, ν ∉ K → n + 2 ≤ K.index) {b : ℝ} (henv : envelope d ≤ b)
    (hdiv : ∀ K : AddSubgroup Q, ν ∉ K → d / (K.index : ℝ) ≤ b) (hbf : b < prefixMass Ω d)
    {U : AddSubgroup Q} (hφ : d / 2 < phi Ω d U 0) :
    ((n : ℝ) + 1) * (n + 2) < 2 * ((n + 3) * ((actSet Ω d U).card : ℝ) - U.index) := by
  have hd : 0 < d := C.ha.trans_le C.had
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd1 : d ≤ 1 := by
    have : (6 : ℝ) ≤ n := by exact_mod_cast hn6
    nlinarith
  obtain ⟨hE1, hE2, hA⟩ := env_bounds (by omega) hd hnd hnd'
  have hνU := not_mem_of_dense C hd1 hφ
  set r := (actSet Ω d U).card
  have hrd : 1 / 2 < r * d - U.index * b := by
    by_contra hc; push Not at hc
    exact dense_core C hd1 (kernel_ray C hφ) hφ
      (ray_ordinary C hn6 hnd hrad hidx (hE1.trans henv) (hE2.trans henv) hdiv hνU) hbf hc
  -- the arithmetic of W8LOW `L3_model` (lines 76–112), with `X.bound := b`
  have hJr : (r : ℝ) ≤ U.index := by
    have := cls_card_le_index (Ω := Ω) U d
    rwa [← actSet_eq_cls C.adm] at this
  have hJ := index_pos U
  set J : ℝ := (U.index : ℝ)
  set D : ℝ := ((n : ℝ) + 1) * (n + 2)
  have hD : 0 < D := by positivity
  have hA' : J / D ≤ J * b := by
    have : 1 / D ≤ b := by simp only [D]; linarith
    calc J / D = J * (1 / D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hJ.le
  have hB' : J * (d - 1 / ((n : ℝ) + 1)) ≤ J * b := mul_le_mul_of_nonneg_left (by linarith) hJ.le
  set ds : ℝ := ((n : ℝ) + 3) / D
  rcases le_total d ds with h1 | h1
  · have : (r : ℝ) * d ≤ r * ds := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have h2 : J / D < r * ds - 1 / 2 := by linarith
    simp only [ds] at h2
    rw [div_lt_iff₀ hD] at h2
    have : (r : ℝ) * ((n + 3) / D) * D = r * (n + 3) := by field_simp
    nlinarith
  · have h2 : (J - r) * ds ≤ (J - r) * d := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : (J - r) * d < J / ((n : ℝ) + 1) - 1 / 2 := by
      have : J * (d - 1 / ((n : ℝ) + 1)) = J * d - J / ((n : ℝ) + 1) := by ring
      nlinarith
    have h4 : (J - r) * ((n : ℝ) + 3) < J * (n + 2) - D / 2 := by
      have e1 : (J - r) * ds * D = (J - r) * ((n : ℝ) + 3) := by simp only [ds]; field_simp
      have e2 : (J / ((n : ℝ) + 1) - 1 / 2) * D = J * (n + 2) - D / 2 := by simp only [D]; field_simp
      have := mul_lt_mul_of_pos_right (h2.trans_lt h3) hD
      linarith
    simp only [D] at h4 ⊢
    nlinarith

/-- W8LOW's `hL3` hypothesis of `lowcut_i_core` / `lowcut_ii_core`, for ordinary input. -/
theorem hL3_ordinary (C : Clock Ω ν σ a d) [IsAddCyclic Q] {n : ℕ} (hn6 : 6 ≤ n)
    (hnd : (n : ℝ) * d ≤ 1) (hnd' : 1 < ((n : ℝ) + 1) * d)
    (hrad : ∀ p : ℕ, p.Prime → p ∣ Fintype.card Q → ∃ x : Q, p • x = ν)
    (hidx : ∀ K : AddSubgroup Q, ν ∉ K → n + 2 ≤ K.index) {b : ℝ} (henv : envelope d ≤ b)
    (hdiv : ∀ K : AddSubgroup Q, ν ∉ K → d / (K.index : ℝ) ≤ b) (hbf : b < prefixMass Ω d) :
    ∀ U : AddSubgroup Q, σ ∈ U → d / 2 < phi Ω d U 0 →
      n + 3 ≤ (actSet Ω d U).card ∨
        ((n : ℝ) + 1) * (n + 2) < 2 * ((n + 3) * ((actSet Ω d U).card : ℝ) - U.index) :=
  fun U _ hφ => Or.inr (L3_ordinary C hn6 hnd hnd' hrad hidx henv hdiv hbf hφ)

end Shortcut.WIN.Dense
