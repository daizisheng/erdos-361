import Erdos361.Layered.Low.W8.Defs
import Mathlib.Tactic

/-! # W8LOW: soundness of the Lemma 8.157 certificate check (rows and forms) -/

set_option autoImplicit false

namespace Shortcut.W8LOW.W8

open Finset

variable {n : ℕ}

/-- evaluation of a form at a valuation -/
def evalF (V : Var → ℝ) (F : Form) : ℝ := (F.map fun t => (t.1 : ℝ) * V t.2).sum

@[simp] theorem evalF_nil (V : Var → ℝ) : evalF V [] = 0 := rfl

@[simp] theorem evalF_cons (V : Var → ℝ) (t : ℤ × Var) (F : Form) :
    evalF V (t :: F) = (t.1 : ℝ) * V t.2 + evalF V F := by
  simp [evalF]

@[simp] theorem evalF_append (V : Var → ℝ) (F G : Form) : evalF V (F ++ G) = evalF V F + evalF V G := by
  simp [evalF]

theorem evalF_smul (V : Var → ℝ) (m : ℤ) (F : Form) : evalF V (Form.smul m F) = m * evalF V F := by
  induction F with
  | nil => simp [Form.smul]
  | cons t F ih =>
    simp only [Form.smul, List.map_cons, evalF_cons] at ih ⊢
    rw [ih]; push_cast; ring

theorem Var.key_inj {a b : Var} (h : a.key = b.key) : a = b := by
  cases a <;> cases b <;> simp [Var.key] at h ⊢ <;> omega

theorem evalF_insertTerm (V : Var → ℝ) (t : ℤ × Var) (F : Form) :
    evalF V (insertTerm t F) = evalF V F + (t.1 : ℝ) * V t.2 := by
  induction F with
  | nil => simp [insertTerm]
  | cons s F ih =>
    unfold insertTerm
    split_ifs with h
    · simp only [evalF_cons]; rw [Var.key_inj (beq_iff_eq.1 h)]; push_cast; ring
    · simp only [evalF_cons, ih]; ring

theorem evalF_combine (V : Var → ℝ) (F : Form) : evalF V (combine F) = evalF V F := by
  have key : ∀ (acc : Form) (L : Form), evalF V (L.foldl (fun acc t => insertTerm t acc) acc) =
      evalF V acc + evalF V L := by
    intro acc L
    induction L generalizing acc with
    | nil => simp
    | cons t L ih =>
      simp only [List.foldl_cons, evalF_cons]
      rw [ih, evalF_insertTerm]; ring
  simpa [combine] using key [] F

theorem evalF_nonneg (V : Var → ℝ) (hV : ∀ v, 0 ≤ V v) (F : Form) (hF : ∀ t ∈ F, 0 ≤ t.1) :
    0 ≤ evalF V F := by
  induction F with
  | nil => simp
  | cons t F ih =>
    simp only [evalF_cons]
    have h1 : (0 : ℝ) ≤ t.1 := by exact_mod_cast hF t (by simp)
    have := ih (fun s hs => hF s (by simp [hs]))
    have := hV t.2
    positivity

/-! ## Valuation -/

/-- the valuation of the variables (indices cast into `ZMod n`) -/
def val (h x B : ℝ) (w u f : ZMod n → ℝ) : Var → ℝ
  | .h => h
  | .x => x
  | .B => B
  | .w i => w (i : ZMod n)
  | .u i => u (i : ZMod n)
  | .f i => f (i : ZMod n)
  | .one => 1

/-- the finset of a list of naturals -/
def toFin (n : ℕ) (L : List ℕ) : Finset (ZMod n) := (L.map fun i : ℕ => (i : ZMod n)).toFinset

theorem cast_inj [NeZero n] {a b : ℕ} (ha : a < n) (hb : b < n) (h : (a : ZMod n) = (b : ZMod n)) :
    a = b := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem mem_toFin_iff [NeZero n] {L : List ℕ} (hL : ∀ a ∈ L, a < n) {a : ℕ} (ha : a < n) :
    (a : ZMod n) ∈ toFin n L ↔ a ∈ L := by
  unfold toFin
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨b, hb, he⟩
    rwa [← cast_inj (hL b hb) ha he]
  · intro h; exact ⟨a, h, rfl⟩

theorem cast_ne_zero [NeZero n] {a : ℕ} (ha : a < n) (h0 : a ≠ 0) : (a : ZMod n) ≠ 0 := by
  intro h
  apply h0
  have := cast_inj ha (Nat.pos_of_neZero n) (h.trans (by simp))
  exact this

theorem val_bvar [NeZero n] {h x B : ℝ} {w u f : ZMod n → ℝ} {i : ℕ} (hi : i < n) :
    val h x B w u f (bvar i) = bv x w (i : ZMod n) := by
  unfold bvar bv
  by_cases h0 : i = 0
  · subst h0; simp [val]
  · simp [h0, val, cast_ne_zero hi h0]

theorem cast_sub3 (c z z' : ℕ) (hz : z < n) (hz' : z' < n) :
    (((c + n - z + n - z') % n : ℕ) : ZMod n) = (c : ZMod n) - z - z' := by
  rw [ZMod.natCast_mod]
  have h1 : z ≤ c + n := by omega
  have h2 : z' ≤ c + n - z + n := by omega
  rw [Nat.cast_sub h2, Nat.cast_add, Nat.cast_sub h1]
  push_cast
  rw [ZMod.natCast_self]
  ring

/-! ## Row soundness -/

theorem row_sound [NeZero n] {c k : ℕ} {As Zs : List ℕ} (hA : ∀ a ∈ As, a < n) (hZ : ∀ z ∈ Zs, z < n)
    {h x B : ℝ} {w u f : ZMod n → ℝ}
    (H : Hyp n (c : ZMod n) k (toFin n As) (toFin n Zs) h x B w u f) (d : Desc) (F : Form)
    (hF : rowForm n c k As Zs d = some F) : evalF (val h x B w u f) F ≤ 0 := by
  cases d with
  | bud i =>
    simp only [rowForm, budForm] at hF
    have b0 := H.b0; have b1 := H.b1; have b2 := H.b2; have b3 := H.b3
    have b4 := H.b4; have b5 := H.b5; have b6 := H.b6
    rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp at hF <;> subst hF <;>
      simp [val] <;> push_cast <;> nlinarith
  | sub i j =>
    simp only [rowForm] at hF
    split_ifs at hF with hij
    cases hF
    simp only [evalF_cons, evalF_nil, val]
    have := H.sub (i : ZMod n) j
    rw [ZMod.natCast_mod]; push_cast
    linarith
  | ul z =>
    simp only [rowForm] at hF
    split_ifs at hF with hz
    cases hF
    simp only [evalF_cons, evalF_nil, val]
    have := H.ul (z : ZMod n) ((mem_toFin_iff hZ (hZ z hz)).2 hz)
    push_cast; linarith
  | ub z =>
    simp only [rowForm] at hF
    split_ifs at hF with hz
    cases hF
    simp only [evalF_cons, evalF_nil, val_bvar (hZ z hz)]
    have := H.ub (z : ZMod n) ((mem_toFin_iff hZ (hZ z hz)).2 hz)
    simp only [val]; push_cast; linarith
  | uz z z' =>
    simp only [rowForm] at hF
    split_ifs at hF with hz
    cases hF
    simp only [evalF_cons, evalF_nil, val]
    have := H.uz (z : ZMod n) ((mem_toFin_iff hZ (hZ z hz.1)).2 hz.1) (z' : ZMod n)
      ((mem_toFin_iff hZ (hZ z' hz.2)).2 hz.2)
    rw [cast_sub3 c z z' (hZ z hz.1) (hZ z' hz.2)]
    push_cast; linarith
  | ua z j =>
    simp only [rowForm] at hF
    split_ifs at hF with hz
    cases hF
    obtain ⟨hz1, hj, hn⟩ := hz
    simp only [evalF_cons, evalF_nil, val_bvar (hA j hj)]
    have hnot : (z : ZMod n) + j ∉ toFin n Zs := by
      intro hm
      have hlt : (z + j) % n < n := Nat.mod_lt _ (Nat.pos_of_neZero n)
      have : (((z + j) % n : ℕ) : ZMod n) ∈ toFin n Zs := by rw [ZMod.natCast_mod]; push_cast; exact hm
      exact hn ((mem_toFin_iff hZ hlt).1 this)
    have := H.ua (z : ZMod n) ((mem_toFin_iff hZ (hZ z hz1)).2 hz1) (j : ZMod n)
      ((mem_toFin_iff hA (hA j hj)).2 hj) hnot
    simp only [val]; push_cast; linarith
  | ba i =>
    simp only [rowForm] at hF
    split_ifs at hF with hi
    cases hF
    simp only [evalF_cons, evalF_nil, val]
    have := H.ba (i : ZMod n) ((mem_toFin_iff hA (hA i hi.1)).2 hi.1) (cast_ne_zero (hA i hi.1) hi.2)
    push_cast; linarith
  | bo i =>
    simp only [rowForm] at hF
    split_ifs at hF with hi
    cases hF
    obtain ⟨hin, hnA, h0⟩ := hi
    simp only [evalF_cons, evalF_nil, val]
    have := H.bo (i : ZMod n) (fun hm => hnA ((mem_toFin_iff hA hin).1 hm)) (cast_ne_zero hin h0)
    push_cast; linarith
  | f1 i =>
    simp only [rowForm] at hF
    split_ifs at hF with hi
    cases hF
    simp only [evalF_cons, evalF_nil, val_bvar (hA i hi)]
    have := H.f1 (i : ZMod n) ((mem_toFin_iff hA (hA i hi)).2 hi)
    simp only [val]; push_cast; linarith
  | f2 i =>
    simp only [rowForm] at hF
    split_ifs at hF with hi
    cases hF
    simp only [evalF_cons, evalF_nil, val_bvar (hA i hi)]
    have := H.f2 (i : ZMod n) ((mem_toFin_iff hA (hA i hi)).2 hi)
    have hu : val h x B w u f (uvar' Zs i) = if (i : ZMod n) ∈ toFin n Zs then u i else 1 := by
      unfold uvar'
      by_cases hz : i ∈ Zs
      · simp [hz, val, (mem_toFin_iff hZ (hA i hi)).2 hz]
      · have : (i : ZMod n) ∉ toFin n Zs := fun hm => hz ((mem_toFin_iff hZ (hA i hi)).1 hm)
        simp [hz, val, this]
    rw [hu]; simp only [val]; push_cast; linarith
  | f3 i j z l =>
    simp only [rowForm] at hF
    split_ifs at hF with hi
    cases hF
    obtain ⟨hi, hj, hz, hl, hlA, hc⟩ := hi
    simp only [evalF_cons, evalF_nil, val]
    have hsum : (i : ZMod n) + j + z + (l.map fun a : ℕ => (a : ZMod n)).sum = c := by
      have := congrArg (fun m : ℕ => (m : ZMod n)) hc
      simp only [ZMod.natCast_mod] at this
      push_cast at this
      rw [← this]
    have := H.f3 (i : ZMod n) ((mem_toFin_iff hA (hA i hi)).2 hi) (j : ZMod n)
      ((mem_toFin_iff hA (hA j hj)).2 hj) (z : ZMod n) ((mem_toFin_iff hZ (hZ z hz)).2 hz)
      (l.map fun a : ℕ => (a : ZMod n)) (by simpa using hl)
      (by
        intro a ha
        rw [List.mem_map] at ha
        obtain ⟨b, hb, rfl⟩ := ha
        exact (mem_toFin_iff hA (hA b (hlA b hb))).2 (hlA b hb)) hsum
    push_cast; linarith


theorem scaled_sound [NeZero n] {c k : ℕ} {As Zs : List ℕ} (hA : ∀ a ∈ As, a < n) (hZ : ∀ z ∈ Zs, z < n)
    {h x B : ℝ} {w u f : ZMod n → ℝ}
    (H : Hyp n (c : ZMod n) k (toFin n As) (toFin n Zs) h x B w u f) (R : List (ℕ × Desc)) (F : Form)
    (hF : R.foldr (fun r acc => match rowForm n c k As Zs r.2, acc with
      | some F, some G => some (Form.smul (r.1 : ℤ) F ++ G)
      | _, _ => none) (some []) = some F) : evalF (val h x B w u f) F ≤ 0 := by
  induction R generalizing F with
  | nil => simp at hF; subst hF; simp
  | cons r R ih =>
    simp only [List.foldr_cons] at hF
    split at hF
    · rename_i F1 G hr hG
      cases hF
      rw [evalF_append, evalF_smul]
      have h1 := row_sound hA hZ H r.2 F1 hr
      have h2 := ih G hG
      have h3 : (0 : ℝ) ≤ ((r.1 : ℤ) : ℝ) := by exact_mod_cast Int.natCast_nonneg _
      nlinarith
    · cases hF

theorem val_nonneg {h x B : ℝ} {w u f : ZMod n → ℝ} (H0 : 0 ≤ h) (H1 : 0 ≤ x) (H2 : 0 ≤ B)
    (Hw : ∀ i, 0 ≤ w i) (Hu : ∀ i, 0 ≤ u i) (Hf : ∀ i, 0 ≤ f i) (v : Var) : 0 ≤ val h x B w u f v := by
  cases v <;> simp [val, *]

theorem evalF_goal [NeZero n] {As : List ℕ} (hA : ∀ a ∈ As, a < n) (hnd : As.Nodup)
    {h x B : ℝ} {w u f : ZMod n → ℝ} :
    evalF (val h x B w u f) (goalForm n As) = (∑ i ∈ toFin n As, f i) - n * B := by
  have hnd' : (As.map fun i : ℕ => (i : ZMod n)).Nodup := by
    refine hnd.map_on ?_
    intro a ha b hb he
    exact cast_inj (hA a ha) (hA b hb) he
  have hsum : (∑ i ∈ toFin n As, f i) = (As.map fun i : ℕ => f (i : ZMod n)).sum := by
    unfold toFin
    rw [List.sum_toFinset _ hnd', List.map_map]
    rfl
  rw [hsum]
  unfold goalForm
  rw [evalF_append]
  have : evalF (val h x B w u f) (As.map fun i => ((1 : ℤ), Var.f i)) =
      (As.map fun i : ℕ => f (i : ZMod n)).sum := by
    clear hA hnd hnd' hsum
    induction As with
    | nil => simp
    | cons a As ih => simp [ih, val]
  rw [this]
  simp [val]
  ring

/-- **Soundness of one certificate.** -/
theorem checkEntry_sound [NeZero n] {c : ℕ} {E : Entry} (hE : checkEntry n c E = true)
    {h x B : ℝ} {w u f : ZMod n → ℝ}
    (H : Hyp n (c : ZMod n) E.k (toFin n E.A) (toFin n E.Z) h x B w u f) :
    (∑ i ∈ toFin n E.A, f i) ≤ n * B := by
  unfold checkEntry at hE
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.nodup_iff_count_le_one] at hE
  obtain ⟨⟨⟨⟨hD, hnd⟩, hA⟩, hZ⟩, hrest⟩ := hE
  split at hrest
  · cases hrest
  · rename_i F hF
    rw [List.all_eq_true] at hrest
    have hnd' : E.A.Nodup := by
      rw [List.nodup_iff_count_le_one]; simpa using hnd
    have h1 := scaled_sound hA hZ H E.rows F hF
    have h2 := evalF_nonneg (val h x B w u f) (val_nonneg H.h_nn H.x_nn H.B_nn H.w_nn H.u_nn H.f_nn) _
      (fun t ht => by simpa using hrest t ht)
    rw [evalF_combine, evalF_append, evalF_smul, evalF_goal hA hnd'] at h2
    have hD' : (0 : ℝ) < ((E.D : ℤ) : ℝ) := by exact_mod_cast hD
    push_cast at h2 hD'
    nlinarith

end Shortcut.W8LOW.W8
