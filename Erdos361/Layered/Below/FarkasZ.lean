import Mathlib.Tactic

/-! # W8T: integer Farkas kernel (fast kernel evaluation)

Integer version of `Farkas.lean`: rows `f_i · y ≤ b_i` with integer data, a certificate is a positive scale `S`
and natural weights `W_i`; it proves `goal · y + c ≤ 0` from
`S·goal - ∑ W_i f_i ≤ 0` coefficientwise and `S·c + ∑ W_i b_i ≤ 0` (all `y ≥ 0`), or, with a box `0 ≤ y ≤ u`,
from `S·c + ∑ W_i b_i + u·∑_j max(0, (S·goal - ∑ W_i f_i)_j) ≤ 0`.  (A rational certificate `w_i = u_i/v_i` becomes
`S = lcm v_i`, `W_i = S·w_i`.) -/

set_option autoImplicit false

namespace Shortcut.W8T.Z

/-- sparse integer linear form -/
abbrev Form := List (ℕ × ℤ)

namespace Form
/-- real value of a sparse form at `y` -/
noncomputable def ev (f : Form) (y : ℕ → ℝ) : ℝ := (f.map fun p => (p.2 : ℝ) * y p.1).sum
/-- scalar multiple -/
def scale (w : ℤ) (f : Form) : Form := f.map fun p => (p.1, w * p.2)

theorem ev_cons (p : ℕ × ℤ) (f : Form) (y : ℕ → ℝ) : ev (p :: f) y = (p.2 : ℝ) * y p.1 + ev f y := by
  simp [ev]
theorem ev_append (f g : Form) (y : ℕ → ℝ) : ev (f ++ g) y = ev f y + ev g y := by
  simp [ev]
theorem ev_scale (w : ℤ) (f : Form) (y : ℕ → ℝ) : ev (scale w f) y = (w : ℝ) * ev f y := by
  induction f with
  | nil => simp [ev, scale]
  | cons p f ih =>
    have : scale w (p :: f) = (p.1, w * p.2) :: scale w f := rfl
    rw [this, ev_cons, ev_cons, ih]; push_cast; ring


end Form

/-- an inequality `f · y ≤ b` -/
structure Ineq where
  f : Form
  b : ℤ

/-- the inequality holds at `y` -/
def Ineq.Holds (r : Ineq) (y : ℕ → ℝ) : Prop := r.f.ev y ≤ (r.b : ℝ)





/-- certificate: scale and weights -/
structure Cert where
  S : ℕ
  terms : List (ℕ × ℕ)







end Shortcut.W8T.Z
