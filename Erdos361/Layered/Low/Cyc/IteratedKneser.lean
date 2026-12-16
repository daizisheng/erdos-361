
import Erdos361.W0.Vendor.Kneser
import Mathlib.Tactic

@[expose] public section

open scoped Pointwise

namespace Shortcut.W8LOW.Cyc

/-- The stabilizer of the final sum, added to every partial sum, is already
the full stabilizer of each nonempty saturated partial sum. -/
theorem addStab_saturated_partial {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X : Finset G) (hX : X.Nonempty) (h j : ℕ) (hj : j ≤ h) :
    (j • X + (h • X).addStab).addStab = (h • X).addStab := by
  let H := (h • X).addStab
  have hH : H.Nonempty := hX.nsmul.addStab
  have hHH : H + H = H := Finset.addStab_add_addStab _
  apply Finset.Subset.antisymm
  · have hh := Finset.subset_addStab_add_left
      (s := j • X + H) (t := (h - j) • X) hX.nsmul
    have heq : (j • X + H) + (h - j) • X = h • X := by
      rw [add_right_comm, ← add_nsmul, Nat.add_sub_of_le hj]
      exact Finset.add_addStab _
    rw [heq] at hh
    exact hh
  · apply (Finset.add_subset_left_iff (hX.nsmul.add hH)).mp
    rw [add_assoc, hHH]

/-- The repeated-set form of finite Kneser's theorem, without division by
the cardinality of the stabilizer. -/
theorem iterated_kneser {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X : Finset G) (hX : X.Nonempty) (h : ℕ) (hh : 1 ≤ h) :
    h * (X + (h • X).addStab).card ≤
      (h • X).card + (h - 1) * (h • X).addStab.card := by
  let H := (h • X).addStab
  have hHH : H + H = H := Finset.addStab_add_addStab _
  have hs : ∀ j, 1 ≤ j → j ≤ h →
      j * (X + H).card ≤ (j • X + H).card + (j - 1) * H.card := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; simp
    | succ j hj ih =>
        intro hjh
        have ih' := ih (show j ≤ h by omega)
        have hsum : (j • X + H) + (X + H) = (j + 1) • X + H := by
          rw [add_add_add_comm, hHH, ← succ_nsmul]
        have hstab : ((j • X + H) + (X + H)).addStab = H := by
          rw [hsum]
          exact addStab_saturated_partial X hX h (j + 1) hjh
        have hk := Finset.add_kneser (j • X + H) (X + H)
        rw [hstab, hsum, add_assoc, hHH, add_assoc, hHH] at hk
        have hj' : j = (j - 1) + 1 := by omega
        simp only [Nat.add_sub_cancel]
        nlinarith
  have hmain := hs h hh le_rfl
  simpa only [H, Finset.add_addStab] using hmain

end Shortcut.W8LOW.Cyc
