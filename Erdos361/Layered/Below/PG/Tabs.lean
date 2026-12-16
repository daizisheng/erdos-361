-- W8T: verbatim copy of CoreJia/Shortcut/G62/PartG/Tabs.lean (only the namespace/module prefix renamed to
-- Shortcut.W8T.PG), so that W8T does not depend on G62 modules of the removal list.
import Erdos361.Layered.Below.PG.VertTab16
import Erdos361.Layered.Below.PG.VertTab18a
import Erdos361.Layered.Below.PG.VertTab18b

/-! # Part G: vertex tables indexed by the reflection centre `τ`. -/

set_option autoImplicit false

namespace Shortcut.W8T.PG.Tab

open Shortcut.W8T.PG Bridge

def tabs16 (τ : ℕ) : List Chk.Row :=
  match τ with
  | 2 => t16_2 | 4 => t16_4 | 6 => t16_6 | 8 => t16_8 | 10 => t16_10 | 12 => t16_12 | 14 => t16_14
  | _ => []

def tabs18 (τ : ℕ) : List Chk.Row :=
  match τ with
  | 2 => t18_2 | 4 => t18_4 | 6 => t18_6 | 8 => t18_8 | 10 => t18_10 | 12 => t18_12 | 14 => t18_14
  | 16 => t18_16
  | _ => []

theorem covers16 (τ : ℕ) (h0 : τ ≠ 0) (hτ : τ < 16) (he : τ % 2 = 0) : Covers 16 τ (tabs16 τ) := by
  interval_cases τ <;> simp only [tabs16] <;> first | omega | exact cov16_2 | exact cov16_4 | exact cov16_6 | exact cov16_8 | exact cov16_10 | exact cov16_12 | exact cov16_14

theorem covers18 (τ : ℕ) (h0 : τ ≠ 0) (hτ : τ < 18) (he : τ % 2 = 0) : Covers 18 τ (tabs18 τ) := by
  interval_cases τ <;> simp only [tabs18] <;> first | omega | exact cov18_2 | exact cov18_4 | exact cov18_6 | exact cov18_8 | exact cov18_10 | exact cov18_12 | exact cov18_14 | exact cov18_16

end Shortcut.W8T.PG.Tab
