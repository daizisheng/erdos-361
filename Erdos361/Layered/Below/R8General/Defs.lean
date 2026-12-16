import Erdos361.Layered.Below.Kernel

/-! # W8T: the linear systems of Lemma 8.179 / Proposition 8.193 (r8general.py), as descriptor rows

For a configuration `(n, c, m, Z, D, z, K, L)` (`K = K'` of the text when `m ≥ 4`), the variables are
`h = 0, x = 1, B = 2`, `w_j = j + 2` (`1 ≤ j < n`; `w_0 = 0` is not a variable) and `v_y = n + 2 + (index of y in Z)`.
`rowOf C` lists exactly the rows of `linear(n,c,m,Z,D,z,K,L)` of r8general.py; the goal is `6·R`.
All variables lie in `[0,8]` (r8general.py `verify`: positive residual coefficients cost 8 times). -/

set_option autoImplicit false

namespace Shortcut.W8T.R8General
open Shortcut.W8T.Z

/-- a configuration (lists sorted increasingly, as in r8general.py) -/
structure Cfg where
  n : ℕ
  c : ℕ
  m : ℕ
  Z : List ℕ
  D : List ℕ
  z : ℕ
  K : List ℕ
  L : List ℕ
deriving Repr, DecidableEq

namespace Cfg
/-- `W(j)`: the variable of the class `j mod n` (`none` for the class `0`) -/
def W (C : Cfg) (j : ℕ) : Option ℕ := if j % C.n = 0 then none else some (j % C.n + 2)
/-- `v_y` -/
def v (C : Cfg) (y : ℕ) : ℕ := C.n + 2 + C.Z.idxOf y
/-- `(c - a) mod n` for a class sum `a` -/
def sub (C : Cfg) (a : ℕ) : ℕ := (C.c + C.n * (a + 1) - a) % C.n
/-- the shift set `{c - y - i - j : i ∈ (K if m = 3 else Z), j ∈ L}` -/
def shiftSet (C : Cfg) (y : ℕ) : List ℕ :=
  ((if C.m = 3 then C.K else C.Z).flatMap fun i => C.L.map fun j => C.sub (y + i + j))
end Cfg

/-- `c·W(j)` as a (sorted) form -/
def wTerm (C : Cfg) (j : ℕ) (k : ℤ) : Form := match C.W j with | none => [] | some i => [(i, k)]

/-- the row families of `linear` -/
inductive Rw
  /-- `h ≥ m` -/
  | hlo
  /-- `h ≤ m+1` -/
  | hhi
  /-- `x ≤ 1/2` -/
  | xhalf
  /-- `nB ≥ 1` -/
  | bn
  /-- `m = 3`: `79B ≥ 14` -/
  | b79
  /-- `m = 3`: `4B ≥ 4 - h` -/
  | bq
  /-- `m = 3`: `138B ≥ 28 - h` -/
  | b138
  /-- `m ≥ 4`: `(m+1)(m+2)B ≥ h` -/
  | bm1
  /-- `m ≥ 4`: `(m+1)B ≥ m+1-h` -/
  | bm2
  /-- `w_i ≥ x`, `1 ≤ i < n` -/
  | xw (i : ℕ)
  /-- `w_i ≥ 1`, `i ∉ D` -/
  | wge (i : ℕ)
  /-- `w_i ≤ 1`, `i ∈ L` (`b_i ≤ 1`) -/
  | wle (i : ℕ)
  /-- subadditivity `w_{i+j} ≤ w_i + w_j`, `1 ≤ i ≤ j < n`, `i + j ≠ n` -/
  | sub (i j : ℕ)
  /-- `v_y ≤ v_z`, `y ∈ Z`, `y ≠ z` -/
  | vz (y : ℕ)
  /-- `v_y ≤ 1 - x/2 - b_y`, `y ∈ Z` -/
  | vb (y : ℕ)
  /-- `w_{c-y-j} ≥ h + x - 2 + v_y + v_j`, `y ≤ j` in `Z` -/
  | vpair (y j : ℕ)
  /-- `w_s ≥ h + x - 3 + v_y`, `y ∈ Z`, `s` in the shift set of `y` -/
  | vshift (y s : ℕ)
deriving Repr

/-- the row of a descriptor (`none` if it is not a row of `linear`) -/
def rowOf (C : Cfg) : Rw → Option Ineq
  | .hlo => some ⟨[(0, -1)], -(C.m : ℤ)⟩
  | .hhi => some ⟨[(0, 1)], (C.m : ℤ) + 1⟩
  | .xhalf => some ⟨[(1, 2)], 1⟩
  | .bn => some ⟨[(2, -(C.n : ℤ))], -1⟩
  | .b79 => if C.m = 3 then some ⟨[(2, -79)], -14⟩ else none
  | .bq => if C.m = 3 then some ⟨[(0, -1), (2, -4)], -4⟩ else none
  | .b138 => if C.m = 3 then some ⟨[(0, -1), (2, -138)], -28⟩ else none
  | .bm1 => if C.m = 3 then none else some ⟨[(0, 1), (2, -(((C.m + 1) * (C.m + 2) : ℕ) : ℤ))], 0⟩
  | .bm2 => if C.m = 3 then none else some ⟨[(0, -1), (2, -((C.m : ℤ) + 1))], -(C.m : ℤ) - 1⟩
  | .xw i => if 1 ≤ i ∧ i < C.n then some ⟨[(1, 1), (i + 2, -1)], 0⟩ else none
  | .wge i => if 1 ≤ i ∧ i < C.n ∧ i ∉ C.D then some ⟨[(i + 2, -1)], -1⟩ else none
  | .wle i => if 1 ≤ i ∧ i < C.n ∧ i ∈ C.L then some ⟨[(i + 2, 1)], 1⟩ else none
  | .sub i j =>
      if 1 ≤ i ∧ i ≤ j ∧ j < C.n ∧ i + j ≠ C.n then
        let ij : Form := if i = j then [(i + 2, -2)] else [(i + 2, -1), (j + 2, -1)]
        if i + j < C.n then some ⟨ij ++ [(i + j + 2, 1)], 0⟩
        else some ⟨[(i + j - C.n + 2, 1)] ++ ij, 0⟩
      else none
  | .vz y => if y ∈ C.Z ∧ y ≠ C.z then
      some ⟨if C.v y < C.v C.z then [(C.v y, 1), (C.v C.z, -1)] else [(C.v C.z, -1), (C.v y, 1)], 0⟩ else none
  | .vb y => if y ∈ C.Z then
      (if y = 0 then some ⟨[(1, 3), (C.v y, 2)], 2⟩ else some ⟨[(1, 1)] ++ wTerm C y 2 ++ [(C.v y, 2)], 2⟩)
    else none
  | .vpair y j => if y ∈ C.Z ∧ j ∈ C.Z ∧ y ≤ j then
      some ⟨[(0, 1), (1, 1)] ++ wTerm C (C.sub (y + j)) (-1) ++
        (if y = j then [(C.v y, 2)] else [(C.v y, 1), (C.v j, 1)]), 2⟩
    else none
  | .vshift y s => if y ∈ C.Z ∧ s ∈ C.shiftSet y then
      some ⟨[(0, 1), (1, 1)] ++ wTerm C s (-1) ++ [(C.v y, 1)], 3⟩
    else none

/-- the goal form `6·R` without the constant: `-36nB + (8l+|D|)x + 18∑_Z v_y - 6∑_L (2+[i∈K]) b_i` -/
def goal (C : Cfg) : Form :=
  let a0 : ℤ := if 0 ∈ C.L then 6 * (2 + if 0 ∈ C.K then 1 else 0) else 0
  [(1, 8 * (C.L.length : ℤ) + C.D.length - a0), (2, -36 * (C.n : ℤ))] ++
  ((C.L.filter (· ≠ 0)).map fun i => (i + 2, -6 * (2 + if i ∈ C.K then 1 else 0))) ++
  C.Z.map fun y => (C.v y, 18)

/-- the constant `6(|K| + 2|L|)` -/
def const (C : Cfg) : ℤ := 6 * ((C.K.length : ℤ) + 2 * C.L.length)




end Shortcut.W8T.R8General
