import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Factors

/-! # W8LOW: the recursion of Proposition 8.158 (`p8final.py`), computable port

Line-by-line port of `p8final.py` over `ℚ` (failure = `false`). Soundness against the window system of 8.158 is
in later modules; this file only defines the computation. -/

set_option autoImplicit false

namespace Shortcut.W8LOW.P8

/-- the distinct prime factors of `i` (python `primes`) -/
def primes (i : ℕ) : List ℕ := (Nat.primeFactorsList i).dedup

def isPrimeI (i : ℕ) : Bool := decide (2 ≤ i) && Nat.minFac i == i

def allowedI (i L h : ℕ) : Bool :=
  decide (max (h + 2) 7 ≤ i) && 60 % i != 0 && (L == 7 || 420 % i != 0) &&
    (primes i).any fun p => decide (L ≤ p) || (decide (2 < p) && i % (p * p) == 0) || i % 8 == 0

def exception (M i : ℕ) : Bool := M == 24 && (i == 24 || i == 25 || i == 27)

def evenB (i : ℕ) : Bool := i % 2 == 0

/-- `f_k(i) = (1 + ⌊(i - 2 - 2·[2∣i ∧ 2∣k])/k⌋)/i` -/
def fk (i k : ℕ) : ℚ := ((1 + (i - 2 - (if evenB i && evenB k then 2 else 0)) / k : ℕ) : ℚ) / i

/-- inner loop of `coefficients` for one `k > 2`: state `(p, d, fmax)`; `none` = cutoff not reached -/
def coefLoop (M L h k : ℕ) : ℕ → ℕ → ℚ × ℚ × ℚ → Option (ℚ × ℚ × ℚ)
  | 0, _, _ => none
  | fuel + 1, i, (p, d, fm) =>
    if 28 ≤ i ∧ (((i + k - 2 : ℕ) : ℚ) / ((i * k : ℕ) : ℚ)) ≤ min p d then some (p, d, fm)
    else if allowedI i L h then
      let f := fk i k
      let d' := max d f
      let w0 : ℚ := if M ≤ i ∧ !isPrimeI i then f else f / 2
      let (w, fm') := if exception M i then (min f ((f + 2 / (i : ℚ)) / 2), max fm (min f ((f + 2 / (i : ℚ)) / 2)))
        else (w0, fm)
      coefLoop M L h k fuel (i + 1) (max p w, d', fm')
    else coefLoop M L h k fuel (i + 1) (p, d, fm)

/-- `(P_k, D_{k+2}, F_k)` for one `k ≥ 2` -/
def coefK (M L h k : ℕ) : Option (ℚ × ℚ × ℚ) :=
  let p : ℚ := 1 / (k : ℚ)
  let fm : ℚ := max p (1 / (2 * (max (if L == 7 then 7 else 8) (h + 2) : ℕ)))
  if k ≤ 2 then some (p, p, fm) else coefLoop M L h k 40000 7 (p, p, fm)

/-- `C_{m,t}` -/
def bound (M L m t : ℕ) : ℚ :=
  let g := Nat.gcd m t
  let k := m + t
  (List.range' M (201 - M)).foldl (fun C i =>
    if isPrimeI i || !allowedI i L 0 then C else
    let f : ℚ := ((g * ((i - 2 - (if evenB i && evenB g then 2 else 0)) / g) + k : ℕ) : ℚ) / i
    if exception M i && (f + 2 * (k : ℚ) / i) / 2 ≤ 1 then C else max C f)
    (1 + ((k - 2 : ℕ) : ℚ) / 201)

/-- all `(m,t)` for which `C_{m,t}` is used -/
def bndPairs : List (ℕ × ℕ) :=
  ((List.range' 1 7).flatMap fun m => (List.range' 1 (8 - m)).map fun t => (m, t)) ++
    [(5, 5), (6, 6)]

/-- coefficient tables: `P k`, `D k`, `F k` as lists indexed by `k` (`0 ≤ k ≤ 62`), and `C_{m,t}` -/
structure Coef where
  P : List ℚ
  D : List ℚ
  F : List ℚ
  Cb : List ((ℕ × ℕ) × ℚ)

def mkCoef (M L h : ℕ) : Option Coef :=
  let ks := List.range' 2 59
  match ks.mapM (coefK M L h) with
  | none => none
  | some cs =>
    some ⟨[0, 0] ++ cs.map (·.1), [0, 0, 0, 1] ++ cs.map (·.2.1), [0, 0] ++ cs.map (·.2.2),
      bndPairs.map fun mt => (mt, bound M L mt.1 mt.2)⟩

def Coef.p (C : Coef) (k : ℕ) : ℚ := C.P.getD k 0
def Coef.d (C : Coef) (k : ℕ) : ℚ := C.D.getD k 0
def Coef.f (C : Coef) (k : ℕ) : ℚ := C.F.getD k 0
/-- `C_{m,t}` from the table (recomputed if absent) -/
def Coef.bnd (C : Coef) (M L m t : ℕ) : ℚ := (C.Cb.lookup (m, t)).getD (bound M L m t)

def ceilQ (x : ℚ) : ℤ := ⌈x⌉
def floorN (x : ℚ) : ℕ := ⌊x⌋₊

def rank (M : ℕ) (x y : ℚ) : ℚ :=
  if x ≤ 1 then (if y ≤ 0 then 0 else 2)
  else max 0 (max (2 * y / x - max 0 (1 - 2 / x) / M) (if x < 2 then y / (x - 1) else 0))

/-- index range `max 0 (r-N+1) ≤ i < min N (r/2+1)` for integer `r` -/
def pairIdx (N : ℕ) (r : ℤ) : List ℕ :=
  let lo : ℤ := max 0 (r - N + 1)
  let hi : ℤ := min N (r / 2 + 1)
  (List.range (hi - lo).toNat).map fun s : ℕ => (lo + (s : ℤ)).toNat

def mRange (L : ℕ) : List ℕ := if 7 < L then [2, 3, 4, 5, 6] else [2, 3, 4]

/-- state of the tail loop -/
structure TSt where
  W : List ℚ
  RR : List ℚ
  Y : ℚ
  done : Bool

/-- one segment of the tail loop (segment `i` of `N`, evaluated at `U = K`) -/
def tailStep (C : Coef) (M : ℕ) (H B : ℚ) (N : ℕ) (U : ℚ) (st : TSt) (i : ℕ) : TSt :=
  if st.done then st else
  let v : ℚ := 1 - (i : ℚ) / N + 1 / U
  let k := min 60 (max (floorN H) (floorN ((H + 1 / U) / v)))
  let R : ℚ := max 0 (2 * (B - st.Y) / v - 1 / (M : ℚ))
  if 1 < R then ⟨st.W, st.RR, st.Y, true⟩ else
  let cap := if R ≤ C.p k then C.p k else C.f k
  ⟨st.W ++ [cap], st.RR ++ [R], st.Y + cap / N, false⟩

/-- the block-pair bound of the tail for multiplicity `m` -/
def tailZ (C : Coef) (M : ℕ) (H : ℚ) (L N : ℕ) (U : ℚ) (st : TSt) (m : ℕ) : ℚ :=
  let r := ceilQ ((2 - (H + 1 / U) / m + 2 / U) * N)
  (pairIdx N r).foldl (fun z (i : ℕ) =>
    let j := (r - i).toNat
    let C0 := C.bnd M L m m / m
    let Cc := if st.RR.getD i 0 + st.RR.getD j 0 > C0 then 1 / (m : ℚ) else C0
    z - max 0 (st.W.getD i 0 + st.W.getD j 0 - Cc) / (if i = j then 2 else 1) / N) st.Y

/-- the tail check (`U ≥ K`) -/
def tail (C : Coef) (M : ℕ) (H B : ℚ) (L N : ℕ) (U : ℚ) : Bool :=
  let st := (List.range N).foldl (tailStep C M H B N U) ⟨[], [], 0, false⟩
  st.done || decide (st.Y ≤ B) || (mRange L).any fun m => decide (tailZ C M H L N U st m ≤ B)

/-- state of the window loop -/
structure St where
  W : List ℚ
  R : List ℚ
  p : List ℚ   -- p[0..i]
  ok : Bool    -- early success

/-- pair improvements of `p[i+1]` -/
def pairImprove (C : Coef) (M L : ℕ) (b : ℚ) (v W R p : List ℚ) (i : ℕ) (pi1 : ℚ) : ℚ :=
  (List.range i).foldl (fun acc (j : ℕ) =>
    (List.range' 1 7).foldl (fun acc (m : ℕ) =>
      ((List.range' 1 (8 - m)).takeWhile fun (t : ℕ) => decide (m * v.getD j 0 + t * v.getD i 0 ≤ b)).foldl
        (fun acc (t : ℕ) =>
          if m * W.getD j 0 + t * W.getD i 0 ≤ 1 then acc else
          let C0 := C.bnd M L m t
          let Cv := if m * R.getD j 0 + t * R.getD i 0 > C0 then 1 else C0
          let new := (Cv + max 0 ((m : ℚ) - t) * W.getD i 0 + max 0 ((t : ℚ) - m) * W.getD j 0) / (max m t : ℕ)
          min acc (p.getD j 0 + ((W.drop (j + 1)).take (i - (j + 1))).sum + new)) acc) acc) pi1

/-- the window bound `z1` of one step (window at checker time `x`, score target `y`) -/
def stepZ1 (C : Coef) (M : ℕ) (b x y : ℚ) : ℚ :=
  let k := min 60 (floorN (b / x))
  let z0 := min (C.p k) (C.d k * (x - 1))
  ((List.range' k 2).filter fun j => decide (j ≤ 60)).foldl (fun z (j : ℕ) =>
    let r := min x (b / j)
    let e := (x - r) * C.d k
    let t0 := max (1 / (j : ℚ)) (min (C.p j) (C.d (j + 2) * max 0 (r - 1)))
    let t := if rank M r (y - e) > C.p j then min t0 (C.f j) else t0
    min z (t + e)) z0

/-- one step of the window loop at a node (`b`, `v`, `target` computed at the node) -/
def nodeStep (C : Coef) (M L n depth : ℕ) (b target : ℚ) (v : List ℚ) (st : St) (i : ℕ) : St :=
  if st.ok then st else
  let x := v.getD i 0
  let y := target - st.p.getD i 0
  let Ri := rank M x y
  if 1 < Ri then ⟨st.W, st.R ++ [Ri], st.p, true⟩ else
  let z1 := stepZ1 C M b x y
  let z := if i = 0 then z1 else min z1 (st.W.getD (i - 1) 0)
  let W := st.W ++ [z]
  let R := st.R ++ [Ri]
  let pi1 := st.p.getD i 0 + z
  let pi1' := if 5 ≤ depth ∨ n ≤ 8 then pairImprove C M L b v W R st.p i pi1 else pi1
  let p := st.p ++ [pi1']
  if (5 ≤ depth ∨ n ≤ 8) ∧ pi1' + ((n - 1 - i : ℕ) : ℚ) * z ≤ target then ⟨W, R, p, true⟩
  else ⟨W, R, p, false⟩

/-- the block-pair bound for multiplicity `m` -/
def blockZ (C : Coef) (M L n : ℕ) (b u : ℚ) (st : St) (m : ℕ) : ℚ :=
  let r := ceilQ (2 * u - b / m)
  (pairIdx n r).foldl (fun z (i : ℕ) =>
    let j := (r - i).toNat
    let C0 := C.bnd M L m m / m
    let Cc := if st.R.getD i 0 + st.R.getD j 0 > C0 then 1 / (m : ℚ) else C0
    z - max 0 (st.W.getD i 0 + st.W.getD j 0 - Cc) / (if i = j then 2 else 1)) st.W.sum

/-- one node of the bisection: `true` = refuted at this node -/
def nodeOK (C : Coef) (M : ℕ) (H B : ℚ) (L n : ℕ) (l u : ℚ) (depth : ℕ) : Bool :=
  let b := H * u + 1
  let v : List ℚ := (List.range n).map fun i : ℕ => u - (i : ℚ)
  let target := B * l
  let st := (List.range n).foldl (nodeStep C M L n depth b target v) ⟨[], [], [0], false⟩
  st.ok || decide (st.p.getD n 0 ≤ target) ||
  (mRange L).any fun m => decide (blockZ C M L n b u st m ≤ target)

/-- bisection to depth `deep` -/
def valid (C : Coef) (M : ℕ) (H B : ℚ) (L n deep : ℕ) : ℕ → ℚ → ℚ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, l, u, depth =>
    nodeOK C M H B L n l u depth ||
    (decide (depth < deep) &&
      valid C M H B L n deep fuel l ((l + u) / 2) (depth + 1) &&
      valid C M H B L n deep fuel ((l + u) / 2) u (depth + 1))

/-- the `n = 1`, `⌊H⌋ = 4` affine endpoint checks -/
def endpointOK (C : Coef) (H B : ℚ) (L : ℕ) : Bool :=
  [1 / (1 - 2 * B), 2].all fun U =>
    if L = 7 then decide (max (1 / 4) (C.d 6 * (U - 1)) ≤ B * U)
    else
      let r := (H * U + 1) / 5
      decide (r ≤ U ∧ max (1 / 5) (C.d 7 * (r - 1)) + (U - r) / 2 ≤ B * U)

/-- one parameter row -/
def go (M : ℕ) (H B : ℚ) (L : ℕ) (first : ℕ := 1) (deep : ℕ := 7) : Bool :=
  match mkCoef M L (floorN H) with
  | none => false
  | some C =>
    let K : ℕ := if 6 ≤ H then 128 else 50
    tail C M H B L 400 K &&
    (List.range' first (K - first)).all fun n =>
      if n = 1 ∧ floorN H = 4 then endpointOK C H B L
      else valid C M H B L n deep (deep + 1) n (n + 1) 0

def rows : List (ℕ × ℚ × ℚ × ℕ) :=
  [(22, 252/73, 27/146, 11), (22, 7/2, 14/79, 11),
   (14, 252/73, 4/21, 7), (14, 4, 5/28, 7), (14, 9/2, 1/6, 7),
   (24, 17/4, 3/20, 11), (24, 175/41, 6/41, 13), (24, 30/7, 1/7, 17),
   (24, 42/8, 1/8, 11), (25, 56/9, 1/9, 11), (25, 72/10, 1/10, 11)]



end Shortcut.W8LOW.P8
