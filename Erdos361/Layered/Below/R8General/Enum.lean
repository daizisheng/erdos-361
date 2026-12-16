import Erdos361.Layered.Below.R8General.Defs

/-! # W8T: complete enumeration of the configurations of 8.179 / 8.193 (no symmetry reduction, no pruning)

`Valid n c m Z z K L` is the list of combinatorial facts of the proof of 8.179/8.193 about the half-full
classes `Z`, the chosen `z`, and the threshold sets `K ⊆ L` (`K = K'` for `m ≥ 4`), on `Q = ℤ/n` with
target `c`:
* `1 ≤ |Z| ≤ n/2`; `Z` injective mod `n/2` when `(n,c) = (16,4), (18,6)`;
* `0 ∈ D` and `Z ⊆ K ⊆ L ⊆ D`, where `D = Q \ (c - Z - Z)`;
* `m = 3`: `c ∉ Z + K + L`;
* `m ≥ 4`: `c ∉ 2Z + (m-2)E` with `E = L ∪ {0}`, and `K = L \ (c - Z - L - (m-3)E)`.
`enum n c m` lists every such configuration (`mem_enum`), and `checkEnum` verifies one LP certificate per
listed configuration, in order. -/

set_option autoImplicit false

namespace Shortcut.W8T.R8General
open Shortcut.W8T.Z

/-- `i ∈ c - Z - Z` -/
def inCZZ (n c : ℕ) (Z : List ℕ) (i : ℕ) : Bool := Z.any fun a => Z.any fun b => (a + b + i) % n == c

/-- `D = ℤ/n \ (c - Z - Z)` as a sorted list -/
def Dof (n c : ℕ) (Z : List ℕ) : List ℕ := (List.range n).filter fun i => !inCZZ n c Z i

/-- the injectivity condition mod `n/2` -/
def injOK (n c : ℕ) (Z : List ℕ) : Bool :=
  if (n = 16 ∨ n = 18) ∧ c ≠ 8 then decide (Z.map (· % (n / 2))).Nodup else true

/-- admissible half-full class sets -/
def zOK (n c : ℕ) (Z : List ℕ) : Bool :=
  decide (1 ≤ Z.length) && decide (2 * Z.length ≤ n) && injOK n c Z &&
  Z.all (fun y => !inCZZ n c Z y) && !inCZZ n c Z 0

/-- `A ⊆ B` -/
def subB (A B : List ℕ) : Bool := A.all fun a => B.contains a

/-- `c ∉ Z + K + L` -/
def avoid3 (n c : ℕ) (Z K L : List ℕ) : Bool := Z.all fun y => K.all fun k => L.all fun l => (y + k + l) % n != c

/-- `t·E` (with `0·E = {0}`) as a sorted list of classes -/
def mulSet (n : ℕ) (E : List ℕ) : ℕ → List ℕ
  | 0 => [0]
  | t + 1 => let A := mulSet n E t; (List.range n).filter fun s => A.any fun a => E.any fun b => (a + b) % n == s

/-- `c ∈ 2Z + S` -/
def hitZZ (n c : ℕ) (Z S : List ℕ) : Bool := Z.any fun a => Z.any fun b => S.any fun s => (a + b + s) % n == c

/-- `K' = L \ (c - Z - L - S)` -/
def kPrime (n c : ℕ) (Z L S : List ℕ) : List ℕ :=
  L.filter fun k => !(Z.any fun y => L.any fun j => S.any fun s => (y + j + s + k) % n == c)

/-- the configurations of one `(n, c, m)` -/
def enum (n c m : ℕ) : List Cfg :=
  ((List.range n).sublists.filter (zOK n c)).flatMap fun Z =>
    let D := Dof n c Z
    (D.sublists.filter fun L => subB Z L).flatMap fun L =>
      if m = 3 then
        (L.sublists.filter fun K => subB Z K && avoid3 n c Z K L).flatMap fun K =>
          Z.map fun z => (⟨n, c, m, Z, D, z, K, L⟩ : Cfg)
      else
        let E := 0 :: L
        if hitZZ n c Z (mulSet n E (m - 2)) then [] else
          Z.map fun z => (⟨n, c, m, Z, D, z, kPrime n c Z L (mulSet n E (m - 3)), L⟩ : Cfg)

/-- one certificate per listed configuration, in order -/
def checkZip : List Cfg → List (DCert Rw) → Bool
  | [], [] => true
  | C :: cs, d :: ds => dcheck (rowOf C) (goal C) (const C) (some 8) d && checkZip cs ds
  | _, _ => false

theorem checkZip_sound : ∀ (cs : List Cfg) (ds : List (DCert Rw)), checkZip cs ds = true →
    ∀ C ∈ cs, ∃ d, dcheck (rowOf C) (goal C) (const C) (some 8) d = true
  | [], [], _ => by simp
  | C :: cs, d :: ds, h => by
    simp only [checkZip, Bool.and_eq_true] at h
    intro C' hC'
    rcases List.mem_cons.1 hC' with rfl | hm
    · exact ⟨d, h.1⟩
    · exact checkZip_sound cs ds h.2 C' hm
  | [], _ :: _, h => by simp [checkZip] at h
  | _ :: _, [], h => by simp [checkZip] at h

/-- the mathematical conditions on a configuration -/
structure Valid (n c m : ℕ) (Z : List ℕ) (z : ℕ) (K L : List ℕ) : Prop where
  Zsort : Z.Pairwise (· < ·)
  Ksort : K.Pairwise (· < ·)
  Lsort : L.Pairwise (· < ·)
  zZ : z ∈ Z
  card1 : 1 ≤ Z.length
  card2 : 2 * Z.length ≤ n
  inj : (n = 16 ∨ n = 18) → c ≠ 8 → (Z.map (· % (n / 2))).Nodup
  zeroD : ∀ a ∈ Z, ∀ b ∈ Z, (a + b) % n ≠ c
  ZL : ∀ y ∈ Z, y ∈ L
  LD : ∀ y ∈ L, y < n ∧ ∀ a ∈ Z, ∀ b ∈ Z, (a + b + y) % n ≠ c
  m3 : m = 3 → (∀ y ∈ Z, y ∈ K) ∧ (∀ k ∈ K, k ∈ L) ∧ ∀ y ∈ Z, ∀ k ∈ K, ∀ l ∈ L, (y + k + l) % n ≠ c
  m4 : m ≠ 3 → hitZZ n c Z (mulSet n (0 :: L) (m - 2)) = false ∧ K = kPrime n c Z L (mulSet n (0 :: L) (m - 3))

theorem sublist_of_lt {l₁ l₂ : List ℕ} (h1 : l₁.Pairwise (· < ·)) (h2 : l₂.Pairwise (· < ·))
    (hs : ∀ x ∈ l₁, x ∈ l₂) : List.Sublist l₁ l₂ :=
  List.sublist_of_subperm_of_pairwise (List.Nodup.subperm (h1.imp ne_of_lt) hs) h1 h2

theorem pairwise_Dof (n c : ℕ) (Z : List ℕ) : (Dof n c Z).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem mem_Dof {n c : ℕ} {Z : List ℕ} {y : ℕ} : y ∈ Dof n c Z ↔ y < n ∧ inCZZ n c Z y = false := by
  simp [Dof]

theorem inCZZ_false {n c : ℕ} {Z : List ℕ} {y : ℕ} :
    inCZZ n c Z y = false ↔ ∀ a ∈ Z, ∀ b ∈ Z, (a + b + y) % n ≠ c := by
  simp [inCZZ]

/-- every valid configuration is listed -/
theorem mem_enum {n c m : ℕ} {Z : List ℕ} {z : ℕ} {K L : List ℕ} (V : Valid n c m Z z K L) :
    (⟨n, c, m, Z, Dof n c Z, z, K, L⟩ : Cfg) ∈ enum n c m := by
  have hZn : ∀ y ∈ Z, y < n := fun y hy => (V.LD y (V.ZL y hy)).1
  have hZ : Z ∈ (List.range n).sublists.filter (zOK n c) := by
    rw [List.mem_filter, List.mem_sublists]
    refine ⟨sublist_of_lt V.Zsort List.pairwise_lt_range (fun y hy => List.mem_range.2 (hZn y hy)), ?_⟩
    simp only [zOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true']
    refine ⟨⟨⟨⟨V.card1, V.card2⟩, ?_⟩, ?_⟩, ?_⟩
    · unfold injOK
      split_ifs with h
      · exact decide_eq_true (V.inj h.1 h.2)
      · rfl
    · intro y hy; exact inCZZ_false.2 (V.LD y (V.ZL y hy)).2
    · exact inCZZ_false.2 (fun a ha b hb => by simpa using V.zeroD a ha b hb)
  have hL : L ∈ (Dof n c Z).sublists.filter fun L => subB Z L := by
    rw [List.mem_filter, List.mem_sublists]
    refine ⟨sublist_of_lt V.Lsort (pairwise_Dof n c Z) (fun y hy => mem_Dof.2 ⟨(V.LD y hy).1,
      inCZZ_false.2 (V.LD y hy).2⟩), ?_⟩
    simp only [subB, List.all_eq_true, List.contains_iff_mem]
    exact V.ZL
  unfold enum
  rw [List.mem_flatMap]
  refine ⟨Z, hZ, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨L, hL, ?_⟩
  by_cases hm : m = 3
  · obtain ⟨hZK, hKL, hav⟩ := V.m3 hm
    simp only [hm, if_true]
    rw [List.mem_flatMap]
    refine ⟨K, ?_, ?_⟩
    · rw [List.mem_filter, List.mem_sublists]
      refine ⟨sublist_of_lt V.Ksort V.Lsort hKL, ?_⟩
      simp only [subB, avoid3, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, bne_iff_ne, ne_eq]
      exact ⟨hZK, fun y hy k hk l hl => hav y hy k hk l hl⟩
    · exact List.mem_map.2 ⟨z, V.zZ, rfl⟩
  · obtain ⟨hhit, hK⟩ := V.m4 hm
    simp only [hm, if_false, hhit, Bool.false_eq_true]
    subst hK
    exact List.mem_map.2 ⟨z, V.zZ, rfl⟩

/-- The scalar core of 8.179 / 8.193 for one `(n, c, m)` whose enumeration is certified:
for every valid configuration, every point of `[0,8]^vars` satisfying the rows has `6R ≤ 0`. -/
theorem core_of_checkZip {n c m : ℕ} {ds : List (DCert Rw)} (hchk : checkZip (enum n c m) ds = true)
    {Z : List ℕ} {z : ℕ} {K L : List ℕ} (V : Valid n c m Z z K L) (y : ℕ → ℝ)
    (hy0 : ∀ j, 0 ≤ y j) (hy8 : ∀ j, y j ≤ 8)
    (hrows : ∀ d r, rowOf ⟨n, c, m, Z, Dof n c Z, z, K, L⟩ d = some r → r.Holds y) :
    (goal ⟨n, c, m, Z, Dof n c Z, z, K, L⟩).ev y + (const ⟨n, c, m, Z, Dof n c Z, z, K, L⟩ : ℝ) ≤ 0 := by
  obtain ⟨d, hd⟩ := checkZip_sound _ ds hchk _ (mem_enum V)
  exact dcheck_sound hd y hy0 (fun u hu j => by cases hu; exact_mod_cast hy8 j) hrows

end Shortcut.W8T.R8General
