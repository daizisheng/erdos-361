# Erdős Problem #361 — Lean 4 formalization

This repository contains a complete Lean 4 proof of the first-order asymptotics of
[Erdős Problem #361](https://www.erdosproblems.com/361), with a uniform lower bound and the corollaries on periodicity.

## Authors

Zhong Zhuang, Shisheng Li, Haijiao Cai, Xicheng Yang.

This repository is the formalization accompanying their paper *An asymptotic formula for subset sums avoiding a
prescribed value, with an extremal theorem on finite abelian groups*. The paper cites commit
`5b5bfaf57d3d5776b5a2466ebcf630b7050a56e2`; later commits change only documentation.

## The theorem

For $c>0$ and a positive integer $n$, let $F_c(n)$ be the largest size of a set $A\subseteq\lbrace 1,\dots,\lfloor cn\rfloor\rbrace$ such that no subset of $A$ sums to $n$.

Let $q(n)$ be the least positive integer that does not divide $n$. For a prime $p$ and $d\ge 0$, put $x^+=\max(x,0)$ and

```math
P_p(d)=\frac1p\sum_{j=0}^{p-2}\Bigl(d-\frac{j}{p-1}\Bigr)^{+},
\qquad
S(d)=\sup_{k\ge1}\,\Bigl|\,[0,d]\cap\bigcup_{j\ge1}\Bigl(\frac{j}{k+1},\frac{j}{k}\Bigr)\Bigr|,
```

where $|\cdot|$ is Lebesgue measure. For $0<d\le\frac12$ let

```math
M_n(d)=\max\Bigl(\frac{d}{q(n)},\ \sup_{p\ \mathrm{prime},\ p\nmid n}P_p(d),\ S(d)\Bigr),
```

and define $\Gamma_n(c)$ by

* $\Gamma_n(c)=M_n(c)$ for $0<c\le\frac12$;
* $\Gamma_n(c)=c-\frac12+M_n(1-c)$ for $\frac12<c<1$;
* $\Gamma_n(c)=c-\frac12$ for $c\ge1$.

**Theorem.** For every real $c>0$,

```math
\lim_{n\to\infty}\Bigl(\frac{F_c(n)}{n}-\Gamma_n(c)\Bigr)=0 .
```

Moreover, $F_c(n)\ge n\,\Gamma_n(c)-2$ for all real $c>0$ and all $n\ge1$.

The three terms of $M_n$ correspond to three constructions:

* multiples of the non-divisor $q(n)$;
* a staircase of residues modulo a prime $p\nmid n$;
* the interval staircase $\lbrace x : x/n\in\bigcup_j(\frac{j}{k+1},\frac jk)\rbrace$.

The theorem says that these constructions are optimal to first order. For example, if $6\mid n$, then $F_{3/4}(n)=\frac{5}{16}n+o(n)$ when $4\nmid n$ and $F_{3/4}(n)=\frac{3}{10}n+o(n)$ when $4\mid n$.

In Lean (`Erdos361/Model/Final/Statement.lean`):

```lean
theorem Erdos361.Final.erdos361_unconditional : Erdos361.Final.Erdos361Asymptotic

def Erdos361Asymptotic : Prop :=
  ∀ c : ℝ, 0 < c → ErrorTendsToZero (fNorm c) (finalMainTerm c)
```

| Mathematics | Lean |
| :--- | :--- |
| $F_c(n)$ | `subsetSumAvoidanceNumber c n` (= `maxSubsetSumAvoidingCard ⌊c*n⌋₊ n`, the same definitions as FormalConjectures `ErdosProblems/361.lean`) |
| $F_c(n)/n$ | `fNorm c n` |
| $q(n)$ | `snd n` |
| $P_p(d)$ | `stair p d` |
| $S(d)$ | `envelope d` (with `gamma k` $=\bigcup_{j\ge1}(\frac{j}{k+2},\frac{j}{k+1})$, i.e. index shifted by one) |
| $M_n(d)$ | `mPrime n d` |
| $\Gamma_n(c)$ | `finalMainTerm c n` |

The asymptotic formula is proved in `Erdos361/Main.lean`. Both assertions together are stated in `Erdos361/Paper/SharpStatement.lean`
and proved in `Erdos361/Paper/Sharp.lean`:

```lean
theorem Erdos361.Paper.thm_main : Erdos361.Paper.MainTheorem

def MainTheorem : Prop := AsymptoticFormula ∧ SharpLowerBound

def SharpLowerBound : Prop :=
  ∀ c : ℝ, 0 < c → ∀ n : ℕ, 1 ≤ n →
    (n : ℝ) * finalMainTerm c n - 2 ≤ subsetSumAvoidanceNumber c n
```

Also proved (namespace `Erdos361.Paper`):

| Result | Lean |
| :--- | :--- |
| The case $c=\frac34$, $6\mid n$ | `three_quarters_not_four`, `three_quarters_four` |
| For fixed $0<c<1$, $\Gamma_n(c)$ is periodic in $n$ with an explicit minimal period | `period_i` (periods 12 for $c=\frac34$ and 420 for $c=\frac3{10}$: `period_quarter`, `period_three_tenths`) |
| $F_c(n)/n$ along $q(n)\to\infty$, and its limiting distribution | `period_ii`, `period_iii` |
| Piecewise linear formula for $S(d)$ | `S_formula_low`, `S_formula_rows` |
| In $M_n$ only the least prime $p\nmid n$ matters | `mPrime_eq`, `finalMainTerm_eq` |
| The extremal theorem for every finite abelian group | `ordinarySup_eq_budget` |

## Reading the proof alongside the paper

[`Erdos361/Paper/Index.lean`](Erdos361/Paper/Index.lean) lists the results in the order of the paper. Each entry gives
the number, the title and the label of a result, then its Lean statement, then a reference to the proof. For example:

```lean
/-- **Theorem 1.6 (Extremal theorem on finite abelian groups)**, `thm:abelian`. -/
theorem thm_abelian (ν : G) {d : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) :
    ordinarySup ν d = abelianBudget ν d := ordinarySup_eq_budget ν hd hd2
```

The file starts with a dictionary between the notation of the paper and the Lean names, and ends with a short list of the
results that have no Lean statement of their own, with the reasons. None of them is assumed anywhere.

`import Erdos361` gives access to everything: the main theorem, the corollaries, the theorem for finite abelian groups,
reverse rounding, and the index.

`PAPER_PROGRESS.md` gives the same correspondence by labels, and describes where the Lean proofs differ from the text.

## Build

- Lean `v4.36.0` (see `lean-toolchain`).
- Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (see `lake-manifest.json`).

```sh
lake exe cache get      # download prebuilt Mathlib files
lake build              # build the whole project; prints the axioms of the main theorems
```

A cold build of the project (Mathlib cached, 128 cores) takes about 3 minutes of wall time.

## Trust

The proofs use only the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no
project-declared axiom and no use of `native_decide`. To check this yourself, save the following as `Check.lean` in the
root directory and run `lake env lean Check.lean` after the build:

```lean
import Erdos361

#print Erdos361.Final.Erdos361Asymptotic
#print axioms Erdos361.Final.erdos361_unconditional
#print axioms Erdos361.Paper.thm_main
#print axioms Erdos361.Paper.ordinarySup_eq_budget
#print axioms Erdos361.Paper.period_iii
#print axioms Erdos361.Paper.reverse_rounding
```

The build itself fails if one of the main results depends on another axiom (`Erdos361/Axioms/Check.lean`). The compiled
modules can also be replayed in the Lean kernel, one module at a time:

```sh
find Erdos361 -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | xargs -n 1 lake env leanchecker
```

## Layout

The proof follows the paper. Paths are relative to `Erdos361/`.

| Directory | Contents |
| :--- | :--- |
| `Paper/Index.lean` | The results in the order of the paper |
| `Paper/` | The proof of the paper: definitions and statements (`Defs`, `Statements`), assembly (`Assembly`, `Main`), and one or more files for each of its sections |
| `Paper/Window/` | The window lemma: corner estimates and formula for the interval staircase |
| `Model/Final/` | The original problem (`Statement.lean`, matching the FormalConjectures definitions) and admissible models |
| `Entry/` | Entry reductions: repeated summands (via Roth), the reflection identity, lower-bound constructions |
| `Model/DiscreteBridge.lean` | The discrete–continuous bridge |
| `W0/` | Measure and Kneser-type tools: finite and circle sumsets (`W0/Vendor/`, `PeriodKneser`), windows, central filling |
| `Layered/Common/`, `Layered/Interface/` | Relative sources, layers of a prime kernel, growth of sumsets |
| `Layered/Upper/` | Reflections about the target, sums of fibres in 3-groups, and other tools for kernels of prime order |
| `Critical/` | One compatibility lemma for masses |
| `Axioms/` | Axiom-list check |

The top-level composition is:

```
Erdos361.Final.erdos361_unconditional
  = Erdos361.Paper.erdos361_paper                     -- Paper/Main.lean
  = erdos361_of_paper scalarRelative upperKernel lowKernelTwo lowKernelThree
      lowKernelFiveSeven lowKernelLarge discreteModelBridge candidateLowerBound
      distinctSumBridge reflectionBridge largeCutoffBridge
```

`erdos361_of_paper` (`Paper/Assembly.lean`) proves the theorem from these inputs.

The extremal theorem behind it is proved for every finite abelian group (`Paper/Abelian.lean`):

```lean
theorem Erdos361.Paper.ordinarySup_eq_budget (ν : G) {d : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2) :
    ordinarySup ν d = abelianBudget ν d
```
