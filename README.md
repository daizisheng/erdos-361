# Erdős Problem #361 — Lean 4 formalization

This repository contains a complete Lean 4 proof of the first-order asymptotics of
[Erdős Problem #361](https://www.erdosproblems.com/361), with a uniform lower bound and the corollaries on periodicity.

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
M'_n(d)=\max\Bigl(\frac{d}{q(n)},\ \sup_{p\ \mathrm{prime},\ p\nmid n}P_p(d),\ S(d)\Bigr),
```

and define $\Gamma_n(c)$ by

* $\Gamma_n(c)=M'_n(c)$ for $0<c\le\frac12$;
* $\Gamma_n(c)=c-\frac12+M'_n(1-c)$ for $\frac12<c<1$;
* $\Gamma_n(c)=c-\frac12$ for $c\ge1$.

**Theorem.** For every real $c>0$,

```math
\lim_{n\to\infty}\Bigl(\frac{F_c(n)}{n}-\Gamma_n(c)\Bigr)=0 .
```

Moreover, $F_c(n)\ge n\,\Gamma_n(c)-2$ for all real $c>0$ and all $n\ge1$.

The three terms of $M'_n$ correspond to three constructions:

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
| $M'_n(d)$ | `mPrime n d` |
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
| In $M'_n$ only the least prime $p\nmid n$ matters | `mPrime_eq`, `finalMainTerm_eq` |
| The extremal theorem for every finite abelian group | `ordinarySup_eq_budget` |

## Build

- Lean `v4.36.0` (see `lean-toolchain`).
- Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (see `lake-manifest.json`).

```sh
lake exe cache get      # prebuilt Mathlib
lake build              # builds both libraries; prints the axioms of the main theorem
```

A cold build of the project (Mathlib cached, 128 cores) takes about 2.5 minutes of wall time.

## Trust

`Erdos361/Main.lean` runs `#print axioms` on the main theorem and also checks the axiom list programmatically
(`Erdos361/Axioms/Check.lean`); the same check is applied to the other results above. The list contains only the three standard axioms `propext`, `Classical.choice`,
`Quot.sound`. There is no `sorry`, no project-declared axiom and no use of `native_decide`.

## Layout

The proof follows the paper; `PAPER_PROGRESS.md` maps each result of the paper to its Lean name.

| Directory | Contents |
| :--- | :--- |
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
