# Erdős Problem #361 — Lean 4 formalization

This repository contains a complete Lean 4 proof of the first-order asymptotics of
[Erdős Problem #361](https://www.erdosproblems.com/361).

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

The three terms of $M'_n$ correspond to three constructions:

* multiples of the non-divisor $q(n)$;
* a staircase of residues modulo a prime $p\nmid n$;
* the interval staircase $\lbrace x : x/n\in\bigcup_j(\frac{j}{k+1},\frac jk)\rbrace$.

The theorem says that these constructions are optimal to first order. For example, it gives $F_{3/4}(n)=\frac{5}{16}n+o(n)$ when $6\mid n$, $4\nmid n$, $5\nmid n$, and $F_{3/4}(n)=\frac{3}{10}n+o(n)$ when $6\mid n$, $4\mid n$, $5\nmid n$ (this example is derived in the paper; it is not stated separately in Lean).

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

The main theorem is proved in `Erdos361/Main.lean`.

## Build

- Lean `v4.36.0` (see `lean-toolchain`).
- Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (see `lake-manifest.json`).

```sh
lake exe cache get      # prebuilt Mathlib
lake build              # builds both libraries; prints the axioms of the main theorem
```

A cold build of the project (Mathlib cached, 128 parallel jobs) takes about 8.5 minutes of wall time and about 5.2 CPU-hours.

## Trust

`Erdos361/Main.lean` runs `#print axioms` on the main theorem and also checks the axiom list programmatically (`Erdos361/Axioms/Native.lean`). The list contains:

* the three standard axioms `propext`, `Classical.choice`, `Quot.sound`;
* the auxiliary axioms introduced by `native_decide`: 722 of them, one for each kernel-external evaluation of a finite certificate.

There is no `sorry` and no project-declared axiom. `native_decide` is used only for finite certificate checks, mostly in `Layered/Upper` and `Layered/Below`.

## Layout

The directories follow the sections of the accompanying paper.

| Directory | Paper | Contents |
| :--- | :--- | :--- |
| `Model/Final/` | §1, §3 | The original problem (`Statement.lean`, matching the FormalConjectures definitions), admissible models, the statement `CoreJia` of the layered inequality, conditional assembly |
| `Entry/` | §2 | Entry reductions: `F ≤ G + o(n)` (via Roth), the reflection identity, lower-bound constructions (`Unified/LowerBound.lean`, `Unified/Bridges.lean`) |
| `Model/DiscreteBridge.lean`, `Model/ZeroFibre/` | §3 | Discrete–continuous model bridge `Erdos361.Closure.discreteModelBridge` |
| `W0/` | §4 | Theorem W0 (`W0/Closed.lean`), Kneser-type tools (`W0/Vendor/`), the corner certificates (`CertificateGroups/`, `CertifiedCorners/`) |
| `Critical/` | §5–7 | Unit-prime and cyclic critical branches, prefix geometry, assembly of the unit-prime remainder |
| `PrimeFive/` | §7 | The branch `5 ∥ q` (Theorem "five") |
| `Layered/` | §8 | The layered inequality; see below |
| `Axioms/` | — | Axiom-list checks |

`Layered/` contains the following:

| Directory | Contents |
| :--- | :--- |
| `Interface/`, `Common/` | Models, masses, half-density and capacity interfaces, conductors |
| `Reduction/` | Reduced models, support restriction, single-layer descent, elimination of a prime factor, the unique active prime |
| `Exits/` | Small cutoff and zero top mass |
| `Upper/` | The upper window `d ≥ 1/3` (`Top.lean`, `Paid2.lean`), relative stability (`Stab/`), scalar certificates (`Lib/`) |
| `Low/` | Low cut and the low-density window rows |
| `Below/` | Windows below `1/3`, including the small-index certificates (`R8General/`) |
| `Window/` | The ordinary §8 window for radical targets, and the final composition (`Close.lean`) |
| `Assembly.lean` | `Shortcut.W8ASM.original : Erdos361.Final.CoreJia` |

The top-level composition is:

```
Erdos361.Final.erdos361_unconditional
  = Shortcut.WIN.erdos361_window                      -- Layered/Window/Close.lean
  = Summit.finish Shortcut.W8ASM.original Summit.upper radical
```

## Notes

* Declaration names and namespaces (`Shortcut.*`, `Leanify.*`, `CoreJia.*`, …) are kept from the development history. Only the file layout was reorganized. `MODULE_MAP.tsv` maps the earlier module names to the current ones.
* Two libraries share the source root: `Erdos361Base` uses default options, and `Erdos361Layered` uses the options in `lakefile.toml`.
* `MANIFEST.tsv` lists every source file with its SHA-256.
