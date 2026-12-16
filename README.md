# Erdős Problem #361 — Lean 4 formalization

This repository contains a complete Lean 4 proof of the asymptotic formula for Erdős Problem #361:

```lean
theorem Erdos361.Final.erdos361_unconditional : Erdos361.Final.Erdos361Asymptotic
```

The theorem is stated in `Erdos361/Model/Final/Statement.lean` and proved in `Erdos361/Main.lean`.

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
