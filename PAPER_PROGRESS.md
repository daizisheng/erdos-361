# Progress: Lean proof following the paper (E361_Unified)

Updated 2026-12-17 01:40 (Beijing). **Finished.**

`Erdos361.Final.erdos361_unconditional` (`Erdos361/Main.lean`) is now proved through
`Erdos361.Paper.erdos361_paper`, that is `erdos361_of_paper` with every input supplied. No hypothesis remains.
`Erdos361/Model/Final/Statement.lean` is unchanged.

- **Last full build:** 2026-12-17 01:27, from an empty build directory, successful (7911 jobs, 2 min 32 s;
  the old route took about 8.5 min).
- **Axioms:** 3 (`propext`, `Classical.choice`, `Quot.sound`). Before: the same 3 plus 722 from `native_decide`.
  The gate in `Axioms/Check.lean` now rejects everything else. `leanchecker`, run on
  each of the 129 modules separately, reports no error; the root file `Erdos361.lean` only imports `Main` and declares nothing.
  (`leanchecker Erdos361` selects all modules at once and crashes with exit code 139, without reporting an error in a proof.)
- **Open inputs:** none.

## Paper to Lean

Labels are those of the English paper (`en_unified/sec`); § numbers in Lean comments are those of `E361_Unified.md`.
Names are in `Erdos361.Paper` unless given in full. `proved-new`: written for this paper.
`proved-by-old`: an existing proof of the same statement, kept, with no certificates; the argument may differ in detail.

| Paper result | Lean | Status |
|---|---|---|
| `thm:main` | `Erdos361.Final.erdos361_unconditional`, `erdos361_paper`, `erdos361_of_paper` | proved-new |
| `prop:basic-lower` (asymptotic form) | `Erdos361.Unified.candidateLowerBound` | proved-by-old |
| `prop:dedup-refl` | `Erdos361.Unified.distinctSumBridge`, `reflectionBridge`, `largeCutoffBridge` | proved-by-old |
| `prop:bridge` (App. A) | `Erdos361.Closure.discreteModelBridge` | proved-by-old |
| `prop:S-formula` (upper half, at the corners) | `Window.Corners.le_envelope`, `Window.corners_envelope` | proved-new |
| `lem:mixed-growth` | `CoreJia.MultiSourceGrowth.repeated_increment`, `mixed_repeated_increment` | proved-by-old |
| `lem:deficit-bound` | `vacancy_phi` | proved-new |
| `lem:deficit-subadd`, `lem:pre-deficits` | `row_beta_mono`, `row_beta_add`, `row_beta_le`, `row_beta_reflect` | proved-new |
| `prop:divisor-bound` | `divisor_bound_top`, `divisor_bound` | proved-new |
| `prop:relative-divisor` | `safe_divisor`, `labels_top_of_failure` | proved-new |
| `lem:complementary-transfer` | `CoreJiaR7Counted.exact_S`, `row_v_top`, `row_l0`, `row_transfer` | proved-new from old layer lemmas |
| `lem:win-slices` | `Window.Win`, `Window.win_of_model`, `Window.Win.Z1` … `Window.Win.Z4` | proved-new |
| `lem:win-center` | `Window.center_bound` (windows), `center_bound` (general) | proved-new |
| `lem:win-avg` | `Window.Win.z2` | proved-new |
| `lem:win-low` | `Window.low_corners`, `Window.single_band` | proved-new |
| `prop:win-corners` (App. B) | `Window.corners`; rows in `Many`, `FrontTwo`, `FrontThree`, `BackTwo`, `BackThree`, `SixThree`, `SixFour` | proved-new |
| `thm:window`, `cor:trivial-group` (upper bound) | `Window.win_bound`, `Window.w0` | proved-new |
| `lem:rel-window` | `Scalar.WPair.window`, `Scalar.Src.clocked` | proved-new |
| `thm:scalar-relative` | `scalarRelative` | proved-new |
| `lem:pre-short` | `row_short` | proved-new |
| `lem:pre-pair` | `row_pair` | proved-new |
| `lem:pre-decomp` … `lem:pre-sums` | `two_prefix_split`, `Rows.gap_slope`, `two_prefix_core`, `two_prefix_dense` | proved-new |
| `lem:up-dense` | `upperCount_dense_large` | proved-new |
| `lem:up-phase` | `row_phase` | proved-new |
| `lem:up-sparse` | `upperCount_sparse` | proved-new |
| `lem:up-R` | `row_center`, `row_center'`, `row_center_self` | proved-new |
| `lem:up-short` | `upperCount_dense_small` | proved-new |
| `prop:upper-large-prime` | `upperKernel` | proved-new |
| `lem:up-checks` (d) | `upLow_of_env` (`B ≥ B₀`), `UpLow.c1` … `UpLow.c9` | proved-new |
| `lem:up-checks` (e) | `envelope_upper_window` | proved-new |
| `lem:up-fullfibre` | `Shortcut.W8UP.pair_le`, `Shortcut.W8UP.triple_le`, `UpLow.pi_lt` | proved-by-old |
| `lem:up-coprime3` | `relSup_coprime_three`; order 2: `two_kernel`, the claim: `low_claim` | proved-new |
| `lem:up-order3` | `order_three` | proved-new |
| `prop:up-relative6` | `relSup_six`; one step: `three_kernel` | proved-new |
| `lem:up-middle` | `upper_middle`; one triple: `Nested.triple_le`, grouping: `nested_layers` | proved-new |
| `thm:upper-window` | `upperOrdinary_of_kernel`, `upperRelative_of_kernel`; `upperOrdinary`, `upperRelative` | proved-new |
| `lem:abelian-elementary` (ii) | `exists_avoiding`, `exists_hom_neg_one` | proved-new |
| `prop:model-lower` | `budget_le_ordinarySup` | proved-new |
| `thm:abelian` | `ordinarySup_eq_budget` | proved-new |
| `lem:sm-setup` | `rows_of_failure`, `lowRowsOfFailure` | proved-new |
| `lem:sm-L` | `row_word` | proved-new |
| `lem:sm-marked` | `marked_transfer`, `row_transfer` | proved-new |
| `lem:sm-short-reflection` | `row_short_low` | proved-new |
| `lem:sm-bottom` | `lowCount_bottom` | proved-new |
| `lem:sm-half-target`, `lem:sm-doubling` | `half_target`, `envelope_double`, `stair_double`, `stair_reflect` | proved-new |
| `prop:sm-order-two` | `lowKernelTwo` | proved-new |
| `prop:sm-order-three` | `lowKernelThree` (`lowCount_three`) | proved-new |
| `prop:lg-dense-middle` | `lowCount_mid_dense` | proved-new |
| `prop:lg-dense-long` | `lowCount_long_dense` | proved-new |
| `prop:lg-sparse-middle` | `lowCount_mid_sparse` | proved-new |
| `prop:lg-sparse-long` | `lowCount_long_sparse` | proved-new |
| `cor:lg-done` | `lowKernelLarge` | proved-new |
| `prop:fs-dense`, `prop:fs-sparse` | `lowCount_five_seven_dense`, `lowCount_five_seven_sparse`, `lowKernelFiveSeven` | proved-new |
| `thm:small-cutoff` | `lowRelative_of_kernels`, `lowRelative` | proved-new |

**Not formalized** (not needed for the asymptotic formula of `thm:main`): `prop:reverse-rounding`,
`cor:three-quarters`, `cor:period`, the uniform constants in `prop:basic-lower` and `prop:sharp-lower`,
`lem:finite-selection`.

## Differences from the text

- **§5 corners.** For rows 4–6 with three and four windows, the linear combinations were found by linear programming
  over the window facts instead of copying the displayed derivations. The case splits on the minimum `a` may differ.
- **Formula (2), `divisor_bound_top`.** It is proved for any hole time `T ≥ 0`; `row_pair` uses this generality.
- **Phase estimate.** Instead of open strips and their finite sums, the Lean proof uses a closed additive source:
  points of `X_s` with phase at most `s a / k` for `s ≤ k`, together with `X_{k+1}`.
- **Middle layer (`lem:up-middle`).** `X + X + X` has all lifts because `X + X ⊆ Y`, `X ⊆ E` and `E + Y` has all lifts;
  the second application of Kneser's theorem in the paper is not needed. The bound for `β` applies the divisor bound to
  the closed monoid `X₀ ∪ {(0,0)}`, without `lem:borel-approx`.
- No gap was found in the paper. Reviews V38–V42 also report none.

## Size

| | Before | After |
|---|---|---|
| Lean modules | 747 | 129 (plus the root `Erdos361.lean`) |
| Lean lines | about 307,700 | 31,668 |

Relative to the published version, `Erdos361/`: 16,533 lines added (16,137 in `Paper/`), 292,591 removed.
Removed: `Layered/{Window,Assembly,Exits,Below,Low,Reduction}`, most of `Layered/Upper`, `Critical` except one file,
`PrimeFive`, the W0 corner certificates, and modules the theorem did not use. After each removal the full build passed.
