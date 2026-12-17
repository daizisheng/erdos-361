# Progress: Lean proof following the paper (E361_Unified)

Updated 2026-12-17 16:10 (Beijing). **Finished.** The main theorem is proved with both assertions, and so are its corollaries
and every other result stated in §1 and §3.

`Erdos361.Paper.thm_main : MainTheorem` (`Paper/Sharp.lean`, statement in `Paper/SharpStatement.lean`) is `thm:main` in full:
`F_c(n) = n Γ_n(c) + o(n)` for every `c > 0`, and `F_c(n) ≥ n Γ_n(c) - 2` for all `c > 0`, `n ≥ 1`.

`Erdos361.Final.erdos361_unconditional` (`Erdos361/Main.lean`), the first assertion, is proved through
`Erdos361.Paper.erdos361_paper`, that is `erdos361_of_paper` with every input supplied. No hypothesis remains.
`Erdos361/Model/Final/Statement.lean` is unchanged.

`Erdos361/Paper/Index.lean` states the results in the order and with the numbers of the paper. `import Erdos361` makes everything available.

- **Last full build:** 2026-12-17 16:05, from an empty build directory, successful (7993 jobs, 3 min 16 s;
  the old route took about 8.5 min).
- **Axioms:** 3 (`propext`, `Classical.choice`, `Quot.sound`). Before: the same 3 plus 722 from `native_decide`.
  The gate in `Axioms/Check.lean` rejects everything else; it is applied to the main theorem, `thm:abelian`, the lower bounds and the corollaries.
  `leanchecker`, run on each of the 137 modules separately, reports no error; the root file `Erdos361.lean` only imports other modules and declares nothing.
  (`leanchecker Erdos361` selects all modules at once and crashes with exit code 139, without reporting an error in a proof.)
- **Open inputs:** none.

## Paper to Lean

Numbers and labels are those of the English paper of 17 December 2026 (102 pages); the labels do not change when the paper is renumbered. `Paper/Index.lean` also gives the titles and covers every numbered result; this table lists the main ones.
§ numbers in the comments of the other Lean files are those of `E361_Unified.md`, not of the paper.
Names are in `Erdos361.Paper` unless given in full. `proved-new`: written for this paper.
`proved-by-old`: an existing proof of the same statement, kept, with no certificates; the argument may differ in detail.

| No. | Paper result | Lean | Status |
|---|---|---|---|
| 1.1 | `thm:main`, both assertions | `thm_main` | proved-new |
| 1.1 | `thm:main`, asymptotic formula | `Erdos361.Final.erdos361_unconditional`, `erdos361_paper`, `erdos361_of_paper` | proved-new |
| 1.1, 3.9 | `thm:main`, uniform bound; `prop:sharp-lower` (App. C) | `sharp_lower`; primes: `Sharp.prime_case`, ray and bands: `Sharp.envelope_loss` (`Sharp.bandVal_lt_stair`, `Sharp.bands_direct`, `Sharp.bands_ten`) | proved-new |
| Eq. (1.2) | `eq:main-term` as displayed | `finalMainTerm_eq`, `mPrime_eq` | proved-new |
| 1.2 | `cor:three-quarters` | `three_quarters_not_four`, `three_quarters_four` | proved-new |
| 1.3 | `cor:period` (i), (ii), (iii) | `period_i`, `period_ii`, `period_iii`; `eq:period-equiv`: `mPrime_le_iff` | proved-new |
| 1.4 | `rem:periods` | `period_quarter`, `period_three_tenths` | proved-new |
| Table 1 | `tab:period-420` | `three_tenths_value`, `three_tenths_count` | proved-new |
| 3.1, 3.2 | `lem:Pm-monotone`, `lem:Pm-reflect` | `stair_anti` (strict at the nodes: `stair_succ_lt`), `stair_reflect` | proved-new |
| 3.6 | `lem:finite-selection` | `finite_selection` | proved-new |
| 3.8 | `prop:basic-lower` | `basic_lower`, `basic_lower_F` | proved-new |
| A.1 | `prop:reverse-rounding` | `reverse_rounding` | proved-new |
| 3.8 | `prop:basic-lower` (asymptotic form) | `Erdos361.Unified.candidateLowerBound` | proved-by-old |
| 4.1 | `prop:dedup-refl` | `Erdos361.Unified.distinctSumBridge`, `reflectionBridge`, `largeCutoffBridge` | proved-by-old |
| 4.5 | `prop:bridge` (App. A) | `Erdos361.Closure.boundedModelBridge` (modulus at most `Q₀(ε)`); without the bound on the modulus: `discreteModelBridge` | proved-by-old, bound added |
| 3.3 | `prop:S-formula` | `S_formula_low`, `S_formula_rows`; upper half at the corners: `Window.corners_envelope` | proved-new |
| 3.5 | `cor:S-middle` | `S_middle` | proved-new |
| 3.7 | `lem:S-lower-bounds` | `Num.W_ge_line`, `Num.W_ge_band`, `Num.W_ge_const` (a); `Num.W_upper` (b); `Num.W_three` (c) | proved-new |
| 5.3 | `lem:mixed-growth` | `CoreJia.MultiSourceGrowth.repeated_increment`, `mixed_repeated_increment` | proved-by-old |
| 5.4 | `lem:deficit-bound` | `vacancy_phi`, from `CoreJia.Deficit.deficit_le_sum` | proved-new |
| 5.6, 8.2 | `lem:deficit-subadd`, `lem:pre-deficits` | `row_beta_mono`, `row_beta_add`, `row_beta_le`, `row_beta_reflect` | proved-new |
| 5.7 | `prop:divisor-bound` | `divisor_bound_top`, `divisor_bound_mem`, `divisor_bound`, from `joint_divisor` | proved-new |
| 5.9 | `lem:half-density-ray` | `CoreJia.DenseConductor.ray_of_strict_half_density` | proved-new |
| 2.6 | `prop:relative-divisor` | `safe_divisor`, from `joint_divisor`; `labels_top_of_failure` | proved-new |
| 2.5 | `lem:complementary-transfer` | `CoreJiaR7Counted.exact_S`, `row_v_top`, `row_l0`, `row_transfer` | proved-new from old layer lemmas |
| 6.1 | `lem:win-slices` | `Window.Win`, `Window.win_of_model`, `Window.Win.Z1` … `Window.Win.Z4` | proved-new |
| 6.2 | `lem:win-center` | `Window.center_bound` (windows), `center_bound` (general) | proved-new |
| 6.3 | `lem:win-avg` | `Window.Win.z2` | proved-new |
| B.2 | `lem:win-low` | `Window.low_corners`, `Window.single_band` | proved-new |
| 6.4 | `prop:win-corners` (App. B) | `Window.corners`; rows in `Many`, `FrontTwo`, `FrontThree`, `BackTwo`, `BackThree`, `SixThree`, `SixFour` | proved-new |
| 2.1, 2.2 | `thm:window`, `cor:trivial-group` (upper bound) | `Window.win_bound`, `Window.w0` | proved-new |
| 7.2 | `lem:rel-window` | `Scalar.WPair.window`, `Scalar.Src.clocked` | proved-new |
| 2.4 | `thm:scalar-relative` | `scalarRelative` | proved-new |
| 8.3 | `lem:pre-short` | `row_short` | proved-new |
| 8.4 | `lem:pre-pair` | `row_pair` | proved-new |
| 8.5–8.10 | `lem:pre-decomp` … `lem:pre-sums` | `two_prefix_split`, `Rows.gap_slope`, `two_prefix_core`, `two_prefix_dense` | proved-new |
| 9.1 | `lem:up-dense` | `upperCount_dense_large` | proved-new |
| 9.3 | `lem:up-phase` | `row_phase` (k > 0); `Index.lem_up_phase` (k ≥ 0, as stated) | proved-new |
| 9.4 | `lem:up-sparse` | `upperCount_sparse` | proved-new |
| 9.5 | `lem:up-R` | `row_center`, `row_center'`, `row_center_self` | proved-new |
| 9.6 | `lem:up-short` | `upperCount_dense_small` | proved-new |
| 2.8 | `prop:upper-large-prime` | `upperKernel` | proved-new |
| 9.7 | `lem:up-checks` (d) | `upLow_of_env` (`B ≥ B₀`), `UpLow.c1` … `UpLow.c9` | proved-new |
| 9.7 | `lem:up-checks` (e) | `envelope_upper_window` | proved-new |
| 10.1 | `lem:up-fullfibre` | `Shortcut.W8UP.pair_le`, `Shortcut.W8UP.triple_le`, `UpLow.pi_lt` | proved-by-old |
| 10.2 | `lem:up-coprime3` | `relSup_coprime_three`; order 2: `two_kernel`, the claim: `low_claim` | proved-new |
| 10.3 | `lem:up-order3` | `order_three` | proved-new |
| 10.4 | `prop:up-relative6` | `relSup_six`; one step: `three_kernel` | proved-new |
| 10.5 | `lem:up-middle` | `upper_middle`; one triple: `Nested.triple_le`, grouping: `nested_layers` | proved-new |
| 2.9 | `thm:upper-window` | `upperOrdinary_of_kernel`, `upperRelative_of_kernel`; `upperOrdinary`, `upperRelative` | proved-new |
| 4.2 | `lem:abelian-elementary` (ii) | `exists_avoiding`, `exists_hom_neg_one` | proved-new |
| 4.4 | `prop:model-lower` | `budget_le_ordinarySup` | proved-new |
| 1.6 | `thm:abelian` | `ordinarySup_eq_budget` | proved-new |
| 10.6 | `cor:up-relative` | `Index.cor_up_relative` | proved-new |
| 11.3 | `lem:sm-setup` | `rows_of_failure`, `lowRowsOfFailure` | proved-new |
| 11.4 | `lem:sm-L` | `row_word` | proved-new |
| 11.5 | `lem:sm-marked` | `marked_transfer`, `row_transfer` | proved-new |
| 11.7 | `lem:sm-short-reflection` | `row_short_low` | proved-new |
| 11.8 | `lem:sm-bottom` | `lowCount_bottom` | proved-new |
| 11.9, 11.10 | `lem:sm-half-target`, `lem:sm-doubling` | `half_target`, `envelope_double`, `stair_double`, `stair_reflect` | proved-new |
| 11.11 | `prop:sm-order-two` | `lowKernelTwo` | proved-new |
| 11.12 | `prop:sm-order-three` | `lowKernelThree` (`lowCount_three`) | proved-new |
| 12.1 | `prop:lg-dense-middle` | `lowCount_mid_dense` | proved-new |
| 12.4 | `prop:lg-dense-long` | `lowCount_long_dense` | proved-new |
| 12.6 | `prop:lg-sparse-middle` | `lowCount_mid_sparse` | proved-new |
| 12.7 | `prop:lg-sparse-long` | `lowCount_long_sparse` | proved-new |
| 12.8 | `cor:lg-done` | `lowKernelLarge` | proved-new |
| 13.1, 13.3 | `prop:fs-dense`, `prop:fs-sparse` | `lowCount_five_seven_dense`, `lowCount_five_seven_sparse`, `lowKernelFiveSeven` | proved-new |
| 2.10 | `thm:small-cutoff` | `lowRelative_of_kernels`, `lowRelative` | proved-new |

**Not formalized:** the consistency check (C2) of `lem:sm-checks`, which no proof uses.
Auxiliary lemmas missing from the table are stated in `Paper/Index.lean`, or are listed at its end with the reason why they have no statement of their own.

## Differences from the text

The shortened derivations of the paper (joint divisor bound, deficit bound for the half-density ray, late scalar safe points,
two-prefix estimate by suprema of affine functions, short-interval claim, order 5 and 7 scalar cases, interval staircases and
their direct count, window corner of row 5) are the ones proved here. What differs:

- **Corners (`prop:win-corners`, Appendix B).** In Appendices B.1–B.4 (the tabulated low corners, the reduction, rows 1–3,
  and rows 4–6 with two windows) the Lean proofs follow the certificates of the text (`anc/corner_certificates.json`):
  the same ranges of `a`, the same case splits, and on each range the rows of the certificate, whose weights `linarith`
  finds. A row (Z4) is `Window.Win.Z4`. The same holds for row 5 with three windows and `51 ≤ a ≤ 105/2`. For the other
  cases of B.5–B.6 (rows 4–6 with three windows, row 6 with four) the linear combinations were found by linear
  programming over the window facts instead of copying the displayed derivations, and the ranges of `a` are split
  differently.
- **Divisor bound (`prop:divisor-bound`), `divisor_bound_top`.** It comes from `joint_divisor`, the joint argument of the paper, which is proved for any hole time `T ≥ 0`; `row_pair` uses this generality.
- **Phase bound (`lem:up-phase`).** Instead of open strips and their finite sums, the Lean proof uses a closed additive source:
  points of `X_s` with phase at most `s a / k` for `s ≤ k`, together with `X_{k+1}`.
- **Middle layer (`lem:up-middle`).** `X + X + X` has all lifts because `X + X ⊆ Y`, `X ⊆ E` and `E + Y` has all lifts;
  the second application of Kneser's theorem in the paper is not needed. The bound for `β` applies the divisor bound to
  the closed monoid `X₀ ∪ {(0,0)}`, without `lem:borel-approx`.
- **`prop:basic-lower`, second assertion.** The constant 7 is deduced from `sharp_lower`, not from the first assertion.
- **`cor:period` (iii).** Stated as weak convergence, in the space of probability measures on the line, of the law of
  `F_c(n)/n` for `n` uniform on `{1, …, N+1}`.
- **`prop:reverse-rounding`.** The hypotheses `d ≤ 1/2` and `ρ < 1` are not needed for the inequality. The sentence "in particular" follows from `ordinarySup_eq_budget`.
- No gap was found in the paper. Reviews V38–V42 also report none.

## Size

| | Before | After |
|---|---|---|
| Lean modules | 747 | 137 (plus the root `Erdos361.lean`) |
| Lean lines | about 307,700 | 34,906 |

Relative to the published version, `Erdos361/`: 20,690 lines added (20,015 in `Paper/`), 293,605 removed.
Removed: `Layered/{Window,Assembly,Exits,Below,Low,Reduction}`, most of `Layered/Upper`, `Critical` except one file,
`PrimeFive`, the W0 corner certificates, and modules the theorem did not use. After each removal the full build passed.
