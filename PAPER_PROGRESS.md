# Progress: Lean proof following the paper (E361_Unified)

Updated 2026-12-17 00:12 (Beijing). Work in progress.

**Now:** waiting for the last geometric rows (§7 centre/pair, §8 phase) and two numerical cases;
then the paper route is unconditional and `Main.lean` can be switched. In parallel: the corner
estimates of §5 (window lemma), which replace the ~64,000 lines of old W0 certificates.

`Main.lean` still uses the old route and is untouched.

| Paper | Lean (`Erdos361.Paper.*`) | Status |
|---|---|---|
| statements §§5–12, assembly | `Statements.lean`, `erdos361_of_paper` | proved (conditional) |
| §1–3, App. A (discrete inputs) | `Entry/`, `Model/` | proved-by-old (no certificates) |
| §4 vacancy (1), words (L), marked transfer, divisor bound | `Vacancy`, `Word`, `Transfer`, `SafeDivisor` | proved-new |
| §5 window lemma | `W0Closed.w0` | proved-by-old (certificates); new proof in progress in `Window/` |
| §6 trivial group | `scalarRelative` | proved-new (corner values of §5 from old certificates for now) |
| §7–8 numerics | `upperCount_dense_large`, `upperCount_sparse`, `upperCount_dense_small` | proved-new |
| §7–8 rows (centre, pair, phase) | `rowsOfFailure`, `upperRowsOfFailure` | open (in progress) |
| §9 | `upperOrdinary_of_kernel`, `upperRelative_of_kernel` | proved from `Layered/Upper/Top` (no certificates) |
| §10 induction, orders 2 and 3 | `lowRelative_of_kernels`, `lowKernelTwo_of_rows`, `lowCount_three` | proved-new (from the rows) |
| §11 | `lowCount_long_dense`, `lowCount_long_sparse`, `lowCount_mid_dense` | proved-new; `lowCount_mid_sparse` in progress |
| §12 | `lowCount_five_seven` | proved-new |

Reviews V38–V42 (zh/notes/heavy): 0 gaps in all five; only local wording remarks.

Axioms: `erdos361_of_paper` and all new modules use only `propext`, `Classical.choice`, `Quot.sound`.
Last full `lake build`: not yet run tonight (only module builds).
