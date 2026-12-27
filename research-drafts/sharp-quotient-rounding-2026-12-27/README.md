# Improved quotient rounding and effective approximation estimates

Jason Gray and Nick Etz · 27 December 2026 · Research-draft continuation.

[Revised 18-page paper](Effective-Subspace-and-Roth.pdf) · [TeX](Effective-Subspace-and-Roth.tex) · [Standalone rounding Lean](lean/OptimizedRoundingDistance.lean) · [Finite split induction](lean/CoreFiniteRounding.lean).

The original quotient-distance triangle estimate is strengthened to the squared inequality using independent two-point rounding, with the sum of actual squared short-vector lengths. The revised paper also optimizes the two-multiple constraints through a finite-dimensional computation, sharpens dual transference, retains the complete minima product, and gives a direct dyadic uniform Roth bound. The effective Subspace/Roth conclusion uses the cited effective truncated Vojta theorem under its stated hypotheses; the older Lean model expressly takes geometric inputs as hypotheses. These new Lean modules establish pure algebraic rounding bounds from stated quadratic expansions and lower bounds on all lifts, not the entire geometry or optimized finite minimization. The original 35-declaration public project and previous PDF remain unchanged.

Source pin Math main `528505190a3273b96715814a7986933d5d4a7eae`, revised source `64379dfce693d4bc62050b1316740c5449f64b9f` and PDF rebuilt `34dea9532eeb9bfc071e1dfd6cf92cd34691f4e8`. Exact historical revised source and PDF preserved under [source-original](source-original). New credit edition adds Nick Etz with Jason Gray to byline/metadata, original PDF byte prefix and all original extracted text verified unchanged. TeX credit-only addition affects no mathematical content. Lean source imported only Init/Std, no new kernel replay undertaken at publication. See source for actual hypotheses and scope. Run `lean lean/CoreFiniteRounding.lean` and `lean lean/OptimizedRoundingDistance.lean` under Lean 4.36.0.

| Artifact | Git blob |
| --- | --- |
| Original TeX | 145d002838829780f1c739d3dc38b4ff34b0fd28 |
| Original PDF | 3e572b7f180fadf3fe073f24dd5ad8a50e285f10 |
| Credited TeX | 27ceb43c63c0739996cb916b3419af8b25538124 |
| Credited PDF | 33f01d936cb42995b095ec871ffc408d6f5dbb28 |
| CoreFiniteRounding | 150e6812bb9e294ed1f2eb95c25fa794a096fee9 |
| OptimizedRoundingDistance | 48884c96842980d34f46a0fba1c6dafc3ee458ed |
