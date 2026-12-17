# Proof audit: Effective Subspace and Uniform Effective Roth Theorems

Numbers refer to the compiled paper. Lean names are in the namespace `EffectiveSubspaceAndRoth` inside `Lean/EffectiveSubspaceAndRoth.lean`.

- **[L]** Checked in [Lean](../../Lean/) (Lean 4.36.0, Mathlib v4.36.0), with dependencies only on `propext`, `Classical.choice`, and `Quot.sound`.
- **[C]** Cited external result (OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, December 11, 2026, Theorem A).
- **[W]** Written in the paper only.

## Claims

| Claim | Status | Lean | Notes on fidelity |
| --- | --- | --- | --- |
| Theorem 2.1 (Quotient distance lower bound) | [L] | `quotient_distance_lower_bound` | Full statement for a real normed space. |
| Theorem 2.2 (Turning price $\lVert \varphi \rVert > R/2$) | [L] / [W] | `turning_price_lower_bound` | Operator-norm inequality is [L]; dual-lattice transference via Minkowski's second theorem is [W]. |
| Lemma 2.3 (Product formula for exterior turns) | [W] | | Written proof only. |
| Proposition 2.4 (2D unimodular area identity) | [L] | `unimodular_2d_area_identity` | Full Lagrange identity. |
| Lemma 3.1 (Initial height bound) | [W] | | Written proof only. |
| OpenAI Theorem A (Effective truncated Vojta) | [C] | `EffectiveTruncatedVojtaModel` | External input passed as an explicit typed hypothesis structure. |
| Lemma 3.2 (Bounded velocity after conditioning) | [W] | | Written proof only; feeds into `pos_rank_vojta_bound` in `EffectiveTruncatedVojtaModel`. |
| Theorem 3.3 (Relative Gap Theorem) | [L] | `relative_gap_theorem` | Full strong Noetherian dimension descent over `EffectiveTruncatedVojtaModel`. |
| Lemma 4.1 (Clipping preserves product bound) | [L] | `clipped_prod_le` | Full statement. |
| Lemma 4.2 (Base-$p$ scaling and clock height) | [L] | `exists_base_scale`, `scale_log_height_bound` | Full statements. |
| Covolume and Hadamard bounds (§4) | [L] | `scaling_covolume_lower_bound`, `hadamard_last_minimum` | Full quantitative inequalities. |
| Lemma 4.3 (Telescoping pigeonhole gap) | [L] | `pigeonhole_gap_extraction` | Full statement. |
| Theorem 1.1 (Effective Multi-Place Subspace Theorem) | [L] / [W] | `effective_subspace_theorem` | Reduction from gap bound to size-or-correspondence dichotomy is [L]; assembling `N = 0`, `L ≤ C₁ log X`, and the gap from Stage 2 lemmas is [W]. |
| Roth product, coordinate, and line-height lemmas (§5) | [L] | `roth_forms_product`, `roth_coord_le_sq`, `primitive_line_height_ge_log_q` | Full statements (with universal bound $\lvert \xi \rvert \le e^{d h(\xi)}$). |
| Theorem 1.2 (Effective Uniform Roth Theorem) | [L] / [W] | `effective_uniform_roth`, `effective_roth_denominator_bound` | Full deduction from `effective_subspace_theorem` (invoking `roth_coord_le_sq`, `roth_forms_product`, and `primitive_line_height_ge_log_q`); multi-place $n=2$ remark is [W]. |

## Differences in form

- `EffectiveTruncatedVojtaModel` packages OpenAI's Theorem A together with the model-side bounds (Lemmas 2.3, 3.1, and 3.2, and the zero-rank root-height dichotomy) as explicit typed fields, never as `axiom`s.
- In `effective_subspace_theorem`, the Stage 2 outputs (`inst.N = 0`, `inst.L ≤ C₁ * Real.log X`, and `X ^ (τ / (4 * n ^ 2)) ≤ inst.R`) are passed as hypotheses rather than constructed from an adelic lattice in Lean; Stage 2's individual quantitative lemmas are each verified separately.
- In `effective_uniform_roth`, the implication from the 2D linear-form product inequality `|p - ξ q| * |q| ≤ X ^ (-(τ / 2))` to the dyadic gap bound `X ^ ((τ / 2) / (4 * 2 ^ 2)) ≤ inst.R` is passed as an explicit hypothesis; the reduction from `|ξ - p / q| ≤ q ^ (-(2 + τ))` and `|ξ| ≤ exp(d * h_ξ)` to that product inequality is proved in Lean.
