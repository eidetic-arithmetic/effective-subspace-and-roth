# Proof audit: Effective Subspace and Uniform Effective Roth Theorems

Numbers refer to the compiled paper. Lean names are in the namespace `EffectiveSubspaceAndRoth` inside `Lean/EffectiveSubspaceAndRoth.lean`.

- **[L]** Checked in [Lean](../../Lean/) (Lean 4.36.0, Mathlib v4.36.0), with dependencies only on `propext`, `Classical.choice`, and `Quot.sound`.
- **[C]** Cited external result (OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, December 11, 2026, Theorem A).
- **[W]** Written in the paper only.

## Claims

| Claim | Status | Lean | Notes on fidelity |
| --- | --- | --- | --- |
| Theorem 2.1 (Quotient distance lower bound) | [L] | `quotient_distance_lower_bound` | Full statement for a real normed space. |
| Theorem 2.2 (Turning price $\lVert \varphi \rVert > R/2$ & dual-lattice transference) | [L] / [W] | `turning_price_lower_bound`, `dual_functional_norm_bound`, `dual_basis_orthogonality`, `dual_column_norm_le_cofactor`, `quotient_distance_transference`, `dual_basis_transference_bound` | Operator-norm inequality, concrete inverse-transpose dual-basis biorthogonality, adjugate/cofactor dual-column norm bound, quotient-distance transference, and scaled dual-basis transference are [L]; Minkowski's second theorem supplying the normalized matrix determinant lower bound is [W]. |
| Lemma 2.3 (Product formula for exterior turns over all places of $K$) | [L] / [W] | `exterior_product_formula_lower_bound` | Weighted place-partition product-formula inequality is [L]; exterior dual-basis existence and local metric extensions at all places of $K$ are [W]. |
| Proposition 2.4 (2D unimodular area identity) | [L] | `unimodular_2d_area_identity` | Full Lagrange identity. |
| Lemma 3.1 (Initial height bound & $S' = S \cup \{2\}$ clock integrality) | [L] / [W] | `prime_power_clock_padicValRat_zero`, `dyadic_clock_padicValRat_zero`, `s_prime_clock_prime_support_zero`, `product_formula_abs_log_sum`, `initial_height_place_bound` | Exact $p$-adic valuation vanishing for $S' = S \cup \{2\}$ prime-power clocks ($N_{S'} = 0$), product-formula $L^1$-to-$\log^+$ identity, and place-by-place initial height assembly are [L]; local operator-norm bounds on $A^{(v)}$ and cleared integral Plücker vector construction are [W]. |
| OpenAI Theorem A (Effective truncated Vojta) | [C] | `EffectiveTruncatedVojtaModel` | External input passed as an explicit typed hypothesis structure. |
| Eq. (3.5) / §3.2 (Splitting-field conjugate-place root-matrix matching) | [L] | `splitting_roots_map_multiset`, `conjugate_place_root_matrix_matching`, `conjugate_complex_place_root_matching` | Full unconditional statements: any field homomorphism $\iota : K \to+* L$ (including any archimedean embedding $\iota_w : K \to+* \mathbb{C}$) transports the root multiset bijectively and gives a unique invertible root-selection matrix matching $A^{(v)}$ at every conjugate place $w \mid v$. |
| Lemma 3.2 (Model height and truncated counting bounds) | [W] | | Written proof via Weil-height functoriality and spreading out over $\mathbb{Z}[1/M_Y]$; feeds into `EffectiveTruncatedVojtaModel`. |
| Lemma 3.3 (Bounded velocity after conditioning at all places of $K$) | [W] | | Written proof using Eq. (3.5) root-matrix matching (now [L]) and differential calculus on the resolved model $Y$; feeds into `EffectiveTruncatedVojtaModel`. |
| Eq. (3.9) (Log-canonical turning lower bound) | [L] / [W] | `log_canonical_turning_lower_bound` | Algebraic assembly from Lemma 2.3 and bounded velocity is [L]; Arakelov height identity is [W]. |
| Theorem 3.4 (Relative Gap Theorem) | [L] / [W] | `cauchy_root_bound`, `zero_rank_finite_fibre_card_bound`, `relative_gap_theorem` | Cauchy polynomial root bound, concrete $r = 0$ Cartesian finite-fibre cardinality bound $\le \prod_\beta e_\beta$, and strong Noetherian dimension descent over `EffectiveTruncatedVojtaModel` are [L]; smooth resolution and projective elimination of $V_a^\circ$ are [W]. |
| Lemma 4.1 (Clipping preserves product bound) | [L] | `clipped_prod_le` | Full statement. |
| Lemma 4.2 (Base-$p$ scaling and clock height) | [L] | `exists_base_scale`, `scale_log_height_bound` | Full statements. |
| Covolume and Hadamard bounds (§4) | [L] | `scaling_covolume_lower_bound`, `hadamard_last_minimum` | Full quantitative inequalities. |
| Lemma 4.3 & assembled Stage 2 chain | [L] | `pigeonhole_gap_extraction`, `gap_threshold_ge_rpow`, `stage2_gap_from_product_inequality` | Full statements wiring clipping, base-$p$ scaling, clock height, covolume, Hadamard, telescoping pigeonhole, and the threshold bound $(X^{\tau/(2n)}/\sqrt{n})^{1/(n-1)} \ge X^{\tau/(4n^2)}$ in Lean. |
| Theorem 1.1 (Effective Multi-Place Subspace Theorem) | [L] / [W] | `effective_subspace_theorem` | Reduction from gap bound to size-or-correspondence dichotomy is [L]; assembling `N = 0`, `L ≤ C₁ log X`, and the gap from Stage 2 lemmas is [W]. |
| Roth product, coordinate, and line-height lemmas (§5) | [L] | `roth_forms_product`, `roth_coord_le_sq`, `primitive_line_height_ge_log_q` | Full statements (with universal bound $\lvert \xi \rvert \le e^{d h(\xi)}$). |
| Theorem 1.2 (Effective Uniform Roth Theorem) | [L] / [W] | `effective_uniform_roth`, `effective_roth_denominator_bound` | Full deduction from `effective_subspace_theorem` (invoking `roth_coord_le_sq`, `roth_forms_product`, and `primitive_line_height_ge_log_q`); multi-place $n=2$ remark is [W]. |

## Differences in form

- `EffectiveTruncatedVojtaModel` packages OpenAI's Theorem A together with the model-side bounds (Lemmas 2.3, 3.1, 3.2, and 3.3, and the zero-rank root-height dichotomy) as explicit typed fields, never as `axiom`s.
- In `effective_subspace_theorem`, the Stage 2 outputs (`inst.N = 0`, `inst.L ≤ C₁ * Real.log X`, and `X ^ (τ / (4 * n ^ 2)) ≤ inst.R`) are passed as hypotheses rather than constructed from an adelic lattice in Lean; Stage 2's individual quantitative lemmas are each verified separately.
- In `effective_uniform_roth`, the implication from the 2D linear-form product inequality `|p - ξ q| * |q| ≤ X ^ (-(τ / 2))` to the dyadic gap bound `X ^ ((τ / 2) / (4 * 2 ^ 2)) ≤ inst.R` is passed as an explicit hypothesis; the reduction from `|ξ - p / q| ≤ q ^ (-(2 + τ))` and `|ξ| ≤ exp(d * h_ξ)` to that product inequality is proved in Lean.
