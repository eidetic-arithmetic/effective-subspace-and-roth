# Effective Subspace and Uniform Effective Roth Theorems from Effective Truncated Vojta

A self-contained paper and Lean 4.36.0 formalization deriving an effective multi-place Subspace Theorem with moving algebraic linear forms of bounded degree and an effective uniform Roth theorem with polynomial dependence on multiplicative height, assuming OpenAI's effective truncated Vojta inequality (December 11, 2026, Theorem A).

Jason Gray. Assisted by OpenAI Astra and Anthropic Claude.

[Read the paper (PDF)](papers/effective-subspace-and-roth/Effective-Subspace-and-Roth.pdf) · [LaTeX source](papers/effective-subspace-and-roth/Effective-Subspace-and-Roth.tex) · [Proof audit](papers/effective-subspace-and-roth/PROOF-AUDIT.md)

## The results

Fix an integer $n \ge 2$, a degree bound $d \ge 1$, a finite set of rational places $S \ni \infty$, and a rational $\tau > 0$. At each $v \in S$, let $L_{v,1}, \dots, L_{v,n}$ be $n$ linearly independent linear forms with algebraic coefficients in $\mathbb{Q}_v$ of collective degree at most $d$ over $\mathbb{Q}$, and let $H \ge 0$ be the absolute projective logarithmic height of the tuple of all coefficients together with $1$.

- **Theorem 1.1 (Effective Multi-Place Subspace Theorem with Moving Equations).** Assuming OpenAI's effective truncated Vojta inequality (Theorem A), there exist an effective constant $C = C(n, d, S, \tau) > 0$ and finitely many effective locally closed algebraic correspondences over the coefficient parameter space, with finite fibres of proper rational subspaces of $\mathbb{Q}^n$, such that every $x \in \mathbb{Z}^n \setminus \{0\}$ with $X = \max(2, \lVert x \rVert_\infty)$ satisfying
  $$\prod_{v \in S} \prod_{i=1}^n \lvert L_{v,i}(x) \rvert_v \le X^{-\tau}$$
  obeys either $\log X \le C(1 + H)$ or $x \in E$ for a proper rational subspace $E \subsetneq \mathbb{Q}^n$ in the fibre of one of these correspondences with Plücker height $h(E) \le C(1 + H)$.
- **Theorem 1.2 (Effective Uniform Roth Theorem).** Specializing Theorem 1.1 to $n = 2$ and $S = \{\infty\}$ yields an effective constant $C_{d,\tau} > 0$ such that for every real algebraic irrational $\xi$ of degree at most $d$ with absolute logarithmic height $h(\xi) \ge 0$ and every coprime pair $(p, q)$ with $q \ge 1$,
  $$\left\lvert \xi - \frac{p}{q} \right\rvert \le q^{-2-\tau} \quad\Longrightarrow\quad \log q \le C_{d,\tau}\big(1 + h(\xi)\big).$$

The mechanism promotes the dyadic and $p$-adic approximation scales to rational torus coordinates alongside the coefficient parameters and the Grassmannian of short subspaces: turning a short $k$-plane across a successive-minima gap $R = \lambda_{k+1}/\lambda_k$ forces a lower bound on $h_{K_Y + D}$, while the $(S \cup \{2\})$-unit scale coordinates contribute zero truncated prime-support count outside $S' = S \cup \{2\}$. Strong Noetherian dimension descent terminates in finitely many finite-fibre correspondences independent of the scales.

## Formalization status

| Paper result | Status | Lean declarations |
| --- | --- | --- |
| Theorem 2.1 — quotient distance lower bound | Lean | `quotient_distance_lower_bound` |
| Theorem 2.2 — turning price $\lVert \varphi \rVert > R/2$ and dual-lattice transference | Lean / Paper | `turning_price_lower_bound`, `dual_functional_norm_bound`, `dual_basis_orthogonality`, `dual_column_norm_le_cofactor`, `quotient_distance_transference`, `dual_basis_transference_bound` (Minkowski's second theorem on paper) |
| Lemma 2.3 — exterior product formula | Lean / Paper | `exterior_product_formula_lower_bound` (dual-basis existence on paper) |
| Proposition 2.4 — 2D unimodular area identity | Lean | `unimodular_2d_area_identity` |
| Eq. (3.5) / §3.2 — splitting-field conjugate-place root-matrix matching | Lean | `splitting_roots_map_multiset`, `conjugate_place_root_matrix_matching`, `conjugate_complex_place_root_matching` |
| Lemma 3.1 — $S' = S \cup \{2\}$ clock integrality ($N_{S'} = 0$) and place-by-place initial height | Lean / Paper | `prime_power_clock_padicValRat_zero`, `dyadic_clock_padicValRat_zero`, `s_prime_clock_prime_support_zero`, `product_formula_abs_log_sum`, `initial_height_place_bound` |
| Eq. (3.9) — log-canonical turning assembly | Lean / Paper | `log_canonical_turning_lower_bound` (model bounds and bounded velocity on paper) |
| Lemmas 4.1–4.3 & §4 — clipping, scaling, covolume, Hadamard, pigeonhole, threshold, and assembled Stage 2 chain | Lean | `clipped_prod_le`, `exists_base_scale`, `scale_log_height_bound`, `scaling_covolume_lower_bound`, `hadamard_last_minimum`, `pigeonhole_gap_extraction`, `gap_threshold_ge_rpow`, `stage2_gap_from_product_inequality` |
| Theorem 3.4 — Relative Gap Theorem ($r = 0$ Cauchy & finite-fibre cardinality, dimension descent) | Lean / Paper | `cauchy_root_bound`, `zero_rank_finite_fibre_card_bound`, `relative_gap_theorem` (over `EffectiveTruncatedVojtaModel`) |
| Theorem 1.1 — Effective Multi-Place Subspace Theorem | Lean / Paper | `effective_subspace_theorem` (adelic lattice construction on paper; Stage 2 chain verified) |
| Theorem 1.2 — Effective Uniform Roth Theorem | Lean / Paper | `roth_forms_product`, `roth_coord_le_sq`, `primitive_line_height_ge_log_q`, `effective_uniform_roth`, `effective_roth_denominator_bound` |

The formalization is built in Lean 4.36.0 with Mathlib v4.36.0. The [axiom audit](Lean/AXIOM-AUDIT.txt) covers 35 declarations, which depend only on `propext`, `Classical.choice`, and `Quot.sound`. OpenAI's Theorem A together with the algebraic-geometric constructions proved on paper in Sections 2–3 (Minkowski's second theorem for the dual basis, smooth projective resolution, spreading-out bounds, bounded velocity after conditioning, and projective elimination of $V_a^\circ$) enters Lean explicitly as fields of the typed structure `EffectiveTruncatedVojtaModel` (no custom axioms). See [PROOF-AUDIT.md](papers/effective-subspace-and-roth/PROOF-AUDIT.md) for the exact claim-by-claim fidelity breakdown.

## Reproduce

Install [elan](https://github.com/leanprover/elan). From the repository root, run:

```sh
bash scripts/verify.sh
```

This checks `SHA256SUMS`, fetches the Mathlib cache, builds the Lean library, runs `Audit.lean`, and compares the axiom output against `Lean/AXIOM-AUDIT.txt`. Set `VERIFY_LOG_DIR` to choose the log directory, or pass `--checks-only` to check the manifest without running Lean.

For the Lean build alone:

```sh
cd Lean
lake exe cache get
lake build
lake env lean Audit.lean
```

To build the manuscript:

```sh
cd papers/effective-subspace-and-roth
latexmk -pdf -halt-on-error Effective-Subspace-and-Roth.tex
```

## License

The Lean formalization and code are distributed under the [MIT License](LICENSE). The manuscript (PDF and LaTeX source) is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Part of the Eidetic Arithmetic release program.


## Dated continuation — December 27, 2026

- [Sharp quotient rounding and effective approximation estimates](research-drafts/sharp-quotient-rounding-2026-12-27/README.md): strengthened squared quotient bound, further transference and dyadic estimates, exact standalone finite rounding Lean modules and separate credited manuscript. Earlier public project preserved; external and geometric hypotheses remain explicit.
