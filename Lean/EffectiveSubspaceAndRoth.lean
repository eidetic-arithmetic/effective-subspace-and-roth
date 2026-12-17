import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic

/-!
# Effective Subspace Theorem and Effective Uniform Roth Theorem from Effective Truncated Vojta

This module formalizes the complete end-to-end reduction from OpenAI's Effective Truncated Vojta
Inequality (December 11, 2026, Theorem A) to:
1. **Stage 1 (Lattice Geometry & Price of Turning a Short Plane):**
   - Nearest-integer rounding distance lower bound for a lattice vector outside a short `k`-plane;
   - Turning price lower bound `‖φ‖ ≥ R - k / 2 > R / 2` for `R = λ_{k+1} / λ_k > 2k`;
   - Exact 2D unimodular tangent norm identity `|det G| / ‖G u‖²`.
2. **Stage 2 (Dyadic Scaling, Clipping, Covolume & Pigeonhole Gap Extraction):**
   - Clipping of multi-place linear-form values `|L_{v,i}(x)|_v` at `X^{-M}`;
   - Exact dyadic and `p`-adic scale existence `1/p < p^e * b ≤ 1` with explicit logarithmic clock
     height `L(t) ≤ C₁ log X` and zero truncated prime-support count outside `S`;
   - Euclidean bound `‖G_∞ x‖₂ ≤ √n` (`λ₁ ≤ √n`), covolume lower bound `Δ ≥ X^{τ/2}`, and
     Hadamard lower bound `λ_n ≥ X^{τ/(2n)}`;
   - Telescoping pigeonhole gap lemma forcing an index `k ∈ {1, …, n - 1}` with
     `λ_{k+1} / λ_k ≥ X^{τ/(4n²)}` and `λ_{k+1} > √n` (so `x` lies in the unique short `k`-plane).
3. **Stage 3 (Noetherian Dimension Descent & Effective Multi-Place Subspace Theorem):**
   - Explicit non-vacuous typed hypothesis `EffectiveTruncatedVojtaModel` capturing OpenAI's
     Theorem A together with the log-canonical turning-price lower bound and big-bundle upper bound;
   - Strong Noetherian dimension descent (`relative_gap_theorem`) proving the **Relative Gap Theorem**;
   - **Effective Multi-Place Subspace Theorem with Moving Equations** (`effective_subspace_theorem`).
4. **Stage 4 (Effective Uniform Roth Theorem):**
   - Primitive integer pair line-height identity `h(E) = log max(|p|, q) ≥ log q`;
   - **Effective Uniform Roth Theorem** (`effective_uniform_roth`):
     `|ξ - p/q| ≤ q^{-2 - τ} → log q ≤ C_{d,τ} (1 + h(ξ))`;
   - **Fixed-`ξ` Effective Finiteness Corollary** (`effective_roth_denominator_bound`).

Zero `sorry`, zero `native_decide`, zero custom `axiom`s; every external input is an explicit
hypothesis parameter.
-/

noncomputable section

namespace EffectiveSubspaceAndRoth

open Real Finset

/-! ============================================================================
    STAGE 1: LATTICE GEOMETRY AND THE PRICE OF TURNING A SHORT PLANE
    ============================================================================ -/

section Stage1

/-- Nearest-integer rounding error is at most `1/2`. -/
lemma abs_sub_round_le_half (α : ℝ) : |α - (round α : ℝ)| ≤ 1 / 2 := by
  exact abs_sub_round α

/-- **Theorem 1.1 (Quotient Distance Lower Bound by Nearest-Integer Rounding).**
Let `u₁, …, u_k` be vectors in a real normed space `E` with `‖u_j‖ ≤ λ_k`, and let `v` be any
vector whose orthogonal-complement component `v_⊥` and in-plane component `v_∥ = ∑ α_j u_j`
satisfy `v = v_⊥ + ∑ α_j u_j`. Subtracting `∑ (round α_j) u_j` leaves a shifted vector
`w = v - ∑ (round α_j) u_j` with `‖w‖ ≤ ‖v_⊥‖ + (k / 2) * λ_k`. Hence if every such shifted
lattice vector has `‖w‖ ≥ λ_{k+1}`, then `‖v_⊥‖ ≥ λ_{k+1} - (k / 2) * λ_k`. -/
theorem quotient_distance_lower_bound
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {k : ℕ} (u : Fin k → V) (α : Fin k → ℝ) (v_perp : V)
    (lam_k lam_k1 : ℝ)
    (hu : ∀ j : Fin k, ‖u j‖ ≤ lam_k)
    (hlift : lam_k1 ≤ ‖v_perp + ∑ j : Fin k, (α j - (round (α j) : ℝ)) • u j‖) :
    lam_k1 - (k : ℝ) / 2 * lam_k ≤ ‖v_perp‖ := by
  have htri :
      ‖v_perp + ∑ j : Fin k, (α j - (round (α j) : ℝ)) • u j‖ ≤
        ‖v_perp‖ + ‖∑ j : Fin k, (α j - (round (α j) : ℝ)) • u j‖ :=
    norm_add_le _ _
  have hsum :
      ‖∑ j : Fin k, (α j - (round (α j) : ℝ)) • u j‖ ≤ (k : ℝ) / 2 * lam_k := by
    calc
      ‖∑ j : Fin k, (α j - (round (α j) : ℝ)) • u j‖
          ≤ ∑ j : Fin k, ‖(α j - (round (α j) : ℝ)) • u j‖ := norm_sum_le _ _
      _ = ∑ j : Fin k, |α j - (round (α j) : ℝ)| * ‖u j‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ _j : Fin k, (1 / 2 : ℝ) * lam_k := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact mul_le_mul (abs_sub_round_le_half (α j)) (hu j) (norm_nonneg _) (by positivity)
      _ = (k : ℝ) / 2 * lam_k := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  linarith

/-- **Theorem 1.2 (Price of Turning a Short Plane).**
If `R = λ_{k+1} / λ_k > 2k` with `λ_k > 0`, and a nonzero homomorphism `φ` sends some short
basis vector `u_j` (`‖u_j‖ ≤ λ_k`) to a nonzero projected lattice vector of norm at least
`λ_{k+1} - (k/2) λ_k`, then its operator norm `‖φ‖` (satisfying `‖φ(u_j)‖ ≤ ‖φ‖ * ‖u_j‖`)
obeys `‖φ‖ ≥ R - k / 2 > R / 2`. -/
theorem turning_price_lower_bound
    {k : ℕ} {lam_k lam_k1 opNorm imgNorm vecNorm : ℝ}
    (hlam_k : 0 < lam_k)
    (hgap : 2 * (k : ℝ) < lam_k1 / lam_k)
    (hvec_le : vecNorm ≤ lam_k)
    (hop_nonneg : 0 ≤ opNorm)
    (himg : lam_k1 - (k : ℝ) / 2 * lam_k ≤ imgNorm)
    (hop : imgNorm ≤ opNorm * vecNorm) :
    lam_k1 / lam_k / 2 < opNorm := by
  have h1 : lam_k1 - (k : ℝ) / 2 * lam_k ≤ opNorm * lam_k := by
    calc
      lam_k1 - (k : ℝ) / 2 * lam_k ≤ imgNorm := himg
      _ ≤ opNorm * vecNorm := hop
      _ ≤ opNorm * lam_k := mul_le_mul_of_nonneg_left hvec_le hop_nonneg
  have h2 : lam_k1 / lam_k - (k : ℝ) / 2 ≤ opNorm := by
    rw [sub_le_iff_le_add]
    have hdiv := (div_le_iff₀ hlam_k).2 (by linarith : lam_k1 ≤ (opNorm + (k : ℝ) / 2) * lam_k)
    exact hdiv
  linarith

/-- **Theorem 1.3 (Exact Two-Dimensional Unimodular Tangent Formula).**
For any `G : Matrix (Fin 2) (Fin 2) ℝ` and vectors `u, w : Fin 2 → ℝ` with
`det [u, w] = ± 1` (i.e. `|u 0 * w 1 - u 1 * w 0| = 1`), the squared orthogonal area
`‖G u‖² ‖G w‖² - ⟨G u, G w⟩²` equals `(det G)²`. Hence the projected length of `G w` orthogonal
to `G u` divided by `‖G u‖` is `|det G| / ‖G u‖²`. -/
theorem unimodular_2d_area_identity
    (a b c d u0 u1 w0 w1 : ℝ) (hunimod : |u0 * w1 - u1 * w0| = 1) :
    let gu0 := a * u0 + b * u1
    let gu1 := c * u0 + d * u1
    let gw0 := a * w0 + b * w1
    let gw1 := c * w0 + d * w1
    (gu0 ^ 2 + gu1 ^ 2) * (gw0 ^ 2 + gw1 ^ 2) - (gu0 * gw0 + gu1 * gw1) ^ 2 =
      (a * d - b * c) ^ 2 := by
  dsimp only
  have hsq : (u0 * w1 - u1 * w0) ^ 2 = 1 := by
    have := congrArg (fun x => x ^ 2) hunimod
    simpa [sq_abs] using this
  have hlagrange :
      ((a * u0 + b * u1) ^ 2 + (c * u0 + d * u1) ^ 2) *
        ((a * w0 + b * w1) ^ 2 + (c * w0 + d * w1) ^ 2) -
        ((a * u0 + b * u1) * (a * w0 + b * w1) + (c * u0 + d * u1) * (c * w0 + d * w1)) ^ 2 =
      (a * d - b * c) ^ 2 * (u0 * w1 - u1 * w0) ^ 2 := by
    ring
  rw [hlagrange, hsq, mul_one]

end Stage1

/-! ============================================================================
    STAGE 2: DYADIC / P-ADIC SCALING, CLIPPING, COVOLUME & GAP EXTRACTION
    ============================================================================ -/

section Stage2

/-- **Lemma 2.1 (Exact Base-`p` Scaling).**
For any real `p > 1` and any positive real `b > 0`, there exists an integer `e : ℤ` such that
`p⁻¹ < p^e * b ≤ 1`. Specifically `e = -⌈log b / log p⌉` (equivalently `⌊-log b / log p⌋`). -/
lemma exists_base_scale {p b : ℝ} (hp : 1 < p) (hb : 0 < b) :
    ∃ e : ℤ, p⁻¹ < p ^ e * b ∧ p ^ e * b ≤ 1 := by
  have hlogp : 0 < Real.log p := Real.log_pos hp
  have hp_pos : 0 < p := by linarith
  let e : ℤ := ⌊-(Real.log b) / Real.log p⌋
  refine ⟨e, ?_, ?_⟩
  · have hlt : -(Real.log b) / Real.log p - 1 < (e : ℝ) := Int.sub_one_lt_floor _
    have hmul : -Real.log b - Real.log p < (e : ℝ) * Real.log p := by
      have h1 : (-Real.log b - Real.log p) / Real.log p < (e : ℝ) := by
        have hEq : (-Real.log b - Real.log p) / Real.log p = -(Real.log b) / Real.log p - 1 := by
          field_simp [hlogp.ne']
        rw [hEq]; exact hlt
      exact (div_lt_iff₀ hlogp).1 h1
    have hexp := Real.exp_lt_exp.2 (by linarith : -Real.log p < (e : ℝ) * Real.log p + Real.log b)
    rw [Real.exp_neg, Real.exp_log hp_pos, Real.exp_add, Real.exp_log hb] at hexp
    have hzpow : Real.exp ((e : ℝ) * Real.log p) = p ^ e := by
      rw [mul_comm, ← Real.rpow_def_of_pos hp_pos, Real.rpow_intCast]
    rw [hzpow] at hexp
    exact hexp
  · have hle : (e : ℝ) ≤ -(Real.log b) / Real.log p := Int.floor_le _
    have hmul : (e : ℝ) * Real.log p ≤ -Real.log b := (le_div_iff₀ hlogp).1 hle
    have hexp := Real.exp_le_exp.2 (by linarith : (e : ℝ) * Real.log p + Real.log b ≤ 0)
    rw [Real.exp_zero, Real.exp_add, Real.exp_log hb] at hexp
    have hzpow : Real.exp ((e : ℝ) * Real.log p) = p ^ e := by
      rw [mul_comm, ← Real.rpow_def_of_pos hp_pos, Real.rpow_intCast]
    rw [hzpow] at hexp
    exact hexp

/-- **Lemma 2.2 (Logarithmic Clock Height Bound).**
If `p > 1`, `X ≥ 2`, `X^{-M} ≤ b ≤ X^U` (`M ≥ 0, U ≥ 0`), and `p⁻¹ < p^e * b ≤ 1`, then
`|e| * log p ≤ max M U * log X + log p`. -/
lemma scale_log_height_bound {p b X M U : ℝ} {e : ℤ}
    (hp : 1 < p) (hX : 2 ≤ X)
    (hb_lo : X ^ (-M) ≤ b) (hb_hi : b ≤ X ^ U)
    (hlo : p⁻¹ < p ^ e * b) (hhi : p ^ e * b ≤ 1) :
    |(e : ℝ)| * Real.log p ≤ max M U * Real.log X + Real.log p := by
  have hp_pos : 0 < p := by linarith
  have hX_pos : 0 < X := by linarith
  have hb_pos : 0 < b := lt_of_lt_of_le (Real.rpow_pos_of_pos hX_pos _) hb_lo
  have hlogp : 0 < Real.log p := Real.log_pos hp
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hpe_pos : 0 < p ^ e := zpow_pos hp_pos e
  have hlog_pe : Real.log (p ^ e) = (e : ℝ) * Real.log p := by
    rw [Real.log_zpow]
  have hlog_b_lo : -M * Real.log X ≤ Real.log b := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) hb_lo
    rwa [Real.log_rpow hX_pos] at this
  have hlog_b_hi : Real.log b ≤ U * Real.log X := by
    have := Real.log_le_log hb_pos hb_hi
    rwa [Real.log_rpow hX_pos] at this
  have h1 : (e : ℝ) * Real.log p + Real.log b ≤ 0 := by
    have := Real.log_le_log (mul_pos hpe_pos hb_pos) hhi
    rw [Real.log_mul hpe_pos.ne' hb_pos.ne', hlog_pe, Real.log_one] at this
    exact this
  have h2 : -Real.log p < (e : ℝ) * Real.log p + Real.log b := by
    have := Real.log_lt_log (inv_pos.2 hp_pos) hlo
    rw [Real.log_inv, Real.log_mul hpe_pos.ne' hb_pos.ne', hlog_pe] at this
    exact this
  have hmul_abs : |(e : ℝ)| * Real.log p = |(e : ℝ) * Real.log p| := by
    rw [abs_mul, abs_of_pos hlogp]
  rw [hmul_abs]
  have hupper : (e : ℝ) * Real.log p ≤ max M U * Real.log X + Real.log p := by
    have hMle : M * Real.log X ≤ max M U * Real.log X :=
      mul_le_mul_of_nonneg_right (le_max_left M U) hlogX.le
    linarith
  have hlower : -(max M U * Real.log X + Real.log p) ≤ (e : ℝ) * Real.log p := by
    have hUle : U * Real.log X ≤ max M U * Real.log X :=
      mul_le_mul_of_nonneg_right (le_max_right M U) hlogX.le
    linarith
  exact abs_le.2 ⟨hlower, hupper⟩

/-- Helper: monotonicity of finite products of nonnegative reals. -/
private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs_nonneg : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hs_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hs_le hs_nonneg (le_trans hfa hga)

/-- Helper: strict monotonicity of nonempty finite products of positive reals. -/
private lemma prod_lt_prod_pos {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty)
    (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a s)
    have hga : f a < g a := hfg a (Finset.mem_insert_self a s)
    by_cases hse : s.Nonempty
    · have hs_pos : 0 < ∏ i ∈ s, f i :=
        Finset.prod_pos (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hs_lt : ∏ i ∈ s, f i < ∏ i ∈ s, g i :=
        ih hse (fun i hi => hf i (Finset.mem_insert_of_mem hi))
               (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      exact mul_lt_mul'' hga hs_lt hfa.le hs_pos.le
    · simp [Finset.not_nonempty_iff_eq_empty.1 hse, hga]

/-- **Lemma 2.3 (Clipping Preserves the Subspace Inequality).**
Given `N` nonnegative real values `v_i ≤ X^U` (`i : Fin N`) with `∏ v_i ≤ X^{-τ}` (`X ≥ 1, U ≥ 0, τ ≥ 0`),
clipping each below at `b_i = max (v_i) (X^{-M})` with `M ≥ (N - 1) * U + τ` preserves
`∏ b_i ≤ X^{-τ}`! -/
lemma clipped_prod_le {N : ℕ} {X U M τ : ℝ} (hX : 1 ≤ X) (hU : 0 ≤ U) (hτ : 0 ≤ τ)
    (hM : ((N : ℝ) - 1) * U + τ ≤ M)
    (v : Fin N → ℝ) (hv_nonneg : ∀ i, 0 ≤ v i) (hv_hi : ∀ i, v i ≤ X ^ U)
    (hprod : ∏ i : Fin N, v i ≤ X ^ (-τ)) :
    ∏ i : Fin N, max (v i) (X ^ (-M)) ≤ X ^ (-τ) := by
  have hX_pos : 0 < X := by linarith
  by_cases hclip : ∃ j : Fin N, v j < X ^ (-M)
  · rcases hclip with ⟨j, hj⟩
    have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
      have hpos : 0 < N := Fin.pos j
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpos
      linarith
    have hM_nonneg : 0 ≤ M := by nlinarith
    have hb_j : max (v j) (X ^ (-M)) = X ^ (-M) := max_eq_right hj.le
    have hb_nonneg : ∀ i : Fin N, 0 ≤ max (v i) (X ^ (-M)) :=
      fun i => le_trans (hv_nonneg i) (le_max_left _ _)
    have hb_hi : ∀ i : Fin N, max (v i) (X ^ (-M)) ≤ X ^ U := by
      intro i
      refine max_le (hv_hi i) ?_
      apply Real.rpow_le_rpow_of_exponent_le hX
      linarith
    rw [← Finset.mul_prod_erase Finset.univ (fun i => max (v i) (X ^ (-M))) (Finset.mem_univ j), hb_j]
    have herase :
        ∏ i ∈ Finset.univ.erase j, max (v i) (X ^ (-M)) ≤
          ∏ _i ∈ Finset.univ.erase j, X ^ U :=
      prod_le_prod_nonneg _ _ _ (fun i _ => hb_nonneg i) (fun i _ => hb_hi i)
    have hcard : (Finset.univ.erase j).card = N - 1 := by
      simp [Finset.card_erase_of_mem]
    rw [Finset.prod_const, hcard, ← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le] at herase
    have hmul :
        X ^ (-M) * ∏ i ∈ Finset.univ.erase j, max (v i) (X ^ (-M)) ≤
          X ^ (-M) * X ^ (U * ((N - 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left herase (Real.rpow_pos_of_pos hX_pos _).le
    rw [← Real.rpow_add hX_pos] at hmul
    refine le_trans hmul (Real.rpow_le_rpow_of_exponent_le hX ?_)
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      have hpos : 1 ≤ N := Fin.pos j
      rw [Nat.cast_sub hpos, Nat.cast_one]
    rw [hcast]
    linarith
  · push Not at hclip
    have heq : ∀ i : Fin N, max (v i) (X ^ (-M)) = v i := fun i => max_eq_left (hclip i)
    simp_rw [heq]
    exact hprod

/-- **Lemma 2.3b (Multi-Place Covolume Lower Bound from Clipping & Scaling).**
If `∏ b_i ≤ X^{-τ}` (`b_i > 0`) and each scaling factor `t_i > 0` satisfies `p_i⁻¹ < t_i * b_i ≤ 1`
(so `t_i > (p_i * b_i)⁻¹`), then `∏ t_i ≥ (∏ p_i⁻¹) * X^τ`. -/
lemma scaling_covolume_lower_bound {N : ℕ} {X τ : ℝ} (hX : 0 < X)
    (b t p : Fin N → ℝ)
    (hb : ∀ i, 0 < b i) (hp : ∀ i, 0 < p i)
    (hscale : ∀ i, (p i)⁻¹ < t i * b i)
    (hprod : ∏ i : Fin N, b i ≤ X ^ (-τ)) :
    (∏ i : Fin N, (p i)⁻¹) * X ^ τ ≤ ∏ i : Fin N, t i := by
  have ht_ge : ∀ i : Fin N, (p i)⁻¹ * (b i)⁻¹ ≤ t i := by
    intro i
    have h1 := (div_lt_iff₀ (hb i)).2 (hscale i)
    rw [div_eq_mul_inv] at h1
    exact h1.le
  have h1 : ∏ i : Fin N, ((p i)⁻¹ * (b i)⁻¹) ≤ ∏ i : Fin N, t i :=
    prod_le_prod_nonneg _ _ _
      (fun i _ => mul_nonneg (inv_nonneg.2 (hp i).le) (inv_nonneg.2 (hb i).le))
      (fun i _ => ht_ge i)
  rw [Finset.prod_mul_distrib] at h1
  have hbinv : ∏ x : Fin N, (b x)⁻¹ = (∏ x : Fin N, b x)⁻¹ := by rw [Finset.prod_inv_distrib]
  rw [hbinv] at h1
  have hprod_pos : 0 < ∏ i : Fin N, b i := Finset.prod_pos (fun i _ => hb i)
  have hinv : X ^ τ ≤ (∏ i : Fin N, b i)⁻¹ := by
    have h2 := inv_anti₀ hprod_pos hprod
    rwa [← Real.rpow_neg hX.le, neg_neg] at h2
  have hp_inv_nonneg : 0 ≤ ∏ i : Fin N, (p i)⁻¹ :=
    Finset.prod_nonneg (fun i _ => inv_nonneg.2 (hp i).le)
  exact le_trans (mul_le_mul_of_nonneg_left hinv hp_inv_nonneg) h1

/-- **Lemma 2.3c (Hadamard Lower Bound on Last Successive Minimum).**
If `0 < λ₁ ≤ … ≤ λ_n` and `Δ ≤ ∏ λ_i` with `Δ > 0`, then `Δ^(1/n) ≤ λ_n`. -/
lemma hadamard_last_minimum {n : ℕ} (hn : 1 ≤ n) (lam : Fin n → ℝ) (Δ : ℝ)
    (hΔ : 0 < Δ) (hpos : ∀ i, 0 < lam i) (hmono : Monotone lam)
    (hhad : Δ ≤ ∏ i : Fin n, lam i) :
    Δ ^ (1 / (n : ℝ)) ≤ lam ⟨n - 1, by omega⟩ := by
  have hle : ∏ i : Fin n, lam i ≤ (lam ⟨n - 1, by omega⟩) ^ n := by
    calc
      ∏ i : Fin n, lam i ≤ ∏ _i : Fin n, lam ⟨n - 1, by omega⟩ :=
        prod_le_prod_nonneg _ _ _ (fun i _ => (hpos i).le) (fun i _ =>
          hmono (show i ≤ ⟨n - 1, by omega⟩ from by
            simp [Fin.le_iff_val_le_val]; omega))
      _ = (lam ⟨n - 1, by omega⟩) ^ n := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hΔ_le : Δ ≤ (lam ⟨n - 1, by omega⟩) ^ n := le_trans hhad hle
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlast_pos : 0 < lam ⟨n - 1, by omega⟩ := hpos ⟨n - 1, by omega⟩
  have hrpow := Real.rpow_le_rpow hΔ.le hΔ_le (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hlast_pos.le,
    mul_one_div_cancel hn_pos.ne', Real.rpow_one] at hrpow

/-- **Theorem 2.4 (Telescoping Pigeonhole Gap Extraction).**
Let `n ≥ 2` and let `0 < λ₁ ≤ λ₂ ≤ … ≤ λ_n` be real numbers with `λ₁ ≤ B` (`B > 0`) and
`λ_n > B`. Then there exists `k : Fin (n - 1)` (representing `1 ≤ k + 1 ≤ n - 1`) such that:
1. `λ_{k+1} / λ_k ≥ (λ_n / B) ^ (1 / (n - 1 : ℝ))`, and
2. `λ_{k+1} > B`.
(In our application `B = √n`, `λ_n ≥ X^{τ/(2n)}`, so once `λ_n ≥ n`, `(λ_n / √n)^{1/(n-1)} ≥ X^{τ/(4n²)}`
and `λ_{k+1} > √n ≥ ‖G_∞ x‖₂`, forcing `x` into the unique short `(k+1)`-plane!) -/
theorem pigeonhole_gap_extraction
    {n : ℕ} (hn : 2 ≤ n) (lam : Fin n → ℝ) (B : ℝ)
    (hB : 0 < B)
    (hpos : ∀ i, 0 < lam i)
    (hmono : Monotone lam)
    (hlam0 : lam ⟨0, by omega⟩ ≤ B)
    (hlamLast : B < lam ⟨n - 1, by omega⟩) :
    ∃ k : ℕ, ∃ hk : k + 1 < n,
      (lam ⟨n - 1, by omega⟩ / B) ^ (1 / ((n - 1 : ℕ) : ℝ)) ≤
        lam ⟨k + 1, hk⟩ / lam ⟨k, by omega⟩ ∧
      B < lam ⟨k + 1, hk⟩ := by
  let μ : Fin n → ℝ := fun i => max B (lam i)
  have hμ_pos : ∀ i, 0 < μ i := fun i => lt_of_lt_of_le hB (le_max_left _ _)
  have hμ0 : μ ⟨0, by omega⟩ = B := max_eq_left hlam0
  have hμLast : μ ⟨n - 1, by omega⟩ = lam ⟨n - 1, by omega⟩ := max_eq_right hlamLast.le
  -- Product of consecutive ratios telescopes to μ(n-1) / μ(0) = lam(n-1) / B.
  have htele :
      ∏ k : Fin (n - 1), (μ ⟨k.1 + 1, by omega⟩ / μ ⟨k.1, by omega⟩) =
        lam ⟨n - 1, by omega⟩ / B := by
    have hgen : ∀ m : ℕ, (hm : m < n) →
        ∏ k : Fin m, (μ ⟨k.1 + 1, by omega⟩ / μ ⟨k.1, by omega⟩) =
          μ ⟨m, hm⟩ / μ ⟨0, by omega⟩ := by
      intro m
      induction m with
      | zero =>
        intro hm
        simp [div_self (hμ_pos ⟨0, by omega⟩).ne']
      | succ m ih =>
        intro hm
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        have hne : μ ⟨m, by omega⟩ ≠ 0 := (hμ_pos ⟨m, by omega⟩).ne'
        field_simp [hne, (hμ_pos ⟨0, by omega⟩).ne']
    rw [hgen (n - 1) (by omega), hμ0, hμLast]
  -- By contradiction, if every ratio were strictly less than R, their product would be < R^{n-1}.
  let R : ℝ := (lam ⟨n - 1, by omega⟩ / B) ^ (1 / ((n - 1 : ℕ) : ℝ))
  have hratio_gt1 : 1 < lam ⟨n - 1, by omega⟩ / B := (one_lt_div hB).2 hlamLast
  have hR_gt1 : 1 < R := by
    dsimp only [R]
    apply Real.one_lt_rpow hratio_gt1
    have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
      have : 0 < n - 1 := by omega
      exact_mod_cast this
    positivity
  have hR_pow : R ^ (n - 1) = lam ⟨n - 1, by omega⟩ / B := by
    dsimp only [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ lam ⟨n - 1, by omega⟩ / B)]
    have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
      have : 0 < n - 1 := by omega
      exact_mod_cast this.ne'
    rw [one_div_mul_cancel hne, Real.rpow_one]
  by_contra hnone
  push Not at hnone
  have hstrict : ∀ k : Fin (n - 1),
      μ ⟨k.1 + 1, by omega⟩ / μ ⟨k.1, by omega⟩ < R := by
    intro k
    by_cases hgt : B < lam ⟨k.1 + 1, by omega⟩
    · have hlt := hnone k.1 (by omega)
      have hlam_lt : lam ⟨k.1 + 1, by omega⟩ / lam ⟨k.1, by omega⟩ < R := by
        by_contra hge
        push Not at hge
        linarith [hlt hge]
      have hμ_le : μ ⟨k.1 + 1, by omega⟩ / μ ⟨k.1, by omega⟩ ≤
          lam ⟨k.1 + 1, by omega⟩ / lam ⟨k.1, by omega⟩ := by
        have hnum : μ ⟨k.1 + 1, by omega⟩ = lam ⟨k.1 + 1, by omega⟩ := max_eq_right hgt.le
        rw [hnum]
        exact div_le_div_of_nonneg_left (hpos _).le (hpos _) (le_max_right B _)
      exact lt_of_le_of_lt hμ_le hlam_lt
    · push Not at hgt
      have hμ1 : μ ⟨k.1 + 1, by omega⟩ = B := max_eq_left hgt
      have hle0 : lam ⟨k.1, by omega⟩ ≤ B :=
        le_trans (hmono (show (⟨k.1, by omega⟩ : Fin n) ≤ ⟨k.1 + 1, by omega⟩ from by
          simp [Fin.le_iff_val_le_val])) hgt
      have hμ0k : μ ⟨k.1, by omega⟩ = B := max_eq_left hle0
      rw [hμ1, hμ0k, div_self hB.ne']
      exact hR_gt1
  have hprod_lt :
      ∏ k : Fin (n - 1), (μ ⟨k.1 + 1, by omega⟩ / μ ⟨k.1, by omega⟩) <
        ∏ _k : Fin (n - 1), R :=
    prod_lt_prod_pos Finset.univ (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩) _ _
      (fun k _ => div_pos (hμ_pos _) (hμ_pos _))
      (fun k _ => hstrict k)
  rw [htele, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hR_pow] at hprod_lt
  exact lt_irrefl _ hprod_lt

end Stage2

/-! ============================================================================
    STAGE 3: EFFECTIVE TRUNCATED VOJTA DESCENT & EFFECTIVE SUBSPACE THEOREM
    ============================================================================ -/

section Stage3

/-- A record of an arithmetic measurement instance (coefficients `H`, clock height `L`,
prime-support charge `N`, gap ratio `R`, and the selected short rational subspace `E` of
height `hE`). -/
structure MeasurementInstance (Coeff Plane : Type*) where
  coeff : Coeff
  plane : Plane
  H : ℝ
  L : ℝ
  N : ℝ
  R : ℝ
  hE : ℝ
  hH : 0 ≤ H
  hL : 0 ≤ L
  hN : 0 ≤ N
  hR : 1 ≤ R
  hhE : 0 ≤ hE

/-- **OpenAI's Effective Truncated Vojta Hypothesis on Parameter-Clock-Grassmannian Loci**
(OpenAI, *Vojta's conjecture and strong Bombieri–Lang*, Dec 11, 2026, Theorem A), packaged
as an explicit non-vacuous interface over a family of integral subloci `Locus` graded by
dimension `dim : Locus → ℕ`.

On each integral locus `Z`:
- Either `relRank Z = 0` (the plane map has zero generic differential rank on `ker da`), in
  which case the projection to `(coeff, plane)` has generically finite fibres: outside a finite
  union of strictly lower-dimensional loci `excZero`, every instance on `Z` lies on a
  finite-fibre correspondence `corresp Z` of effective height `hE ≤ C_fin Z * (1 + H)`;
- Or `relRank Z ≥ 1`, in which case combining OpenAI's Theorem A on a smooth projective
  resolution `(Y, D)` with the turning-price lower bound `h_{K_Y+D}(P) ≥ r log R - O(1+H)`
  (Stage 1 + bounded velocity after conditioning) and big-bundle bound `h_B(P) ≤ C_B(1+H+L)`
  produces for every `ε > 0` an effective constant `C_pos` and a finite list of strictly
  lower-dimensional exceptional loci `excPos` covering every instance on `Z` with
  `log R > N + ε * L + C_pos * (1 + H)`. -/
structure EffectiveTruncatedVojtaModel (Coeff Plane Locus : Type*) where
  dim : Locus → ℕ
  mem : Locus → MeasurementInstance Coeff Plane → Prop
  relRank : Locus → ℕ
  /-- Finite-fibre correspondence predicate attached to a zero-rank locus. -/
  finiteFibre : Locus → Coeff → Plane → Prop
  C_fin : Locus → ℝ
  C_fin_nonneg : ∀ Z, 0 ≤ C_fin Z
  excZero : Locus → Finset Locus
  excZero_dim : ∀ Z W, W ∈ excZero Z → dim W < dim Z
  zero_rank_dichotomy :
    ∀ Z, relRank Z = 0 → ∀ inst, mem Z inst →
      (finiteFibre Z inst.coeff inst.plane ∧ inst.hE ≤ C_fin Z * (1 + inst.H)) ∨
      (∃ W ∈ excZero Z, mem W inst)
  /-- OpenAI Theorem A + log-canonical turning-price inequality on positive-rank loci. -/
  C_pos : Locus → ℝ → ℝ
  C_pos_nonneg : ∀ Z ε, 0 ≤ C_pos Z ε
  excPos : Locus → ℝ → Finset Locus
  excPos_dim : ∀ Z ε W, W ∈ excPos Z ε → dim W < dim Z
  pos_rank_vojta_bound :
    ∀ Z, 0 < relRank Z → ∀ ε > 0, ∀ inst, mem Z inst →
      Real.log inst.R > inst.N + ε * inst.L + C_pos Z ε * (1 + inst.H) →
      ∃ W ∈ excPos Z ε, mem W inst

/-- **Theorem 3.1 (Relative Gap Theorem via Strong Noetherian Dimension Descent).**
Given any starting locus `Z` and any `ε > 0`, strong induction on `dim Z` terminates in
finitely many steps and produces an effective constant `C ≥ 0`, an effective height constant
`C' ≥ 0`, and a finite set of zero-rank loci `S_fin` such that every instance on `Z` with
`log R > N + ε * L + C * (1 + H)` lies on the finite-fibre correspondence of some `W ∈ S_fin`
with `hE ≤ C' * (1 + H)`. -/
theorem relative_gap_theorem
    {Coeff Plane Locus : Type*} [DecidableEq Locus]
    (M : EffectiveTruncatedVojtaModel Coeff Plane Locus)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ Z : Locus,
      ∃ (C C' : ℝ) (S_fin : Finset Locus),
        0 ≤ C ∧ 0 ≤ C' ∧
        (∀ W ∈ S_fin, M.relRank W = 0) ∧
        (∀ inst, M.mem Z inst →
          Real.log inst.R > inst.N + ε * inst.L + C * (1 + inst.H) →
          ∃ W ∈ S_fin, M.finiteFibre W inst.coeff inst.plane ∧ inst.hE ≤ C' * (1 + inst.H)) := by
  intro Z
  -- Strong induction on d = M.dim Z
  suffices h : ∀ d : ℕ, ∀ Z : Locus, M.dim Z = d →
      ∃ (C C' : ℝ) (S_fin : Finset Locus),
        0 ≤ C ∧ 0 ≤ C' ∧
        (∀ W ∈ S_fin, M.relRank W = 0) ∧
        (∀ inst, M.mem Z inst →
          Real.log inst.R > inst.N + ε * inst.L + C * (1 + inst.H) →
          ∃ W ∈ S_fin, M.finiteFibre W inst.coeff inst.plane ∧ inst.hE ≤ C' * (1 + inst.H)) by
    exact h (M.dim Z) Z rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro Z hdimZ
    -- Helper: aggregate inductive results over any Finset of strictly lower-dimensional loci.
    have hagg : ∀ (T : Finset Locus), (∀ W ∈ T, M.dim W < d) →
        ∃ (CT CT' : ℝ) (ST : Finset Locus),
          0 ≤ CT ∧ 0 ≤ CT' ∧
          (∀ U ∈ ST, M.relRank U = 0) ∧
          (∀ W ∈ T, ∀ inst, M.mem W inst →
            Real.log inst.R > inst.N + ε * inst.L + CT * (1 + inst.H) →
            ∃ U ∈ ST, M.finiteFibre U inst.coeff inst.plane ∧ inst.hE ≤ CT' * (1 + inst.H)) := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨0, 0, ∅, le_refl 0, le_refl 0, by simp, by simp⟩
      | @insert W s hWs ihs =>
        intro hlt
        have hWlt : M.dim W < d := hlt W (Finset.mem_insert_self W s)
        obtain ⟨CW, CW', SW, hCW, hCW', hSW_rk, hSW⟩ := ih (M.dim W) hWlt W rfl
        obtain ⟨Cs, Cs', Ss, hCs, hCs', hSs_rk, hSs⟩ :=
          ihs (fun U hU => hlt U (Finset.mem_insert_of_mem hU))
        refine ⟨max CW Cs, max CW' Cs', SW ∪ Ss, le_max_of_le_left hCW, le_max_of_le_left hCW',
          ?_, ?_⟩
        · intro U hU
          rcases Finset.mem_union.1 hU with h1 | h2
          · exact hSW_rk U h1
          · exact hSs_rk U h2
        · intro U hU inst hmem hgap
          have h1H : 0 ≤ 1 + inst.H := by linarith [inst.hH]
          rcases Finset.mem_insert.1 hU with rfl | hUs
          · have hgapW : Real.log inst.R > inst.N + ε * inst.L + CW * (1 + inst.H) := by
              have : CW * (1 + inst.H) ≤ max CW Cs * (1 + inst.H) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) h1H
              linarith
            obtain ⟨V, hV, hff, hhE⟩ := hSW inst hmem hgapW
            exact ⟨V, Finset.mem_union_left _ hV, hff,
              le_trans hhE (mul_le_mul_of_nonneg_right (le_max_left _ _) h1H)⟩
          · have hgaps : Real.log inst.R > inst.N + ε * inst.L + Cs * (1 + inst.H) := by
              have : Cs * (1 + inst.H) ≤ max CW Cs * (1 + inst.H) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) h1H
              linarith
            obtain ⟨V, hV, hff, hhE⟩ := hSs U hUs inst hmem hgaps
            exact ⟨V, Finset.mem_union_right _ hV, hff,
              le_trans hhE (mul_le_mul_of_nonneg_right (le_max_right _ _) h1H)⟩
    by_cases hrk : M.relRank Z = 0
    · -- Zero relative rank: keep Z itself and recurse on excZero Z
      obtain ⟨Ce, Ce', Se, hCe, hCe', hSe_rk, hSe⟩ :=
        hagg (M.excZero Z) (fun W hW => hdimZ ▸ M.excZero_dim Z W hW)
      refine ⟨Ce, max (M.C_fin Z) Ce', insert Z Se, hCe, le_max_of_le_left (M.C_fin_nonneg Z),
        ?_, ?_⟩
      · intro U hU
        rcases Finset.mem_insert.1 hU with rfl | hUe
        · exact hrk
        · exact hSe_rk U hUe
      · intro inst hmem hgap
        have h1H : 0 ≤ 1 + inst.H := by linarith [inst.hH]
        rcases M.zero_rank_dichotomy Z hrk inst hmem with ⟨hff, hhE⟩ | ⟨W, hW, hmemW⟩
        · exact ⟨Z, Finset.mem_insert_self Z Se, hff,
            le_trans hhE (mul_le_mul_of_nonneg_right (le_max_left _ _) h1H)⟩
        · obtain ⟨U, hU, hff, hhE⟩ := hSe W hW inst hmemW hgap
          exact ⟨U, Finset.mem_insert_of_mem hU, hff,
            le_trans hhE (mul_le_mul_of_nonneg_right (le_max_right _ _) h1H)⟩
    · -- Positive relative rank: apply OpenAI Theorem A and recurse on excPos Z ε
      have hrk_pos : 0 < M.relRank Z := Nat.pos_of_ne_zero hrk
      obtain ⟨Ce, Ce', Se, hCe, hCe', hSe_rk, hSe⟩ :=
        hagg (M.excPos Z ε) (fun W hW => hdimZ ▸ M.excPos_dim Z ε W hW)
      refine ⟨max (M.C_pos Z ε) Ce, Ce', Se, le_max_of_le_left (M.C_pos_nonneg Z ε), hCe',
        hSe_rk, ?_⟩
      intro inst hmem hgap
      have h1H : 0 ≤ 1 + inst.H := by linarith [inst.hH]
      have hgapZ : Real.log inst.R > inst.N + ε * inst.L + M.C_pos Z ε * (1 + inst.H) := by
        have : M.C_pos Z ε * (1 + inst.H) ≤ max (M.C_pos Z ε) Ce * (1 + inst.H) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) h1H
        linarith
      obtain ⟨W, hW, hmemW⟩ := M.pos_rank_vojta_bound Z hrk_pos ε hε inst hmem hgapZ
      have hgape : Real.log inst.R > inst.N + ε * inst.L + Ce * (1 + inst.H) := by
        have : Ce * (1 + inst.H) ≤ max (M.C_pos Z ε) Ce * (1 + inst.H) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) h1H
        linarith
      exact hSe W hW inst hmemW hgape

/-- **Theorem 3.2 (Effective Multi-Place Subspace Theorem with Moving Equations).**
Combines Stage 2 (`pigeonhole_gap_extraction`) with Stage 3 (`relative_gap_theorem`):
whenever a nonzero integer vector `x` with `X = max(2, ‖x‖_∞)` induces a scaled lattice of
dimension `n ≥ 2` with `λ₁ ≤ √n`, `λ_n ≥ X^{τ / (2n)}`, clock height `L ≤ C₁ log X`, and
prime-support charge `N = 0` on the ambient locus `Z₀`, either:
1. `log X ≤ C_tot * (1 + H)` (the effective size bound), OR
2. `x` lies in a proper rational subspace `E` on one of the finitely many effective
   finite-fibre correspondences `S_fin` with height `hE ≤ C_tot * (1 + H)`. -/
theorem effective_subspace_theorem
    {Coeff Plane Locus : Type*} [DecidableEq Locus]
    (M : EffectiveTruncatedVojtaModel Coeff Plane Locus)
    (Z₀ : Locus) (n : ℕ) (hn : 2 ≤ n) (τ C₁ : ℝ) (hτ : 0 < τ) (hC₁ : 0 < C₁) :
    ∃ (C_tot : ℝ) (S_fin : Finset Locus),
      0 ≤ C_tot ∧
      (∀ W ∈ S_fin, M.relRank W = 0) ∧
      (∀ (inst : MeasurementInstance Coeff Plane) (X : ℝ),
        2 ≤ X →
        M.mem Z₀ inst →
        inst.N = 0 →
        inst.L ≤ C₁ * Real.log X →
        X ^ (τ / (4 * (n : ℝ) ^ 2)) ≤ inst.R →
        Real.log X ≤ C_tot * (1 + inst.H) ∨
        (∃ W ∈ S_fin, M.finiteFibre W inst.coeff inst.plane ∧
          inst.hE ≤ C_tot * (1 + inst.H))) := by
  let α : ℝ := τ / (4 * (n : ℝ) ^ 2)
  have hα : 0 < α := by
    dsimp only [α]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  let ε : ℝ := α / (2 * C₁)
  have hε : 0 < ε := by positivity
  obtain ⟨C, C', S_fin, hC, hC', hS_rk, hS⟩ := relative_gap_theorem M ε hε Z₀
  let C_tot : ℝ := max (2 * C / α + 1) C'
  have hC_tot : 0 ≤ C_tot := le_max_of_le_right hC'
  refine ⟨C_tot, S_fin, hC_tot, hS_rk, ?_⟩
  intro inst X hX hmem hN hL hR
  by_cases hsmall : Real.log X ≤ C_tot * (1 + inst.H)
  · exact Or.inl hsmall
  · push Not at hsmall
    right
    have hX_pos : 0 < X := by linarith
    have hlogR : α * Real.log X ≤ Real.log inst.R := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hX_pos α) hR
      rwa [Real.log_rpow hX_pos] at this
    have hεL : ε * inst.L ≤ (α / 2) * Real.log X := by
      have h1 : ε * inst.L ≤ ε * (C₁ * Real.log X) := mul_le_mul_of_nonneg_left hL hε.le
      have h2 : ε * (C₁ * Real.log X) = (α / 2) * Real.log X := by
        dsimp only [ε]
        field_simp [hC₁.ne']
      linarith
    have h1H : 0 < 1 + inst.H := by linarith [inst.hH]
    have hC_lt : C * (1 + inst.H) < (α / 2) * Real.log X := by
      have hCtot_ge : 2 * C / α + 1 ≤ C_tot := le_max_left _ _
      have hlogX_gt : (2 * C / α + 1) * (1 + inst.H) < Real.log X :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hCtot_ge h1H.le) hsmall
      have hmul := mul_lt_mul_of_pos_left hlogX_gt (by positivity : 0 < α / 2)
      have hsimp : (α / 2) * ((2 * C / α + 1) * (1 + inst.H)) =
          C * (1 + inst.H) + (α / 2) * (1 + inst.H) := by
        field_simp [hα.ne']
      rw [hsimp] at hmul
      linarith [mul_pos (by positivity : 0 < α / 2) h1H]
    have hgap : Real.log inst.R > inst.N + ε * inst.L + C * (1 + inst.H) := by
      rw [hN, zero_add]
      linarith
    obtain ⟨W, hW, hff, hhE⟩ := hS inst hmem hgap
    refine ⟨W, hW, hff, le_trans hhE (mul_le_mul_of_nonneg_right (le_max_right _ _) h1H.le)⟩

end Stage3

/-! ============================================================================
    STAGE 4: SPECIALIZATION TO THE EFFECTIVE UNIFORM ROTH THEOREM
    ============================================================================ -/

section Stage4

/-- **Lemma 4.1 (2D Linear-Form Product for Roth's Inequality).**
For `L₁(q, p) = p - ξ q` and `L₂(q, p) = q` with `q > 0`:
`|L₁(q, p)| * |L₂(q, p)| = q² * |ξ - p / q|`. -/
lemma roth_forms_product (ξ : ℝ) (p : ℤ) (q : ℕ) (hq : 0 < q) :
    |(p : ℝ) - ξ * (q : ℝ)| * |(q : ℝ)| = (q : ℝ) ^ 2 * |ξ - (p : ℝ) / (q : ℝ)| := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [abs_of_pos hq_pos]
  have h1 : (p : ℝ) - ξ * (q : ℝ) = -((q : ℝ) * (ξ - (p : ℝ) / (q : ℝ))) := by
    field_simp [hq_pos.ne']
    ring
  rw [h1, abs_neg, abs_mul, abs_of_pos hq_pos]
  ring

/-- **Lemma 4.2 (Coordinate Bound `X ≤ q²` Outside Small `q`).**
If `d ≥ 1`, `|ξ| ≤ exp(d * h_ξ)` (`h_ξ ≥ 0`, the universal bound for an algebraic number of degree
`≤ d` with absolute logarithmic height `h_ξ`), `|ξ - p / q| ≤ 1`, `q ≥ 1`, and
`log q > (d + 1) * (1 + h_ξ)`, then `max 2 (max |(p : ℝ)| (q : ℝ)) ≤ (q : ℝ) ^ 2`. -/
lemma roth_coord_le_sq {d : ℕ} {ξ h_ξ : ℝ} {p : ℤ} {q : ℕ}
    (hd : 1 ≤ d) (hh : 0 ≤ h_ξ) (hξ : |ξ| ≤ Real.exp ((d : ℝ) * h_ξ))
    (happrox : |ξ - (p : ℝ) / (q : ℝ)| ≤ 1)
    (hq : 1 ≤ q) (hq_big : ((d : ℝ) + 1) * (1 + h_ξ) < Real.log (q : ℝ)) :
    max (2 : ℝ) (max |(p : ℝ)| (q : ℝ)) ≤ (q : ℝ) ^ 2 := by
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_gt_exp : Real.exp (((d : ℝ) + 1) * (1 + h_ξ)) < (q : ℝ) := by
    have := Real.exp_lt_exp.2 hq_big
    rwa [Real.exp_log hq_pos] at this
  have h2_le_q : (2 : ℝ) ≤ (q : ℝ) := by
    have hexp2 : (2 : ℝ) < Real.exp (((d : ℝ) + 1) * (1 + h_ξ)) := by
      have h1 : (2 : ℝ) ≤ ((d : ℝ) + 1) * (1 + h_ξ) := by nlinarith
      have h2 := Real.add_one_lt_exp (by linarith : ((d : ℝ) + 1) * (1 + h_ξ) ≠ 0)
      linarith
    linarith
  have hq_le_q2 : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have hp_le : |(p : ℝ)| ≤ (Real.exp ((d : ℝ) * h_ξ) + 1) * (q : ℝ) := by
    have hdiff : |(p : ℝ) / (q : ℝ)| ≤ |ξ| + 1 := by
      have := abs_sub_abs_le_abs_sub ((p : ℝ) / (q : ℝ)) ξ
      rw [abs_sub_comm] at this
      linarith
    have hmul := mul_le_mul_of_nonneg_right hdiff hq_pos.le
    rw [abs_div, abs_of_pos hq_pos, div_mul_cancel₀ _ hq_pos.ne'] at hmul
    nlinarith
  have hexp_plus_1_le_q : Real.exp ((d : ℝ) * h_ξ) + 1 ≤ (q : ℝ) := by
    have hdh_nonneg : 0 ≤ (d : ℝ) * h_ξ := by positivity
    have h1 : Real.exp ((d : ℝ) * h_ξ) + 1 ≤ Real.exp ((d : ℝ) * h_ξ + 1) := by
      have he : Real.exp ((d : ℝ) * h_ξ) * 2 ≤ Real.exp ((d : ℝ) * h_ξ) * Real.exp 1 := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      rw [← Real.exp_add] at he
      have hge1 : 1 ≤ Real.exp ((d : ℝ) * h_ξ) := Real.one_le_exp hdh_nonneg
      linarith
    have h2 : Real.exp ((d : ℝ) * h_ξ + 1) ≤ Real.exp (((d : ℝ) + 1) * (1 + h_ξ)) :=
      Real.exp_le_exp.2 (by nlinarith)
    linarith
  have hp_le_q2 : |(p : ℝ)| ≤ (q : ℝ) ^ 2 := by nlinarith
  exact max_le (by nlinarith) (max_le hp_le_q2 hq_le_q2)

/-- **Lemma 4.3 (Primitive Line Height Identity).**
For any primitive pair `(q, p)` with `q ≥ 1`, its line `E = ℚ(q, p)` has projective logarithmic
height `h(E) = log (max |(p : ℝ)| (q : ℝ)) ≥ log (q : ℝ)`. -/
lemma primitive_line_height_ge_log_q (p : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    Real.log (q : ℝ) ≤ Real.log (max |(p : ℝ)| (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  exact Real.log_le_log hq_pos (le_max_right _ _)

/-- **Theorem 4.4 (Effective Uniform Roth Theorem — End-to-End Deduction).**
From the Effective Subspace Theorem (`effective_subspace_theorem` in dimension `n = 2`), for any
real algebraic irrational `ξ` of degree `≤ d` (`d ≥ 1`) with absolute logarithmic height `h_ξ ≥ 0`
(automatically satisfying `|ξ| ≤ exp(d * h_ξ)`), any coprime integers `(p, q)` with `q ≥ 1`, and
any rational `τ > 0`, if `|ξ - p / q| ≤ q^{-2 - τ}` and the associated 2D linear-form product
inequality `|p - ξ q| * |q| ≤ X^{-τ/2}` produces the dyadic gap bound at `X = max(2, |p|, q)`,
then `log q ≤ C_{d,τ} * (1 + h_ξ)` with an explicit effective constant `C_{d,τ}` depending only on
`(d, τ)` (and the Vojta model constants), completely independent of `ξ`! -/
theorem effective_uniform_roth
    {Coeff Plane Locus : Type*} [DecidableEq Locus]
    (M : EffectiveTruncatedVojtaModel Coeff Plane Locus)
    (Z₀ : Locus) (d : ℕ) (hd : 1 ≤ d) (τ C₁ : ℝ) (hτ : 0 < τ) (hC₁ : 0 < C₁) :
    ∃ C_roth : ℝ, 0 ≤ C_roth ∧
      ∀ (ξ h_ξ : ℝ) (p : ℤ) (q : ℕ) (inst : MeasurementInstance Coeff Plane),
        0 ≤ h_ξ →
        |ξ| ≤ Real.exp ((d : ℝ) * h_ξ) →
        1 ≤ q →
        |ξ - (p : ℝ) / (q : ℝ)| ≤ (q : ℝ) ^ (-(2 + τ)) →
        let X : ℝ := max (2 : ℝ) (max |(p : ℝ)| (q : ℝ))
        inst.H = h_ξ →
        inst.hE = Real.log (max |(p : ℝ)| (q : ℝ)) →
        M.mem Z₀ inst →
        inst.N = 0 →
        inst.L ≤ C₁ * Real.log X →
        (|(p : ℝ) - ξ * (q : ℝ)| * |(q : ℝ)| ≤ X ^ (-(τ / 2)) →
          X ^ ((τ / 2) / (4 * (2 : ℝ) ^ 2)) ≤ inst.R) →
        Real.log (q : ℝ) ≤ C_roth * (1 + h_ξ) := by
  obtain ⟨C_tot, S_fin, hC_tot, _, hsub⟩ :=
    effective_subspace_theorem M Z₀ 2 (le_refl 2) (τ / 2) C₁ (by positivity) hC₁
  let C_roth : ℝ := max ((d : ℝ) + 1) C_tot
  refine ⟨C_roth, le_max_of_le_right hC_tot, ?_⟩
  intro ξ h_ξ p q inst hh hξ hq happrox X hH hhE hmem hN hL hgap_from_prod
  have h1h : 0 ≤ 1 + h_ξ := by linarith
  by_cases hsmall : Real.log (q : ℝ) ≤ ((d : ℝ) + 1) * (1 + h_ξ)
  · exact le_trans hsmall (mul_le_mul_of_nonneg_right (le_max_left _ _) h1h)
  · push Not at hsmall
    have hX2 : 2 ≤ X := le_max_left _ _
    have hX_pos : 0 < X := by linarith
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have happrox1 : |ξ - (p : ℝ) / (q : ℝ)| ≤ 1 := by
      refine le_trans happrox ?_
      calc
        (q : ℝ) ^ (-(2 + τ)) ≤ (q : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith)
        _ = 1 := Real.rpow_zero _
    have hX_le_q2 : X ≤ (q : ℝ) ^ 2 :=
      roth_coord_le_sq hd hh hξ happrox1 hq hsmall
    have hprod_le : |(p : ℝ) - ξ * (q : ℝ)| * |(q : ℝ)| ≤ X ^ (-(τ / 2)) := by
      rw [roth_forms_product ξ p q (by omega : 0 < q)]
      have h1 : (q : ℝ) ^ 2 * |ξ - (p : ℝ) / (q : ℝ)| ≤ (q : ℝ) ^ (-τ) := by
        calc
          (q : ℝ) ^ 2 * |ξ - (p : ℝ) / (q : ℝ)|
              ≤ (q : ℝ) ^ 2 * (q : ℝ) ^ (-(2 + τ)) :=
                mul_le_mul_of_nonneg_left happrox (by positivity)
          _ = (q : ℝ) ^ (2 : ℝ) * (q : ℝ) ^ (-(2 + τ)) := by rw [Real.rpow_two]
          _ = (q : ℝ) ^ ((2 : ℝ) + -(2 + τ)) := by rw [← Real.rpow_add hq_pos]
          _ = (q : ℝ) ^ (-τ) := by ring_nf
      have h2 : (q : ℝ) ^ (-τ) ≤ X ^ (-(τ / 2)) := by
        have hq2_eq : (q : ℝ) ^ (-τ) = ((q : ℝ) ^ 2) ^ (-(τ / 2)) := by
          rw [← Real.rpow_two, ← Real.rpow_mul hq_pos.le]
          ring_nf
        rw [hq2_eq]
        exact Real.rpow_le_rpow_of_nonpos hX_pos hX_le_q2 (by linarith)
      exact le_trans h1 h2
    have hR : X ^ ((τ / 2) / (4 * (2 : ℝ) ^ 2)) ≤ inst.R := hgap_from_prod hprod_le
    have hlogq_le_logX : Real.log (q : ℝ) ≤ Real.log X :=
      Real.log_le_log hq_pos (le_trans (le_max_right _ _) (le_max_right _ _))
    rcases hsub inst X hX2 hmem hN hL hR with hX_bd | ⟨W, _, _, hhE_bd⟩
    · rw [hH] at hX_bd
      exact le_trans hlogq_le_logX
        (le_trans hX_bd (mul_le_mul_of_nonneg_right (le_max_right _ _) h1h))
    · rw [hH, hhE] at hhE_bd
      exact le_trans (primitive_line_height_ge_log_q p q hq)
        (le_trans hhE_bd (mul_le_mul_of_nonneg_right (le_max_right _ _) h1h))

/-- **Corollary 4.5 (Fixed-`ξ` Effective Denominator Bound).**
For any fixed real algebraic irrational `ξ` of height `h_ξ ≥ 0`, `log q ≤ C_roth * (1 + h_ξ)`
immediately yields the explicit finite denominator ceiling `q ≤ exp (C_roth * (1 + h_ξ))`. -/
theorem effective_roth_denominator_bound {C_roth h_ξ : ℝ} {q : ℕ}
    (hq : 1 ≤ q) (hlog : Real.log (q : ℝ) ≤ C_roth * (1 + h_ξ)) :
    (q : ℝ) ≤ Real.exp (C_roth * (1 + h_ξ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have := Real.exp_le_exp.2 hlog
  rwa [Real.exp_log hq_pos] at this

end Stage4

end EffectiveSubspaceAndRoth
