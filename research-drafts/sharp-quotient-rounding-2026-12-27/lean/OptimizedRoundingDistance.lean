import Std
open Lean.Grind Std
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
/-!
Independent two-point rounding over any linearly ordered commutative ring.
For Theorem 2.1 set Q(x) = squared Euclidean norm, x = a v_perp,
b = squared (k+1)st minimum. A step has f = fractional part of a α_j,
l = squared length of u_j, move x t = x + t u_j, and cross x = 2⟨x,u_j⟩.
Quadratic is the ordinary expansion along this line. AllLifts is the
lower bound on every floor/ceiling lift, supplied by the strict gap.
The induction uses the product Bernoulli weights directly. No existence
of a good rounding, orthogonality between steps, or expected cost is assumed.
Run with Lean 4.36.0, no Mathlib dependency.
-/
namespace SharpRounding
variable {V : Type}
structure Step (R V : Type) [CommRing R] [LE R] where
  f : R
  l : R
  lo : 0 ≤ f
  hi : f ≤ 1
  pos : 0 ≤ l
  move : V → R → V
  cross : V → R

def Quadratic (Q : V → R) (s : Step R V) : Prop :=
  ∀ x t, Q (s.move x t) = Q x + t*s.cross x + t^2*s.l

def AllLifts (Q : V → R) (b : R) : List (Step R V) → V → Prop
  | [], x => b ≤ Q x
  | s :: ss, x => AllLifts Q b ss (s.move x s.f) ∧
                   AllLifts Q b ss (s.move x (s.f-1))

def cost : List (Step R V) → R
  | [] => 0
  | s :: ss => s.f*(1-s.f)*s.l + cost ss

theorem lower (Q : V → R) (b : R) (ss : List (Step R V))
    (hq : ∀ s ∈ ss, Quadratic Q s) (x : V) (h : AllLifts Q b ss x) :
    b ≤ Q x + cost ss := by
  induction ss generalizing x with
  | nil => simp [AllLifts] at h; rw [cost]; grind
  | cons s ss ih =>
    have e := hq s (by simp)
    have es : ∀ r ∈ ss, Quadratic Q r := fun r hr => hq r (by simp [hr])
    rw [AllLifts] at h
    have a := ih es _ h.1
    have c := ih es _ h.2
    rw [e] at a c
    have a' := OrderedRing.mul_nonneg (show 0 ≤ 1-s.f by have := s.hi; grind)
      (show 0 ≤ Q x + s.f*s.cross x + s.f^2*s.l + cost ss - b by grind)
    have c' := OrderedRing.mul_nonneg s.lo
      (show 0 ≤ Q x + (s.f-1)*s.cross x + (s.f-1)^2*s.l + cost ss - b by grind)
    rw [cost]
    grind

def lengths : List (Step R V) → R
  | [] => 0
  | s :: ss => s.l + lengths ss

theorem quarter (ss : List (Step R V)) : 4 * cost ss ≤ lengths ss := by
  induction ss with
  | nil => rw [cost, lengths]; grind
  | cons s ss ih =>
    have t := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := 2*s.f-1)) s.pos
    rw [cost, lengths]
    grind

theorem quotient_distance_squared (Q : V → R) (b : R) (ss : List (Step R V))
    (hq : ∀ s ∈ ss, Quadratic Q s) (x : V) (h : AllLifts Q b ss x) :
    4 * b ≤ 4 * Q x + lengths ss := by
  have := lower Q b ss hq x h
  have := quarter ss
  grind

#print axioms lower
#print axioms quotient_distance_squared
end SharpRounding

namespace SharpRounding
/-! Scalar optimization for two multiples. In units λ_k = 1, r = R²,
d = squared quotient length, t = sum of squared deviations from 1/2,
w = sum of absolute deviations. The inputs are the two rounding
bounds and Cauchy--Schwarz. We clear denominators throughout. -/
theorem middle (d r k t w : R)
    (lo : 3*r ≤ k) (hi : k ≤ 6*r)
    (first : 4*r-k+4*t ≤ 4*d)
    (second : r-2*w+4*t ≤ 4*d)
    (cs : w^2 ≤ k*t) :
    (k-3*r)^2 ≤ k*(4*d-4*r+k) := by
  have h := OrderedRing.sq_nonneg (a := 2*w-(k-3*r))
  have j := OrderedRing.mul_nonneg (show 0 ≤ k-3*r by grind)
    (show 0 ≤ 4*d-r+2*w-4*t by grind)
  have l := OrderedRing.mul_nonneg (show 0 ≤ 6*r-k by grind)
    (show 0 ≤ 4*d-4*r+k-4*t by grind)
  grind

theorem large (d r k t w : R) (hk : 0 < k)
    (second : r-2*w+4*t ≤ 4*d) (cs : w^2 ≤ k*t) :
    4*r-k ≤ 16*d := by
  have h := OrderedRing.sq_nonneg (a := 4*w-k)
  have j := OrderedRing.mul_nonneg (show 0 ≤ k by grind) (show 0 ≤ 4*d-r+2*w-4*t by grind)
  by_cases hn : 4*r-k ≤ 16*d
  · exact hn
  have u := OrderedRing.mul_pos hk (show 0 < 4*r-k-16*d by grind)
  grind
end SharpRounding

#print axioms SharpRounding.middle
#print axioms SharpRounding.large
