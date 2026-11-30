module

public import BoundedProjection.Section1.Cor12
public import BoundedProjection.Section1.Cor13
public import BoundedProjection.Section2.Lemma22
public import BoundedProjection.Section2.Example23
public import BoundedProjection.Section3.Lemma31
public import BoundedProjection.Section3.Prop32

/-!
# Main results

The numbered statements of the paper, in order. Theorems 2.1 and 3.3 are quoted results and are
axioms.
-/

open scoped Topology ENNReal NNReal BigOperators CStarAlgebra ComplexOrder
open Filter

@[expose] public section

namespace BoundedProjection

universe u v w

noncomputable section

namespace Main

/-- Theorem 1.1. If a von Neumann algebra `M` is a C*-subalgebra of a C*-algebra `A` and there is
a bounded projection from `A` onto `M`, then there is a projection from `A` onto `M` of norm at
most one. -/
theorem theorem_1_1 {A : Type v} {M : Type u} [NonUnitalCStarAlgebra A] [CStarAlgebra M]
    [WStarAlgebra M] (ι : M →⋆ₙₐ[ℂ] A) (P : A →L[ℂ] M) (hP : ∀ m, P (ι m) = m) :
    ∃ E : A →L[ℂ] M, (∀ m, E (ι m) = m) ∧ ‖E‖ ≤ 1 :=
  BoundedProjection.complementation.{u, v} M A ι P hP

/-- Corollary 1.2. A von Neumann algebra `M ⊂ B(H)` is complemented in `B(H)` if and only if it is
injective. -/
theorem corollary_1_2 {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) :
    (∃ P : (H →L[ℂ] H) →L[ℂ] M, ∀ m : M, P m = m) ↔ IsInjectiveCStar.{u, u, u} M :=
  BoundedProjection.corollary_1_2 M

/-- The projection constant of `M` in `B(H)`: the infimum of `‖P‖` over the bounded projections
`P` from `B(H)` onto `M`. -/
def projectionConstant {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) : ℝ≥0∞ :=
  BoundedProjection.projectionConstant M

/-- Corollary 1.2, the projection constant. For a nonzero von Neumann algebra `M ⊂ B(H)`, it is
`1` if `M` is injective and `∞` otherwise. -/
theorem corollary_1_2_projectionConstant {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] (M : VonNeumannAlgebra H) :
    (IsInjectiveCStar.{u, u, u} M → projectionConstant M = 1) ∧
      (¬ IsInjectiveCStar.{u, u, u} M → projectionConstant M = ⊤) :=
  BoundedProjection.corollary_1_2_projectionConstant M

/-- Corollary 1.3. For a discrete group `G`, the group von Neumann algebra `L(G)` is complemented
in `B(ℓ²(G))` if and only if `G` is amenable. -/
theorem corollary_1_3 (G : Type u) [Group G] :
    (∃ P : (L2G G →L[ℂ] L2G G) →L[ℂ] groupVNA G, ∀ m : groupVNA G, P m = m) ↔
      IsAmenableGroup G :=
  BoundedProjection.corollary_1_3 G

/-- Theorem 2.1, assumed from [Ope26, Theorems 2.1 and 3.3]. For `M` of type II₁ with separable
predual and a faithful normal tracial state `τ`, there is a countably supported probability
measure `μ = Σ wₖ δ_{uₖ}` on `U(M)` such that every bounded linear map `T : M → M` that is
μ-harmonic and continuous on bounded sets for the 2-norm satisfies `T a = T 1 * a`. -/
theorem theorem_2_1 {M : Type u} [CStarAlgebra M] [WStarAlgebra M] (hII : IsTypeII₁ M)
    (hsep : HasSeparablePredual M) (τ : FaithfulNormalTrace M) :
    ∃ (w : ℕ → ℝ) (u : ℕ → unitary M), (∀ k, 0 ≤ w k) ∧ HasSum w 1 ∧ LiouvilleProperty M τ w u :=
  exists_liouville_measure hII hsep τ

/-- Lemma 2.2. For a countably supported probability measure `μ = Σ wₖ δ_{uₖ}` on `U(M)`, a
bounded projection `P` from `A` onto `M` gives a μ-harmonic projection `P̄` with `‖P̄‖ ≤ ‖P‖`,
which is left `M`-modular if `P` is. -/
theorem lemma_2_2 {A : Type v} {M : Type u} [CStarAlgebra A] [CStarAlgebra M] [WStarAlgebra M]
    (w : ℕ → ℝ) (u : ℕ → unitary M) (hw : ∀ k, 0 ≤ w k) (hsum : HasSum w 1)
    (ι : M →⋆ₐ[ℂ] A) (P : A →L[ℂ] M) (hP : ∀ m, P (ι m) = m) :
    ∃ P' : A →L[ℂ] M, (∀ m, P' (ι m) = m) ∧ ‖P'‖ ≤ ‖P‖ ∧ IsHarmonic ι w u P' ∧
      ((∀ b x, P (ι b * x) = b * P x) → ∀ b x, P' (ι b * x) = b * P' x) :=
  BoundedProjection.lemma_2_2 w u hw hsum ι P hP

/-- Example 2.3. On `A = M₀ ⊕ M₀`, with the diagonal identified with `M₀`, there is a state `φ`
for which the projection `P (y₁, y₂) = y₁ + φ (y₂ - y₁) • 1` has norm at most `3` and, for
`x = (0, 1)`, the map `a ↦ P (x (a, a))` is not continuous on the unit ball for the 2-norm. -/
theorem example_2_3 {M₀ : Type u} [CStarAlgebra M₀] [WStarAlgebra M₀] (hII : IsTypeII₁ M₀)
    (τ : FaithfulNormalTrace M₀) :
    ∃ φ : M₀ →L[ℂ] ℂ, φ 1 = 1 ∧ ‖φ‖ ≤ 1 ∧
      (∀ a, exampleProjection φ (a, a) = a) ∧ ‖exampleProjection φ‖ ≤ 3 ∧
      ¬ ∀ ε > 0, ∃ δ > 0, ∀ a : M₀, ‖a‖ ≤ 1 → l2norm M₀ τ a < δ →
          l2norm M₀ τ (exampleProjection φ ((0, 1) * (a, a))) < ε :=
  BoundedProjection.example_2_3 hII τ

/-- Lemma 3.1. Let `μ = Σ wₖ δ_{uₖ}` have the Liouville property of Theorem 2.1 and let `P` be a
μ-harmonic projection. For each `x`, the formula `ω(R(x)) = (ω(P(x ·)))_n(1)` over `ω` in the
predual determines `R(x)` uniquely, and `R` is a right `M`-modular projection with `‖R‖ ≤ ‖P‖`,
which is left `M`-modular if `P` is. -/
theorem lemma_3_1 {A : Type v} {M : Type u} [CStarAlgebra A] [CStarAlgebra M] [WStarAlgebra M]
    (τ : FaithfulNormalTrace M) (w : ℕ → ℝ) (u : ℕ → unitary M) (hw : ∀ k, 0 ≤ w k)
    (hsum : HasSum w 1) (hL : LiouvilleProperty M τ w u)
    (ι : M →⋆ₐ[ℂ] A) (P : A →L[ℂ] M) (hP : ∀ m, P (ι m) = m) (hh : IsHarmonic ι w u P) :
    (∀ x : A, ∃! r : M, ∀ ξ : Predual M,
        predualFunctional M ξ r =
          normalPart M ((predualFunctional M ξ).comp (rightMulMap ι P x)) 1) ∧
    ∃ R : A →L[ℂ] M,
      (∀ (x : A) (ξ : Predual M), predualFunctional M ξ (R x) =
          normalPart M ((predualFunctional M ξ).comp (rightMulMap ι P x)) 1) ∧
      (∀ m, R (ι m) = m) ∧ ‖R‖ ≤ ‖P‖ ∧ (∀ x a, R (x * ι a) = R x * a) ∧
      ((∀ b x, P (ι b * x) = b * P x) → ∀ b x, R (ι b * x) = b * R x) :=
  BoundedProjection.lemma_3_1 τ w u hw hsum hL ι P hP hh

/-- Proposition 3.2. For `M` of type II₁ with separable predual, a bounded projection `P` from `A`
onto `M` gives an `M`-bimodular projection whose completely bounded norm is at most `‖P‖`. -/
theorem proposition_3_2 {A : Type v} {M : Type u} [CStarAlgebra A] [CStarAlgebra M] [WStarAlgebra M]
    (hII : IsTypeII₁ M) (hsep : HasSeparablePredual M) (ι : M →⋆ₐ[ℂ] A) (P : A →L[ℂ] M)
    (hP : ∀ m, P (ι m) = m) :
    ∃ E : A →L[ℂ] M, (∀ m, E (ι m) = m) ∧ (∀ (a b : M) (x : A), E (ι a * x * ι b) = a * E x * b) ∧
      CBBound E ‖P‖ :=
  BoundedProjection.proposition_3_2 hII hsep ι P hP

/-- Theorem 3.3, assumed from [CS95, Theorem 5.1]. A completely bounded projection from a unital
C*-algebra onto a von Neumann subalgebra containing its unit yields a projection of norm at most
one, that is, a conditional expectation. -/
theorem theorem_3_3 {A : Type v} {M : Type u} [CStarAlgebra A] [CStarAlgebra M] [WStarAlgebra M]
    (ι : M →⋆ₐ[ℂ] A) (P : A →L[ℂ] M) (hP : ∀ m, P (ι m) = m) (C : ℝ) (hC : CBBound P C) :
    ∃ E : A →L[ℂ] M, (∀ m, E (ι m) = m) ∧ ‖E‖ ≤ 1 :=
  contractive_of_cbProjection ι P hP C hC

end Main

end

end BoundedProjection
