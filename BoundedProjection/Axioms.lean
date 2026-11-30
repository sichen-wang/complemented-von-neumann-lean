module

public import BoundedProjection.Basic.Group

/-!
# Axioms

The results from the literature assumed by the formalization, each with its source.
`exists_liouville_measure` is Theorem 2.1 and `contractive_of_cbProjection` is Theorem 3.3.
-/

open scoped Topology ENNReal NNReal BigOperators CStarAlgebra ComplexOrder
open Filter

@[expose] public section

namespace BoundedProjection

universe u v w

noncomputable section

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

/-- Multiplication on the left is weak*-continuous on a W*-algebra (Sakai) [Bla06, III.2.4]. -/
axiom weakStar_continuous_mul_left (M : Type u) [CStarAlgebra M] [WStarAlgebra M] (a : M) :
    Continuous[weakStar M, weakStar M] (fun b : M => a * b)
/-- Multiplication on the right is weak*-continuous on a W*-algebra (Sakai) [Bla06, III.2.4]. -/
axiom weakStar_continuous_mul_right (M : Type u) [CStarAlgebra M] [WStarAlgebra M] (a : M) :
    Continuous[weakStar M, weakStar M] (fun b : M => b * a)

/-- Normal parts [Tak58, Theorem 3; Bla06, III.5.2]: there is a central projection `z` in the
bidual `M**` such that `ψ(z ·)` is normal for every `ψ ∈ M*` and equals `ψ` when `ψ` is normal.
Since `z` is a central projection, `ψ ↦ ψ_n = ψ(z ·)` is a contractive linear projection onto the
normal functionals that commutes with multiplication by elements of `M` on either side, (3.1). -/
axiom exists_normalPart (M : Type u) [CStarAlgebra M] [WStarAlgebra M] :
  ∃ π : (M →L[ℂ] ℂ) →ₗ[ℂ] (M →L[ℂ] ℂ),
    (∀ ψ, IsNormalFunctional M (π ψ)) ∧
    (∀ (ψ : M →L[ℂ] ℂ), IsNormalFunctional M ψ → π ψ = ψ) ∧
    (∀ ψ, ‖π ψ‖ ≤ ‖ψ‖) ∧
    (∀ ψ (a : M), π (ψ.comp (ContinuousLinearMap.mul ℂ M a))
                    = (π ψ).comp (ContinuousLinearMap.mul ℂ M a)) ∧
    (∀ ψ (a : M), π (ψ.comp ((ContinuousLinearMap.mul ℂ M).flip a))
                    = (π ψ).comp ((ContinuousLinearMap.mul ℂ M).flip a))

/-- A bounded normal map is strong*-continuous on bounded sets [Ake67, Corollary III.10], and on
bounded sets the strong* topology is given by the 2-norm [Bla06, III.2.5.21–22]. -/
axiom normal_l2ContOnBounded {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
    (τ : FaithfulNormalTrace M) (T : M →L[ℂ] M) (hT : IsNormalMap T) : L2ContOnBounded M τ T

/-- Theorem 2.1 [Ope26, Theorems 2.1 and 3.3]: a countably supported probability measure
`μ = Σ wₖ δ_{uₖ}` on `U(M)` with the Liouville property. -/
axiom exists_liouville_measure {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
    (hII : IsTypeII₁ M) (hsep : HasSeparablePredual M) (τ : FaithfulNormalTrace M) :
    ∃ (w : ℕ → ℝ) (u : ℕ → unitary M), (∀ k, 0 ≤ w k) ∧ HasSum w 1 ∧ LiouvilleProperty M τ w u

/-- Theorem 3.3 [CS95, Theorem 5.1]: a completely bounded projection from a unital C*-algebra onto
a von Neumann subalgebra containing its unit yields a projection of norm at most one. -/
axiom contractive_of_cbProjection {A : Type v} {M : Type u} [CStarAlgebra A] [CStarAlgebra M]
    [WStarAlgebra M] (ι : M →⋆ₐ[ℂ] A) (P : A →L[ℂ] M) (hP : ∀ m, P (ι m) = m) (C : ℝ)
    (hC : CBBound P C) : ∃ E : A →L[ℂ] M, (∀ m, E (ι m) = m) ∧ ‖E‖ ≤ 1

/-- Finite type I von Neumann algebras are injective [Bla06, IV.2.2.10], so the identity of M
extends to a unital completely positive, hence contractive, map from any unital C*-algebra
containing M [Bla06, IV.2.1.3]. -/
axiom contractive_of_finite_typeI {A : Type v} {M : Type u} [CStarAlgebra A] [CStarAlgebra M]
    [WStarAlgebra M] (hfin : IsFiniteW M) (hI : IsTypeI M) (ι : M →⋆ₐ[ℂ] A)
    (hι : Function.Injective ι) : ∃ E : A →L[ℂ] M, (∀ m, E (ι m) = m) ∧ ‖E‖ ≤ 1

/-- Every von Neumann algebra is the direct sum of a finite and a properly infinite one
[Bla06, III.1.4.1]. -/
axiom finite_properlyInfinite_decomposition (M : Type u) [CStarAlgebra M] [WStarAlgebra M] :
    ∃ (M₁ M₂ : WStarBundle.{u}), IsFiniteW M₁ ∧ IsProperlyInfinite M₂ ∧ Nonempty (M ≃⋆ₐ[ℂ] M₁ × M₂)

/-- Type decomposition of a finite von Neumann algebra with separable predual
[Bla06, III.1.4.6–7]; central summands inherit separability of the predual. -/
axiom typeI_typeII₁_decomposition (M : Type u) [CStarAlgebra M] [WStarAlgebra M]
    (hfin : IsFiniteW M) (hsep : HasSeparablePredual M) :
    ∃ (N₁ N₂ : WStarBundle.{u}), IsFiniteW N₁ ∧ IsTypeI N₁ ∧ IsTypeII₁ N₂ ∧
      HasSeparablePredual N₂ ∧ Nonempty (M ≃⋆ₐ[ℂ] N₁ × N₂)

/-- A nonzero von Neumann algebra of type II₁ with separable predual is finite and countably
decomposable, so it has a faithful normal tracial state [Bla06, III.2.5.8]. -/
axiom exists_trace_of_typeII₁ (M : Type u) [CStarAlgebra M] [WStarAlgebra M] [Nontrivial M]
    (hII : IsTypeII₁ M) (hsep : HasSeparablePredual M) : Nonempty (FaithfulNormalTrace M)

/-- A finite von Neumann algebra is the direct product of algebras with faithful normal tracial
states: take a maximal family of mutually orthogonal supports of normal states of the center and
compose these states with the center-valued trace, which is faithful and normal [Bla06, III.2.5.7]
(§4.1). -/
axiom traced_decomposition (M : Type u) [CStarAlgebra M] [WStarAlgebra M] (hfin : IsFiniteW M) :
    ∃ (ι : Type u) (N : ι → WStarBundle.{u}) (hN : ∀ i, Nontrivial (N i)),
      (∀ i, Nonempty (FaithfulNormalTrace (N i))) ∧
      (letI := hN; Nonempty (M ≃⋆ₐ[ℂ] lp (fun i => (N i : Type u)) ∞))

/-- For a finite set `F` in a von Neumann algebra with a faithful normal tracial state, the von
Neumann subalgebra generated by `F` and `1` has separable predual (§4.1), and there is a
conditional expectation onto it [Bla06, III.4.7.8]. The axiom asks for less: a W*-algebra with
separable predual, a unital embedding into `M` whose image contains `F`, and a bounded linear left
inverse of the embedding. -/
axiom tracial_approximation (M : Type u) [CStarAlgebra M] [WStarAlgebra M]
    (τ : FaithfulNormalTrace M) (F : Finset M) :
    ∃ (N : WStarBundle.{u}) (κ : N →⋆ₐ[ℂ] M) (E : M →L[ℂ] N),
      HasSeparablePredual N ∧ (∀ n, E (κ n) = n) ∧ ∀ a ∈ F, a ∈ Set.range κ

/-- A projection whose corner is not commutative has a nonzero proper subprojection: a
W*-algebra is an AW*-algebra, the norm-closed span of its projections [Bla06, III.1.8], so a
projection `e` without proper subprojections has `e M e = ℂ e`. -/
axiom exists_proper_subprojection {M : Type u} [CStarAlgebra M] [WStarAlgebra M] (e : M)
    (he : IsStarProjection e) (hna : ¬ IsAbelianProjection M e) :
    ∃ f : M, IsStarProjection f ∧ f * e = f ∧ f ≠ 0 ∧ f ≠ e

/-- A properly infinite von Neumann algebra contains two isometries with orthogonal ranges
summing to 1 [Bla06, III.1.3.5]. -/
axiom exists_cuntz_pair (M : Type u) [CStarAlgebra M] [WStarAlgebra M] (h : IsProperlyInfinite M) :
    ∃ s₁ s₂ : M, star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1

/-- Tomiyama: a projection of norm one onto a C*-subalgebra is positive and bimodular
[Tom57; Bla06, II.6.10.2]. -/
axiom tomiyama {B : Type v} {M : Type u} [CStarAlgebra B] [CStarAlgebra M] (ι : M →⋆ₐ[ℂ] B)
    (E : B →L[ℂ] M) (hE : ∀ m, E (ι m) = m) (h1 : ‖E‖ ≤ 1) :
    (∀ (a b : M) (x : B), E (ι a * x * ι b) = a * E x * b) ∧ ∀ x : B, 0 ≤ x → 0 ≤ E x

/-- A von Neumann algebra on a Hilbert space is a W*-algebra (its predual consists of the
σ-weakly continuous functionals) [Bla06, III.2.4]. -/
axiom vonNeumannAlgebra_wstar {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : WStarAlgebra M

/-- A von Neumann algebra `M ⊂ B(H)` with a projection of norm one from `B(H)` onto `M` is
injective; injectivity does not depend on the representation [HT67, Theorem 2.7; Bla06, IV.2.1.4].
-/
axiom injective_of_contractive_projection {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (E : (H →L[ℂ] H) →L[ℂ] M) (hE : ∀ m : M, E m = m) (h1 : ‖E‖ ≤ 1) : IsInjectiveCStar.{u, v, w} M

/-- Commutation theorem for the regular representations: ρ(G)' ⊆ λ(G)''
[KR, *Fundamentals of the Theory of Operator Algebras II*, Theorem 6.7.2]. -/
axiom commutant_rightRegular_subset (G : Type u) [Group G] :
    Set.centralizer (Set.range (rightReg G)) ⊆ (groupVNA G : Set (L2G G →L[ℂ] L2G G))

end

end BoundedProjection
