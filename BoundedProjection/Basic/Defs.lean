module

public import BoundedProjection.Basic.WStar
public import Mathlib.Analysis.CStarAlgebra.lpSpace
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Definitions

Finite, properly infinite, type I and type II₁ algebras, separable preduals, faithful normal
tracial states and the 2-norm, complete boundedness, the complementation properties, bundled
W*-algebras and injectivity.
-/

open scoped Topology ENNReal NNReal BigOperators CStarAlgebra ComplexOrder
open Filter

@[expose] public section

namespace BoundedProjection

universe u v w

noncomputable section

section Algebraic

/-! The predicates of this section are applied to W*-algebras; the zero algebra satisfies all of
them (it is finite, properly infinite, of type I and of type II₁). -/

variable (M : Type u) [CStarAlgebra M]

def IsCentral (z : M) : Prop := ∀ a : M, z * a = a * z

/-- `M` is finite: every isometry is a unitary. -/
def IsFiniteW : Prop := ∀ v : M, star v * v = 1 → v * star v = 1

/-- Every nonzero central projection is infinite. -/
def IsProperlyInfinite : Prop :=
  ∀ z : M, IsStarProjection z → IsCentral M z → z ≠ 0 → ∃ v : M, star v * v = z ∧ v * star v ≠ z

def IsAbelianProjection (e : M) : Prop :=
  IsStarProjection e ∧ ∀ a b : M, (e * a * e) * (e * b * e) = (e * b * e) * (e * a * e)

/-- Type I: every nonzero central projection majorizes a nonzero abelian projection. -/
def IsTypeI : Prop :=
  ∀ z : M, IsStarProjection z → IsCentral M z → z ≠ 0 →
    ∃ e : M, IsAbelianProjection M e ∧ e ≠ 0 ∧ e * z = e

/-- Type II₁: finite with no nonzero abelian projection. -/
def IsTypeII₁ : Prop := IsFiniteW M ∧ ∀ e : M, IsAbelianProjection M e → e = 0

def HasSeparablePredual : Prop :=
  ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X) (_ : CompleteSpace X),
    TopologicalSpace.SeparableSpace X ∧ Nonempty (StrongDual ℂ X ≃ₗᵢ⋆[ℂ] M)

end Algebraic

section Trace

variable (M : Type u) [CStarAlgebra M] [WStarAlgebra M]

/-- A faithful normal tracial state. -/
structure FaithfulNormalTrace where
  toCLM : M →L[ℂ] ℂ
  map_one : toCLM 1 = 1
  nonneg : ∀ a : M, 0 ≤ toCLM (star a * a)      -- order of ℂ
  trace : ∀ a b : M, toCLM (a * b) = toCLM (b * a)
  faithful : ∀ a : M, toCLM (star a * a) = 0 → a = 0
  normal : IsNormalFunctional M toCLM

/-- The 2-norm `‖a‖₂ = τ(a* a)^{1/2}`. -/
def l2norm (τ : FaithfulNormalTrace M) (a : M) : ℝ := Real.sqrt (τ.toCLM (star a * a)).re

/-- Continuity on bounded sets for the 2-norm, written as continuity at `0` on every ball; for a
linear map the two are equivalent. -/
def L2ContOnBounded (τ : FaithfulNormalTrace M) (T : M →L[ℂ] M) : Prop :=
  ∀ r : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ a : M, ‖a‖ ≤ r → l2norm M τ a < δ → l2norm M τ (T a) < ε


/-- The Liouville property of Theorem 2.1 for the measure `μ = Σ wₖ δ_{uₖ}` on `U(M)`: every bounded
linear map `T : M → M` that is μ-harmonic and continuous on bounded sets for the 2-norm satisfies
`T a = T 1 * a`. -/
def LiouvilleProperty (τ : FaithfulNormalTrace M) (w : ℕ → ℝ) (u : ℕ → unitary M) : Prop :=
  ∀ T : M →L[ℂ] M, L2ContOnBounded M τ T →
    (∀ a, HasSum (fun k => (w k : ℂ) • (T (a * (u k : M)) * star (u k : M))) (T a)) →
    ∀ a, T a = T 1 * a

end Trace

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

/-- `‖Φ‖_cb ≤ C`: `C ≥ 0` and `‖[Φ(xᵢⱼ)]‖ ≤ C ‖[xᵢⱼ]‖` at every matrix level. -/
def CBBound {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] (Φ : A →L[ℂ] B) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (k : ℕ) (X : CStarMatrix (Fin k) (Fin k) A), ‖X.map Φ‖ ≤ C * ‖X‖

/-- Theorem 1.1 for the von Neumann algebra `M` and ambient algebras in universe `v`. -/
def Complementation (M : Type u) [CStarAlgebra M] : Prop :=
  ∀ (A : Type v) [NonUnitalCStarAlgebra A] (ι : M →⋆ₙₐ[ℂ] A) (P : A →L[ℂ] M),
    (∀ m, P (ι m) = m) → ∃ E : A →L[ℂ] M, (∀ m, E (ι m) = m) ∧ ‖E‖ ≤ 1

/-- The same for unital ambient algebras containing `M` with the same unit. -/
def UnitalComplementation (M : Type u) [CStarAlgebra M] : Prop :=
  ∀ (A : Type v) [CStarAlgebra A] (ι : M →⋆ₐ[ℂ] A) (P : A →L[ℂ] M),
    (∀ m, P (ι m) = m) → ∃ E : A →L[ℂ] M, (∀ m, E (ι m) = m) ∧ ‖E‖ ≤ 1

/-- A bundled W*-algebra (used to state the structure theorems). -/
structure WStarBundle : Type (u+1) where
  carrier : Type u
  [cstar : CStarAlgebra carrier]
  [wstar : WStarAlgebra carrier]

attribute [instance] WStarBundle.cstar WStarBundle.wstar

instance : CoeSort WStarBundle.{u} (Type u) := ⟨WStarBundle.carrier⟩

variable {I : Type*} {N : I → Type*}

/-- ℓ∞-direct product of nontrivial C*-algebras is a (unital) C*-algebra. -/
instance [∀ i, CStarAlgebra (N i)] [∀ i, Nontrivial (N i)] : CStarAlgebra (lp N ∞) where

/-- Injectivity (Arveson, Choi–Effros): completely positive maps into `M` extend along injective
unital *-homomorphisms of C*-algebras. For a nonzero von Neumann algebra `M ⊂ B(H)` this is
equivalent to the existence of a projection of norm one from `B(H)` onto `M` [Bla06, IV.2.1.4]. -/
def IsInjectiveCStar (M : Type u) [CStarAlgebra M] : Prop :=
  ∀ (B : Type v) (C : Type w) [CStarAlgebra B] [CStarAlgebra C] (j : B →⋆ₐ[ℂ] C),
    Function.Injective j → ∀ φ : B →CP M, ∃ ψ : C →CP M, ∀ b, ψ (j b) = φ b

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

instance : SMulMemClass (VonNeumannAlgebra H) ℂ (H →L[ℂ] H) where
  smul_mem {s} c _ h := s.toStarSubalgebra.smul_mem h c

instance (M : VonNeumannAlgebra H) : IsClosed (M : Set (H →L[ℂ] H)) := by
  rw [← M.centralizer_centralizer]
  exact Set.isClosed_centralizer _

end

end BoundedProjection
