module

public import BoundedProjection.Section4.Finite
public import BoundedProjection.Section4.ProperlyInfinite
public import BoundedProjection.Section4.Assembly

/-!
# Theorem 1.1

The decomposition into finite and properly infinite summands completes the proof of Theorem 1.1.
-/

open scoped Topology ENNReal NNReal BigOperators CStarAlgebra ComplexOrder
open Filter

@[expose] public section

namespace BoundedProjection

universe u v w

noncomputable section

/-- A bounded projection onto a von Neumann algebra yields a projection of norm at most one. -/
theorem complementation (M : Type u) [CStarAlgebra M] [WStarAlgebra M] :
    Complementation.{u, v} M := by
  obtain ⟨M₁, M₂, hfin, hinf, ⟨e⟩⟩ := finite_properlyInfinite_decomposition M
  exact Complementation.of_equiv e
    (Complementation.prod (complementation_finite M₁ hfin)
      (complementation_of_unital M₂ (unitalComplementation_properlyInfinite M₂ hinf)))

/-- Theorem 1.1. -/
theorem theorem_1_1 {A : Type v} {M : Type u} [NonUnitalCStarAlgebra A] [CStarAlgebra M]
    [WStarAlgebra M] (ι : M →⋆ₙₐ[ℂ] A) (P : A →L[ℂ] M) (hP : ∀ m, P (ι m) = m) :
    ∃ E : A →L[ℂ] M, (∀ m, E (ι m) = m) ∧ ‖E‖ ≤ 1 :=
  complementation.{u, v} M A ι P hP

end

end BoundedProjection
