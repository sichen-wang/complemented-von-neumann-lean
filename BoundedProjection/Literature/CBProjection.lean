import BoundedProjection.Literature.CS95.Retraction

/-!
# Completely bounded projections

Theorem 3.3 (Christensen–Sinclair): a completely bounded projection onto a von Neumann
subalgebra yields one of norm at most one. The proof is in `Literature/CS95/`.
-/

open scoped Topology ENNReal NNReal BigOperators CStarAlgebra ComplexOrder
open Filter

namespace BoundedProjection

universe u v w

noncomputable section

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

/-- Theorem 3.3 [CS95, Theorem 5.1]: a completely bounded projection from a unital C*-algebra onto
a von Neumann subalgebra containing its unit yields a projection of norm at most one. -/
theorem contractive_of_cbProjection {A : Type v} {M : Type u} [CStarAlgebra A] [CStarAlgebra M]
    [WStarAlgebra M] (ι : M →⋆ₐ[ℂ] A) (P : A →L[ℂ] M) (hP : ∀ m, P (ι m) = m) (C : ℝ)
    (hC : CBBound P C) : ∃ E : A →L[ℂ] M, (∀ m, E (ι m) = m) ∧ ‖E‖ ≤ 1 :=
  CS95.retraction_of_cb ι P hP C hC

end

end BoundedProjection
