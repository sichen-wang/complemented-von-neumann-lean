module

public import BoundedProjection.Axioms

/-!
# Normal parts

The normal part `ψ ↦ ψ_n` of functionals on `M` and the identities (3.1).
-/

open scoped Topology ENNReal NNReal BigOperators CStarAlgebra ComplexOrder
open Filter

@[expose] public section

namespace BoundedProjection

universe u v w

noncomputable section

variable (M : Type u) [CStarAlgebra M] [WStarAlgebra M]

/-- The normal part `ψ ↦ ψ_n` of functionals on `M`, given by `exists_normalPart`. Any map with
the properties stated there is `ψ ↦ ψ(z ·)` for Takesaki's central projection `z`: its adjoint on
`M**` commutes with multiplication by `M`, so it is multiplication by a central projection, and its
kernel, the annihilator of `M_*`, determines that projection as `z`. -/
def normalPart : (M →L[ℂ] ℂ) →L[ℂ] (M →L[ℂ] ℂ) :=
  (Classical.choose (exists_normalPart M)).mkContinuous 1 fun ψ => by
    simpa only [one_mul] using (Classical.choose_spec (exists_normalPart M)).2.2.1 ψ

variable {M}

/-- The normal part of a functional is normal. -/
theorem normalPart_isNormal (ψ : M →L[ℂ] ℂ) : IsNormalFunctional M (normalPart M ψ) := by
  simpa only [normalPart, LinearMap.mkContinuous_apply] using
    (Classical.choose_spec (exists_normalPart M)).1 ψ

/-- A normal functional is its own normal part. -/
theorem normalPart_of_isNormal (ψ : M →L[ℂ] ℂ) (hψ : IsNormalFunctional M ψ) :
    normalPart M ψ = ψ := by
  simpa only [normalPart, LinearMap.mkContinuous_apply] using
    (Classical.choose_spec (exists_normalPart M)).2.1 ψ hψ

/-- Taking normal parts does not increase norms. -/
theorem norm_normalPart_le (ψ : M →L[ℂ] ℂ) : ‖normalPart M ψ‖ ≤ ‖ψ‖ := by
  simpa only [normalPart, LinearMap.mkContinuous_apply] using
    (Classical.choose_spec (exists_normalPart M)).2.2.1 ψ

/-- The first identity of (3.1): `(ψ(b ·))_n = ψ_n(b ·)`. -/
theorem normalPart_comp_mul_left (ψ : M →L[ℂ] ℂ) (b : M) :
    normalPart M (ψ.comp (ContinuousLinearMap.mul ℂ M b)) =
      (normalPart M ψ).comp (ContinuousLinearMap.mul ℂ M b) := by
  simpa only [normalPart, LinearMap.mkContinuous_apply] using
    (Classical.choose_spec (exists_normalPart M)).2.2.2.1 ψ b

/-- The second identity of (3.1): `(ψ(· b))_n = ψ_n(· b)`. -/
theorem normalPart_comp_mul_right (ψ : M →L[ℂ] ℂ) (b : M) :
    normalPart M (ψ.comp ((ContinuousLinearMap.mul ℂ M).flip b)) =
      (normalPart M ψ).comp ((ContinuousLinearMap.mul ℂ M).flip b) := by
  simpa only [normalPart, LinearMap.mkContinuous_apply] using
    (Classical.choose_spec (exists_normalPart M)).2.2.2.2 ψ b

end

end BoundedProjection
