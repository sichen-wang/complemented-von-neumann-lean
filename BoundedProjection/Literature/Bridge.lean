import BoundedProjection.Basic.Defs
import OAI.Analysis.BoundedHochschild.PrimitiveAverages

/-!
# The OpenAI interface

Translations between the predual chosen in `Basic/WStar.lean` and the predual equivalences
used by the OpenAI library: normal maps and preadjoints, normal functionals and predual vectors,
and faithful normal traces and positive linear maps.
-/

open scoped ComplexOrder

namespace BoundedProjection

universe u v

noncomputable section

variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
variable {N : Type v} [CStarAlgebra N] [WStarAlgebra N]

theorem isNormalFunctional_iff_exists_predual (f : M →L[ℂ] ℂ) :
    IsNormalFunctional M f ↔ ∃ z : Predual M, ∀ a, f a = star ((predualEquiv M).symm a z) := by
  constructor
  · intro hf
    obtain ⟨z, rfl⟩ := exists_predual_of_isNormalFunctional M f hf
    exact ⟨z, fun _ => rfl⟩
  · rintro ⟨z, hz⟩
    have heq : f = predualFunctional M z := ContinuousLinearMap.ext hz
    rw [heq]
    exact predualFunctional_isNormal M z

theorem isNormalMap_iff_exists_preadjoint (T : M →L[ℂ] N) :
    IsNormalMap T ↔ ∀ z : Predual N, ∃ w : Predual M,
      ∀ a, (predualEquiv N).symm (T a) z = (predualEquiv M).symm a w := by
  rw [isNormalMap_iff N]
  refine forall_congr' fun z => ?_
  change IsNormalFunctional M ((predualFunctional N z).comp T) ↔ _
  rw [isNormalFunctional_iff_exists_predual]
  refine exists_congr fun w => forall_congr' fun a => ?_
  change star ((predualEquiv N).symm (T a) z) = star ((predualEquiv M).symm a w) ↔ _
  exact star_injective.eq_iff

theorem hasPreadjoint_iff_isNormalMap (T : M →L[ℂ] M) :
    OAI.BoundedHochschild.HasPreadjoint (predualEquiv M) T ↔ IsNormalMap T :=
  (isNormalMap_iff_exists_preadjoint T).symm

section Ordered

variable [PartialOrder M] [StarOrderedRing M]

theorem traceInPredual_iff_isNormalFunctional (f : M →ₚ[ℂ] ℂ) :
    OAI.BoundedHochschild.TraceInPredual (predualEquiv M) f ↔ IsNormalFunctional M f :=
  (isNormalFunctional_iff_exists_predual ⟨f.toLinearMap, map_continuous f⟩).symm

def FaithfulNormalTrace.ofPositiveLinearMap (f : M →ₚ[ℂ] ℂ)
    (hnormal : OAI.BoundedHochschild.TraceInPredual (predualEquiv M) f)
    (hone : f 1 = 1) (htrace : ∀ a b, f (a * b) = f (b * a))
    (hfaithful : ∀ a, f (star a * a) = 0 → a = 0) : FaithfulNormalTrace M where
  toCLM := ⟨f.toLinearMap, map_continuous f⟩
  map_one := hone
  nonneg a := f.map_nonneg (star_mul_self_nonneg a)
  trace := htrace
  faithful := hfaithful
  normal := (traceInPredual_iff_isNormalFunctional f).mp hnormal

@[simp]
theorem FaithfulNormalTrace.ofPositiveLinearMap_apply (f : M →ₚ[ℂ] ℂ)
    (hnormal : OAI.BoundedHochschild.TraceInPredual (predualEquiv M) f)
    (hone : f 1 = 1) (htrace : ∀ a b, f (a * b) = f (b * a))
    (hfaithful : ∀ a, f (star a * a) = 0 → a = 0) (a : M) :
    (ofPositiveLinearMap f hnormal hone htrace hfaithful).toCLM a = f a := rfl

theorem FaithfulNormalTrace.l2norm_ofPositiveLinearMap (f : M →ₚ[ℂ] ℂ)
    (hnormal : OAI.BoundedHochschild.TraceInPredual (predualEquiv M) f)
    (hone : f 1 = 1) (htrace : ∀ a b, f (a * b) = f (b * a))
    (hfaithful : ∀ a, f (star a * a) = 0 → a = 0) (a : M) :
    l2norm M (ofPositiveLinearMap f hnormal hone htrace hfaithful) a =
      ‖f.toPreGNS a‖ := rfl

end Ordered

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

def FaithfulNormalTrace.toPositiveLinearMap (τ : FaithfulNormalTrace M) : M →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ τ.toCLM.toLinearMap fun a ha => by
    obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    exact τ.nonneg b

@[simp]
theorem FaithfulNormalTrace.toPositiveLinearMap_apply (τ : FaithfulNormalTrace M) (a : M) :
    τ.toPositiveLinearMap a = τ.toCLM a := rfl

theorem FaithfulNormalTrace.toPositiveLinearMap_traceInPredual (τ : FaithfulNormalTrace M) :
    OAI.BoundedHochschild.TraceInPredual (predualEquiv M) τ.toPositiveLinearMap :=
  (traceInPredual_iff_isNormalFunctional τ.toPositiveLinearMap).mpr τ.normal

theorem FaithfulNormalTrace.toPositiveLinearMap_trace (τ : FaithfulNormalTrace M) (a b : M) :
    τ.toPositiveLinearMap (a * b) = τ.toPositiveLinearMap (b * a) :=
  τ.trace a b

theorem FaithfulNormalTrace.toPositiveLinearMap_faithful (τ : FaithfulNormalTrace M) (a : M) :
    τ.toPositiveLinearMap (star a * a) = 0 → a = 0 :=
  τ.faithful a

@[simp]
theorem FaithfulNormalTrace.toPositiveLinearMap_one (τ : FaithfulNormalTrace M) :
    τ.toPositiveLinearMap 1 = 1 :=
  τ.map_one

theorem FaithfulNormalTrace.norm_toPositiveLinearMap_toPreGNS (τ : FaithfulNormalTrace M) (a : M) :
    ‖τ.toPositiveLinearMap.toPreGNS a‖ = l2norm M τ a := rfl

end

end BoundedProjection
