module

public import BoundedProjection.Axioms

/-!
# Reduction to the unital case

The corner `p A p` with `p = ι 1` is a unital C*-algebra, and Theorem 1.1 for unital inclusions
implies the general case.
-/

open scoped Topology ENNReal NNReal BigOperators CStarAlgebra ComplexOrder
open Filter

@[expose] public section

namespace BoundedProjection

universe u v w

noncomputable section

private def projectionCorner {A : Type v} [NonUnitalCStarAlgebra A]
    (p : A) (hp : IsStarProjection p) : NonUnitalStarSubalgebra ℂ A where
  carrier := {x | p * x = x ∧ x * p = x}
  zero_mem' := ⟨mul_zero p, zero_mul p⟩
  add_mem' hx hy := ⟨by rw [mul_add, hx.1, hy.1], by rw [add_mul, hx.2, hy.2]⟩
  mul_mem' hx hy := ⟨by rw [← mul_assoc, hx.1], by rw [mul_assoc, hy.2]⟩
  smul_mem' r _ hx := ⟨by rw [mul_smul_comm, hx.1], by rw [smul_mul_assoc, hx.2]⟩
  star_mem' hx := ⟨
    by simpa only [star_mul, hp.isSelfAdjoint.star_eq] using congrArg star hx.2,
    by simpa only [star_mul, hp.isSelfAdjoint.star_eq] using congrArg star hx.1⟩

@[instance_reducible]
private def projectionCornerCStar {A : Type v} [NonUnitalCStarAlgebra A]
    (p : A) (hp : IsStarProjection p) : CStarAlgebra (projectionCorner p hp) := by
  let B := projectionCorner p hp
  have hclosed : IsClosed (B : Set A) :=
    (isClosed_eq (continuous_const.mul continuous_id) continuous_id).inter
      (isClosed_eq (continuous_id.mul continuous_const) continuous_id)
  letI : IsUnital B := ⟨⟨⟨p, hp.isIdempotentElem.eq, hp.isIdempotentElem.eq⟩,
    fun x => ⟨Subtype.ext x.property.1, Subtype.ext x.property.2⟩⟩⟩
  letI : NormedRing B := IsUnital.toNormedRing
  letI : Algebra ℂ B := Algebra.ofModule smul_mul_assoc mul_smul_comm
  exact
    { toNormedRing := inferInstance
      toStarRing := inferInstance
      toCompleteSpace := hclosed.completeSpace_coe
      norm_mul_self_le := fun x => (CStarRing.norm_star_mul_self (x := (x : A))).symm.le
      toNormedAlgebra := { norm_smul_le := norm_smul_le }
      toStarModule := inferInstance }

/-- Theorem 1.1 for unital inclusions implies the general case: compress the ambient algebra
to the corner `1_M A 1_M`. -/
theorem complementation_of_unital (M : Type u) [CStarAlgebra M] :
    UnitalComplementation.{u, v} M → Complementation.{u, v} M := by
  intro h A _ ι P hP
  let p := ι 1
  have hp : IsStarProjection p := ⟨
    by change ι 1 * ι 1 = ι 1; rw [← map_mul, one_mul],
    by change star (ι 1) = ι 1; rw [← map_star, star_one]⟩
  let B := projectionCorner p hp
  let instB : CStarAlgebra B := projectionCornerCStar p hp
  let embed : M → B := fun m => ⟨ι m, by
    change ι 1 * ι m = ι m ∧ ι m * ι 1 = ι m
    rw [← map_mul, ← map_mul, one_mul, mul_one]
    exact ⟨rfl, rfl⟩⟩
  have hunit : embed 1 = 1 :=
    (mul_one (embed 1)).symm.trans (Subtype.ext (1 : B).property.1)
  let j : M →⋆ₐ[ℂ] B :=
    { toFun := embed
      map_one' := hunit
      map_zero' := Subtype.ext (map_zero ι)
      map_add' := fun m n => Subtype.ext (map_add ι m n)
      map_mul' := fun m n => Subtype.ext (map_mul ι m n)
      map_star' := fun m => Subtype.ext (map_star ι m)
      commutes' := fun z => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact (Subtype.ext (map_smul ι z (1 : M))).trans
          (congrArg (fun b : B => z • b) hunit) }
  let P₀ := P.comp B.toNonUnitalSubalgebra.toSubmodule.subtypeL
  obtain ⟨E₀, hE₀, hnorm⟩ := h B j P₀ hP
  let S := ContinuousLinearMap.mulLeftRight ℂ A p p
  let C : A →L[ℂ] B := S.codRestrict B.toNonUnitalSubalgebra.toSubmodule fun x => by
    change p * (p * x * p) = p * x * p ∧ (p * x * p) * p = p * x * p
    constructor
    · rw [← mul_assoc p (p * x) p, ← mul_assoc p p x, hp.isIdempotentElem.eq]
    · rw [mul_assoc (p * x) p p, hp.isIdempotentElem.eq]
  refine ⟨E₀.comp C, fun m => ?_, ?_⟩
  · have hc : C (ι m) = j m := Subtype.ext (by
      change ι 1 * ι m * ι 1 = ι m
      rw [← map_mul, ← map_mul, one_mul, mul_one])
    exact congrArg E₀ hc |>.trans (hE₀ m)
  · have hp_le := IsStarProjection.norm_le p hp
    have hC : ‖C‖ ≤ 1 := by
      refine C.opNorm_le_bound zero_le_one fun x => ?_
      change ‖S x‖ ≤ 1 * ‖x‖
      exact S.le_of_opNorm_le
        ((ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℂ A p p).trans
          (by simpa using mul_le_mul hp_le hp_le (norm_nonneg p) zero_le_one)) x
    exact (ContinuousLinearMap.opNorm_comp_le E₀ C).trans
      (by simpa using mul_le_mul hnorm hC (norm_nonneg C) zero_le_one)

end

end BoundedProjection
