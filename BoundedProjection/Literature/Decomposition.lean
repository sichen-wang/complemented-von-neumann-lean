import BoundedProjection.Basic.Cluster
import BoundedProjection.Literature.Bridge
import OAI.Analysis.BoundedHochschild.CountableColumnRegrouping
import OAI.Analysis.BoundedHochschild.HomogeneousCornerTransport
import OAI.Analysis.BoundedHochschild.MinimalFactors

/-!
# Structure of von Neumann algebras

Type decompositions, proper subprojections and Cuntz pairs, from the central cuts and partial
isometries of the OpenAI library.
-/

open scoped Topology ENNReal NNReal BigOperators CStarAlgebra ComplexOrder
open Filter

namespace BoundedProjection

universe u v w

noncomputable section

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

open OAI.HochschildCorners
open OAI.BoundedHochschild.KadisonRingrose
open OAI.BoundedHochschild.CentralCorner (compressMap compressMap_mul)

variable {A : Type u} [CStarAlgebra A]

private theorem central_one_sub {p : A} (hc : IsCentral A p) : IsCentral A (1 - p) := by
  intro a
  simp only [sub_mul, mul_sub, one_mul, mul_one, hc a]

private def centralCutEquiv {p : A} (hp : IsStarProjection p) (hc : IsCentral A p) :
    A ≃⋆ₐ[ℂ] Corner p hp × Corner (1 - p) hp.one_sub where
  toFun a := (compressMap p hp hc a, compressMap (1 - p) hp.one_sub (central_one_sub hc) a)
  invFun ab := (ab.1 : A) + (ab.2 : A)
  left_inv a := by
    change p * a + (1 - p) * a = a
    rw [← add_mul, add_sub_cancel, one_mul]
  right_inv := by
    rintro ⟨a, b⟩
    have hb : p * (b : A) = 0 := by
      have hs := b.property.1
      rw [sub_mul, one_mul] at hs
      exact sub_eq_self.mp hs
    apply Prod.ext
    · apply Subtype.ext
      change p * ((a : A) + (b : A)) = (a : A)
      rw [mul_add, a.property.1, hb, add_zero]
    · apply Subtype.ext
      change (1 - p) * ((a : A) + (b : A)) = (b : A)
      rw [mul_add, sub_mul, one_mul, a.property.1, sub_self, zero_add, b.property.1]
  map_add' a b := Prod.ext (map_add _ a b) (map_add _ a b)
  map_mul' a b := Prod.ext (compressMap_mul p hp hc a b)
    (compressMap_mul (1 - p) hp.one_sub (central_one_sub hc) a b)
  map_smul' c a := Prod.ext (map_smul _ c a) (map_smul _ c a)
  map_star' a := by
    apply Prod.ext
    · apply Subtype.ext
      change p * star a = star (p * a)
      rw [star_mul, hp.isSelfAdjoint.star_eq, hc (star a)]
    · apply Subtype.ext
      change (1 - p) * star a = star ((1 - p) * a)
      rw [star_mul, hp.one_sub.isSelfAdjoint.star_eq, central_one_sub hc (star a)]

private def cornerBundle {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {p : A} (hp : IsStarProjection p)
    (e : StrongDual ℂ X ≃ₗᵢ⋆[ℂ] A) : WStarBundle.{u} where
  carrier := Corner p hp
  wstar := OAI.BoundedHochschild.CentralCorner.wstar p hp e

private theorem properlyInfinite_iff_noFiniteCentralSummand :
    IsProperlyInfinite A ↔ NoFiniteCentralSummand A := by
  classical
  constructor
  · intro h p hp hc hfinite
    by_contra hp0
    obtain ⟨v, hin, hout⟩ := h p hp hc hp0
    have hv : v * (1 - p) = 0 := by
      apply (CStarRing.star_mul_self_eq_zero_iff _).mp
      rw [star_mul, hp.one_sub.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc (star v),
        hin, mul_sub, mul_one, hp.isIdempotentElem.eq, sub_self, mul_zero]
    rw [mul_sub, mul_one, sub_eq_zero] at hv
    exact hout ((finiteCorner_iff p hp).mpr hfinite v
      ((hc v).trans hv.symm) hv.symm hin)
  · intro h p hp hc hp0
    by_contra! hv
    exact hp0 (h p hp hc ((finiteCorner_iff p hp).mp (fun v _ _ => hv v)))

private theorem isTypeI_of_typeICentralSummand {p : A} (hp : IsStarProjection p)
    (hc : IsCentral A p) (hI : OAI.FinitePathMain.TypeICentralSummand p) :
    IsTypeI (Corner p hp) := by
  intro z hz hzc hz0
  have hzM := corner_projection_coe p hp hz
  have hzCentral := centralCorner_central hp hc z hzc
  obtain ⟨f, hf, hfz, hf0⟩ := hI.2 (z : A) ⟨hzM, hzCentral⟩
    (corner_projection_le p hp hz) (fun h => hz0 (Subtype.ext h))
  have hfp := hfz.trans (corner_projection_le p hp hz)
  exact ⟨projectionInCorner hp hf.1 hfp, projectionInCorner_abelian hp hf hfp,
    fun h => hf0 (congrArg Subtype.val h), Subtype.ext ((hf.1.le_iff_mul_eq_left hzM).mp hfz)⟩

/-- Every von Neumann algebra is the direct sum of a finite and a properly infinite one
[Bla06, III.1.4.1]. -/
theorem finite_properlyInfinite_decomposition (M : Type u) [CStarAlgebra M] [WStarAlgebra M] :
    ∃ (M₁ M₂ : WStarBundle.{u}),
      IsFiniteW M₁ ∧ IsProperlyInfinite M₂ ∧ Nonempty (M ≃⋆ₐ[ℂ] M₁ × M₂) := by
  let e := predualEquiv M
  obtain ⟨p, hp, hc, hfin, hno⟩ := exists_finite_central_cut_noFiniteSummand e
  exact ⟨cornerBundle hp e, cornerBundle hp.one_sub e, hfin,
    properlyInfinite_iff_noFiniteCentralSummand.mpr hno, ⟨centralCutEquiv hp hc⟩⟩

/-- Type decomposition of a finite von Neumann algebra with separable predual
[Bla06, III.1.4.6–7]; central summands inherit separability of the predual. -/
theorem typeI_typeII₁_decomposition (M : Type u) [CStarAlgebra M] [WStarAlgebra M]
    (hfin : IsFiniteW M) (hsep : HasSeparablePredual M) :
    ∃ (N₁ N₂ : WStarBundle.{u}), IsFiniteW N₁ ∧ IsTypeI N₁ ∧ IsTypeII₁ N₂ ∧
      HasSeparablePredual N₂ ∧ Nonempty (M ≃⋆ₐ[ℂ] N₁ × N₂) := by
  obtain ⟨X, _, _, _, hX, ⟨e⟩⟩ := hsep
  letI : TopologicalSpace.SeparableSpace X := hX
  obtain ⟨p, hp, hc, hI, hno, _⟩ := exists_typeI_central_cut e
  have hfinite (q : M) (hq : IsStarProjection q) : IsFiniteW (Corner q hq) :=
    (finiteCorner_iff q hq).mp (finiteCorner_of_finiteAlgebra hfin q hq)
  refine ⟨cornerBundle hp e, cornerBundle hp.one_sub e, hfinite p hp,
    isTypeI_of_typeICentralSummand hp hc hI, ⟨hfinite (1 - p) hp.one_sub, ?_⟩, ?_,
    ⟨centralCutEquiv hp hc⟩⟩
  · intro r hr
    by_contra hr0
    obtain ⟨a, b, hab⟩ := hno r hr.1 hr0
    exact hab (popa_abelian_of_finitePath (show OAI.FinitePathMain.AbelianProjection r from hr) a b)
  · refine ⟨CornerPredual (1 - p) hp.one_sub e, inferInstance, inferInstance, inferInstance, ?_,
      ⟨cornerPredualEquiv (1 - p) hp.one_sub e⟩⟩
    let S := OAI.BoundedHochschild.WeakSubspace.preannihilator (weakCorner (1 - p) hp.one_sub e)
    exact (Submodule.Quotient.mk_surjective S).denseRange.separableSpace S.mkQL.continuous

/-- A projection whose corner is not commutative has a nonzero proper subprojection: a
W*-algebra is an AW*-algebra, the norm-closed span of its projections [Bla06, III.1.8], so a
projection `e` without proper subprojections has `e M e = ℂ e`. -/
theorem exists_proper_subprojection {M : Type u} [CStarAlgebra M] [WStarAlgebra M] (e : M)
    (he : IsStarProjection e) (hna : ¬ IsAbelianProjection M e) :
    ∃ f : M, IsStarProjection f ∧ f * e = f ∧ f ≠ 0 ∧ f ≠ e := by
  classical
  by_contra! h
  apply hna
  apply OAI.HochschildMinimalFactor.abelian_of_minimal (predualEquiv M) he
  intro f hf hfe
  by_cases hf0 : f = 0
  · exact Or.inl hf0
  · exact Or.inr (h f hf ((hf.le_iff_mul_eq_left he).mp hfe) hf0)

/-- A properly infinite von Neumann algebra contains two isometries with orthogonal ranges
summing to 1 [Bla06, III.1.3.5]. -/
theorem exists_cuntz_pair (M : Type u) [CStarAlgebra M] [WStarAlgebra M]
    (h : IsProperlyInfinite M) :
    ∃ s₁ s₂ : M, star s₁ * s₁ = 1 ∧ star s₂ * s₂ = 1 ∧ s₁ * star s₁ + s₂ * star s₂ = 1 := by
  obtain ⟨v, hi, _, hs⟩ := exists_properlyInfinite_matrix_columns (predualEquiv M)
    (properlyInfinite_iff_noFiniteCentralSummand.mp h) 2
  exact ⟨v 0, v 1, hi 0, hi 1,
    by simpa only [Fin.sum_univ_two, OAI.HochschildComparison.PartialIso.final] using hs⟩

end

end BoundedProjection
