import BoundedProjection.Basic.Group
import OAI.Analysis.BoundedHochschild.PositiveCompleteAdditivity
import OAI.Analysis.BoundedHochschild.SeparablePrimitives
import OAI.Analysis.TracialCohomology.FinitePaths

/-!
# The Liouville theorem

Theorem 2.1, from the walk tests for type II₁ algebras and the Liouville theorem of the OpenAI
library, and the 2-norm continuity of normal maps on bounded sets.
-/

open scoped Topology ENNReal NNReal BigOperators CStarAlgebra ComplexOrder
open Filter MeasureTheory
open OAI.BoundedHochschild

namespace BoundedProjection

universe u v w

noncomputable section

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

private def positiveTrace {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
    (τ : FaithfulNormalTrace M) : M →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ τ.toCLM.toLinearMap fun a ha => by
    obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    exact τ.nonneg b

private theorem positiveTrace_norm {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
    (τ : FaithfulNormalTrace M) (a : M) : ‖(positiveTrace τ).toPreGNS a‖ = l2norm M τ a := by
  rw [PositiveLinearMap.preGNS_norm_def, PositiveLinearMap.ofPreGNS_toPreGNS]
  rfl

private theorem positiveTrace_inPredual {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
    (τ : FaithfulNormalTrace M) : TraceInPredual (predualEquiv M) (positiveTrace τ) := by
  obtain ⟨z, hz⟩ := exists_predual_of_isNormalFunctional M τ.toCLM τ.normal
  exact ⟨z, fun a => DFunLike.congr_fun hz a⟩

private theorem hasPreadjoint_of_isNormalMap {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
    (T : M →L[ℂ] M) (hT : IsNormalMap T) : HasPreadjoint (predualEquiv M) T := by
  intro z
  obtain ⟨w, hw⟩ := exists_predual_of_isNormalFunctional M ((predualFunctional M z).comp T)
    ((isNormalMap_iff M T).mp hT z)
  exact ⟨w, fun a => (starRingEnd ℂ).injective (DFunLike.congr_fun hw a)⟩

/-- A bounded normal map is strong*-continuous on bounded sets [Ake67, Corollary III.10], and on
bounded sets the strong* topology is given by the 2-norm [Bla06, III.2.5.21–22]. -/
theorem normal_l2ContOnBounded {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
    (τ : FaithfulNormalTrace M) (T : M →L[ℂ] M) (hT : IsNormalMap T) : L2ContOnBounded M τ T := by
  intro r ε hε
  simpa only [positiveTrace_norm] using
    normal_two_norm_modulus (predualEquiv M) (positiveTrace τ)
      (OAI.HochschildSakai.mul_hasPreadjoint (predualEquiv M))
      (positiveTrace_inPredual τ) τ.trace τ.faithful τ.map_one
      T (hasPreadjoint_of_isNormalMap T hT) r ε hε

private theorem positiveTrace_inOtherPredual {M X : Type u} [CStarAlgebra M] [WStarAlgebra M]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (τ : FaithfulNormalTrace M) (e : StrongDual ℂ X ≃ₗᵢ⋆[ℂ] M) :
    TraceInPredual e (positiveTrace τ) := by
  open KadisonRingrose in
  apply positive_normal_of_completelyAdditive e
  apply normal_completelyAdditive (predualEquiv M)
  exact (OAI.HochschildNormalPart.mem_normalDual (predualEquiv M) _).mpr
    (positiveTrace_inPredual τ)

private theorem noAbelianCorners_of_typeII₁ {M : Type u} [CStarAlgebra M]
    (hII : IsTypeII₁ M) : OAI.PopaTypeII.NoAbelianCorners M := by
  classical
  intro p hp hp0
  by_contra! hcomm
  apply hp0 (hII.2 p ⟨hp, ?_⟩)
  intro a b
  exact congrArg (fun x : OAI.PopaCorner.algebra hp => (x : M))
    (hcomm (OAI.PopaCorner.compress hp a) (OAI.PopaCorner.compress hp b)).eq

open OAI.HochschildWalk OAI.HochschildRare OAI.HochschildLiouville OAI.TracialUltrapower

/-- Theorem 2.1 [Ope26, Theorems 2.1 and 3.3]: a countably supported probability measure
`μ = Σ wₖ δ_{uₖ}` on `U(M)` with the Liouville property. -/
theorem exists_liouville_measure {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
    (hII : IsTypeII₁ M) (hsep : HasSeparablePredual M) (τ : FaithfulNormalTrace M) :
    ∃ (w : ℕ → ℝ) (u : ℕ → unitary M), (∀ k, 0 ≤ w k) ∧ HasSum w 1 ∧ LiouvilleProperty M τ w u := by
  obtain ⟨X, _, _, _, _, ⟨e⟩⟩ := hsep
  let t := positiveTrace τ
  have ht : TraceInPredual e t := positiveTrace_inOtherPredual τ e
  have h1 : t 1 = 1 := τ.map_one
  have htr : ∀ a b : M, t (a * b) = t (b * a) := τ.trace
  have hf : ∀ a : M, t (star a * a) = 0 → a = 0 := τ.faithful
  obtain ⟨v, hv⟩ := exists_dense_unitary_base e t (OAI.HochschildSakai.mul_hasPreadjoint e) ht
  have hpaths := OAI.PopaCenter.produced_finite_paths e t ht htr hf h1
    (noAbelianCorners_of_typeII₁ hII)
  obtain ⟨label, hbase, htests⟩ := exists_label_of_finite_paths t hpaths v
  let ρ : WalkGroup →* unitary M := FreeGroup.lift label
  refine ⟨walkWeights, fun k => ρ (walkEnum k), walkWeights_nonneg, walkWeights_sum, ?_⟩
  intro T hT hh
  have hseq : BallSequential t.toPreGNS T := by
    apply (ballSequential_iff_modulus t.toPreGNS T).mpr
    intro r ε hε
    simpa only [t, positiveTrace_norm] using hT r ε hε
  have hharm (a : M) : ∫ g, T (a * (ρ g : M)) * (ρ g⁻¹ : M) ∂walkLaw = T a := by
    have hb (k : ℕ) :
        ‖T (a * (ρ (walkEnum k) : M)) * (ρ (walkEnum k)⁻¹ : M)‖ ≤ ‖T‖ * ‖a‖ := by
      rw [CStarRing.norm_mul_coe_unitary]
      exact (T.le_opNorm _).trans_eq (by rw [CStarRing.norm_mul_coe_unitary])
    rw [← walkLaw_eq_atomic,
      integral_atomicLaw walkWeights walkWeights_nonneg walkWeights_sum.summable walkEnum _ _ hb]
    convert (hh a).tsum_eq using 1
    apply tsum_congr
    intro k
    rw [← algebraMap_smul ℝ (walkWeights k), map_inv]
    rfl
  refine multiplier_of_walk t h1 htr hf ρ T walkLaw hseq walkLaw_symmetric
    time stages_time_atTop (finite_tests_freeMoments _ htests)
    (hilbertD_harmonic t h1 ρ T walkLaw hharm) ?_
  intro u
  obtain ⟨j, hj⟩ := hv u
  refine ⟨fun k => FreeGroup.of (Sum.inl (j k)), fun k => (base_atom_pos (j k)).ne', ?_⟩
  simpa only [ρ, FreeGroup.lift_apply_of, hbase] using hj

end

end BoundedProjection
