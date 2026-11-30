module

public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.LocallyConvex.WeakDual

/-!
# Weak* topology of a W*-algebra

A predual chosen once and for all, the weak* topology it induces, normal maps and normal
functionals, and the compactness and convergence facts used later.
-/

open scoped Topology
open Filter Topology

set_option linter.style.haveILetI false

@[expose] public section

namespace BoundedProjection

universe u v w

noncomputable section

variable (M : Type u) [CStarAlgebra M] [WStarAlgebra M]

/-- A predual of `M`, chosen once and for all from `WStarAlgebra.exists_predual`. -/
def Predual : Type u := Classical.choose (WStarAlgebra.exists_predual (M := M))

instance : NormedAddCommGroup (Predual M) :=
  Classical.choose (Classical.choose_spec (WStarAlgebra.exists_predual (M := M)))

instance : NormedSpace ℂ (Predual M) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (WStarAlgebra.exists_predual (M := M))))

instance : CompleteSpace (Predual M) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (WStarAlgebra.exists_predual (M := M)))))

def predualEquiv : StrongDual ℂ (Predual M) ≃ₗᵢ⋆[ℂ] M :=
  Classical.choice (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (WStarAlgebra.exists_predual (M := M))))))

private def toWeakPredual (a : M) : WeakDual ℂ (Predual M) :=
  StrongDual.toWeakDual ((predualEquiv M).symm a)

set_option warn.classDefReducibility false in
/-- The weak* topology σ(M, M_*), induced from `WeakDual ℂ (Predual M)` through
`predualEquiv`. -/
def weakStar : TopologicalSpace M :=
  TopologicalSpace.induced (fun a => StrongDual.toWeakDual ((predualEquiv M).symm a)) inferInstance

/-- The normal functional attached to `ξ ∈ M_*`: `a ↦ conj ((predualEquiv M).symm a ξ)`.
It is ℂ-linear because `predualEquiv` is conjugate-linear. -/
def predualFunctional (ξ : Predual M) : M →L[ℂ] ℂ :=
  ({ toFun := fun a => starRingEnd ℂ ((predualEquiv M).symm a ξ)
     map_add' := by intro a b; simp
     map_smul' := by intro z a; rw [map_smulₛₗ]; simp [smul_eq_mul] } : M →ₗ[ℂ] ℂ).mkContinuous
      ‖ξ‖ <| by
    intro a
    simpa [mul_comm] using ((predualEquiv M).symm a).le_opNorm ξ

@[simp]
theorem predualFunctional_apply (ξ : Predual M) (a : M) :
    predualFunctional M ξ a = starRingEnd ℂ ((predualEquiv M).symm a ξ) := rfl

@[simp]
theorem predualFunctional_add (ξ η : Predual M) :
    predualFunctional M (ξ + η) = predualFunctional M ξ + predualFunctional M η := by
  ext a
  simp

@[simp]
theorem predualFunctional_smul (z : ℂ) (ξ : Predual M) :
    predualFunctional M (z • ξ) = (starRingEnd ℂ z) • predualFunctional M ξ := by
  ext a
  simp [smul_eq_mul]

/-- A map is normal if it is weak*-continuous; the definition is applied to linear maps. -/
def IsNormalMap {M : Type u} {N : Type v} [CStarAlgebra M] [WStarAlgebra M]
    [CStarAlgebra N] [WStarAlgebra N] (f : M → N) : Prop :=
  Continuous[weakStar M, weakStar N] f

/-- A functional is normal if it is weak*-continuous; the definition is applied to linear
functionals. -/
def IsNormalFunctional (f : M → ℂ) : Prop := Continuous[weakStar M, inferInstance] f

private theorem isEmbedding_toWeakPredual :
    @IsEmbedding M (WeakDual ℂ (Predual M)) (weakStar M) _ (toWeakPredual M) :=
  (StrongDual.toWeakDual.injective.comp (predualEquiv M).symm.injective).isEmbedding_induced

theorem t2_weakStar : @T2Space M (weakStar M) := by
  letI := weakStar M
  exact (isEmbedding_toWeakPredual M).t2Space

@[simp]
private theorem preimage_weakDual_closedBall (r : ℝ) :
    (toWeakPredual M) ⁻¹' (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 r) =
      Metric.closedBall (0 : M) r := by
  ext a
  simp [toWeakPredual, Metric.mem_closedBall, dist_zero_right]

theorem isCompact_closedBall_weakStar (r : ℝ) :
    @IsCompact M (weakStar M) (Metric.closedBall (0 : M) r) := by
  letI := weakStar M
  rw [← preimage_weakDual_closedBall M r]
  exact (isEmbedding_toWeakPredual M).isInducing.isCompact_preimage'
    (WeakDual.isCompact_closedBall 0 r) (fun a _ => by
      obtain ⟨b, hb⟩ := (StrongDual.toWeakDual.surjective.comp (predualEquiv M).symm.surjective) a
      exact ⟨b, hb⟩)

theorem isClosed_closedBall_weakStar (r : ℝ) :
    IsClosed[weakStar M] (Metric.closedBall (0 : M) r) := by
  letI := weakStar M
  letI := t2_weakStar M
  exact (isCompact_closedBall_weakStar M r).isClosed

private theorem weakStar_eq_iInf :
    weakStar M =
      ⨅ ξ : Predual M, TopologicalSpace.induced (predualFunctional M ξ) inferInstance := by
  change TopologicalSpace.induced (toWeakPredual M)
    (TopologicalSpace.induced (fun (a : WeakDual ℂ (Predual M)) ξ => a ξ) Pi.topologicalSpace) = _
  rw [induced_compose, induced_to_pi]
  congr 1
  funext ξ
  let t : TopologicalSpace ℂ := inferInstance
  have hc : TopologicalSpace.induced (starRingEnd ℂ) t = t :=
    Complex.conjCLE.toHomeomorph.isInducing.eq_induced.symm
  rw [show (⇑(predualFunctional M ξ) : M → ℂ) =
    (starRingEnd ℂ) ∘ (fun a => toWeakPredual M a ξ) from rfl,
    ← induced_compose, hc]
  rfl

theorem predualFunctional_isNormal (ξ : Predual M) :
    IsNormalFunctional M (predualFunctional M ξ) := by
  rw [IsNormalFunctional, weakStar_eq_iInf]
  exact continuous_iInf_dom (i := ξ) continuous_induced_dom

private theorem continuous_weakStar_iff {X : Type v} [TopologicalSpace X] (f : X → M) :
    Continuous[inferInstance, weakStar M] f ↔
      ∀ ξ, Continuous (fun x => predualFunctional M ξ (f x)) := by
  rw [weakStar_eq_iInf, continuous_iInf_rng]
  exact forall_congr' fun _ => continuous_induced_rng

theorem continuous_add_weakStar :
    @ContinuousAdd M (weakStar M) inferInstance := by
  letI := weakStar M
  constructor
  apply (continuous_weakStar_iff M _).2
  intro ξ
  simp only [map_add]
  exact Continuous.add (f := fun x : M × M => predualFunctional M ξ x.1)
    (g := fun x : M × M => predualFunctional M ξ x.2)
    ((predualFunctional_isNormal M ξ).comp continuous_fst)
    ((predualFunctional_isNormal M ξ).comp continuous_snd)

theorem continuous_const_smul_weakStar (c : ℂ) :
    Continuous[weakStar M, weakStar M] (fun a : M => c • a) := by
  letI := weakStar M
  apply (continuous_weakStar_iff M _).2
  intro ξ
  simp only [map_smul]
  exact Continuous.const_smul (g := fun a => predualFunctional M ξ a)
    (predualFunctional_isNormal M ξ) c

theorem tendsto_weakStar_iff {ι : Type v} {f : ι → M} {l : Filter ι} {a : M} :
    Tendsto f l (@nhds M (weakStar M) a) ↔
      ∀ ξ, Tendsto (fun i => predualFunctional M ξ (f i)) l (𝓝 (predualFunctional M ξ a)) := by
  rw [weakStar_eq_iInf]
  simp only [nhds_iInf, nhds_induced, tendsto_iInf, tendsto_comap_iff,
    Function.comp_def]

theorem isNormalMap_iff {N : Type v} [CStarAlgebra N] [WStarAlgebra N] (f : N → M) :
    IsNormalMap f ↔ ∀ ξ, IsNormalFunctional N (predualFunctional M ξ ∘ f) := by
  letI := weakStar N
  exact continuous_weakStar_iff M f

theorem ext_predual {a b : M}
    (h : ∀ ξ, predualFunctional M ξ a = predualFunctional M ξ b) : a = b := by
  apply (predualEquiv M).symm.injective
  ext ξ
  exact (starRingEnd ℂ).injective (h ξ)

theorem norm_le_of_predual {a : M} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ξ, ‖predualFunctional M ξ a‖ ≤ C * ‖ξ‖) : ‖a‖ ≤ C := by
  rw [← (predualEquiv M).symm.norm_map a]
  exact ((predualEquiv M).symm a).opNorm_le_bound hC fun ξ => by simpa using h ξ

theorem norm_predualFunctional_apply_le (ξ : Predual M) (a : M) :
    ‖predualFunctional M ξ a‖ ≤ ‖ξ‖ * ‖a‖ := by
  simpa [mul_comm] using ((predualEquiv M).symm a).le_opNorm ξ

theorem exists_of_conjLinear (c : Predual M → ℂ) (hadd : ∀ ξ η, c (ξ + η) = c ξ + c η)
    (hsmul : ∀ (z : ℂ) ξ, c (z • ξ) = (starRingEnd ℂ) z * c ξ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ ξ, ‖c ξ‖ ≤ C * ‖ξ‖) :
    ∃ a : M, (∀ ξ, predualFunctional M ξ a = c ξ) ∧ ‖a‖ ≤ C := by
  let d : StrongDual ℂ (Predual M) :=
    ({ toFun := fun ξ => starRingEnd ℂ (c ξ)
       map_add' := by intro ξ η; simp [hadd]
       map_smul' := by intro z ξ; simp [hsmul, smul_eq_mul] } : Predual M →ₗ[ℂ] ℂ).mkContinuous C
      (fun ξ => by simpa using hb ξ)
  refine ⟨predualEquiv M d, fun ξ => ?_, ?_⟩
  · simp [d]
  · rw [(predualEquiv M).norm_map]
    exact d.opNorm_le_bound hC fun ξ => by simpa [d] using hb ξ

theorem exists_tendsto_ultrafilter {ι : Type v} (U : Ultrafilter ι) (f : ι → M) (C : ℝ)
    (hf : ∀ i, ‖f i‖ ≤ C) : ∃ a, ‖a‖ ≤ C ∧ Tendsto f U (@nhds M (weakStar M) a) := by
  letI := weakStar M
  have hm : Metric.closedBall (0 : M) C ∈ U.map f :=
    Ultrafilter.mem_map.mpr (Filter.Eventually.of_forall fun i => by simpa using hf i)
  obtain ⟨a, ha, hlim⟩ := (isCompact_closedBall_weakStar M C).ultrafilter_le_nhds' (U.map f) hm
  exact ⟨a, by simpa using ha, hlim⟩

theorem tendsto_weakStar_unique {ι : Type v} {l : Filter ι} [l.NeBot] {f : ι → M} {a b : M}
    (ha : Tendsto f l (@nhds M (weakStar M) a))
    (hb : Tendsto f l (@nhds M (weakStar M) b)) : a = b := by
  letI := weakStar M
  letI := t2_weakStar M
  exact tendsto_nhds_unique ha hb

theorem exists_predual_of_isNormalFunctional (ψ : M →L[ℂ] ℂ) (h : IsNormalFunctional M ψ) :
    ∃ ξ : Predual M, ψ = predualFunctional M ξ := by
  let eval : Predual M →ₛₗ[starRingEnd ℂ] (M →ₗ[ℂ] ℂ) :=
    { toFun := fun ξ => (predualFunctional M ξ).toLinearMap
      map_add' := by intro ξ η; ext a; simp
      map_smul' := by intro z ξ; ext a; simp [predualFunctional_smul] }
  have hspan : ψ.toLinearMap ∈ Submodule.span ℂ (Set.range eval) := by
    apply (LinearMap.mem_span_iff_continuous _).2
    change Continuous[⨅ ξ : Predual M, TopologicalSpace.induced
      (predualFunctional M ξ) inferInstance, inferInstance] ψ
    rw [← weakStar_eq_iInf]
    exact h
  have hle : Submodule.span ℂ (Set.range eval) ≤ LinearMap.range eval :=
    Submodule.span_le.mpr fun _ ⟨ξ, hξ⟩ => ⟨ξ, hξ⟩
  obtain ⟨ξ, hξ⟩ := hle hspan
  exact ⟨ξ, ContinuousLinearMap.coe_injective hξ.symm⟩

end

end BoundedProjection
