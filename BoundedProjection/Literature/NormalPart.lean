import BoundedProjection.Basic.Group
import OAI.Analysis.BoundedHochschild.NormalOperators
import OAI.Analysis.Commutator.KaplanskyStarHomNet

/-!
# Normal parts

The normal part of a bounded functional on a W*-algebra, built from the scalar normal part of
the OpenAI library.
-/

open scoped Topology ENNReal NNReal BigOperators CStarAlgebra ComplexOrder
open Filter

namespace BoundedProjection

universe u v w

noncomputable section

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

open OAI.HochschildNormalPart
open scoped InnerProductSpace

private theorem mem_normalDual_iff_isNormalFunctional (M : Type u)
    [CStarAlgebra M] [WStarAlgebra M] (ψ : StrongDual ℂ M) :
    ψ ∈ normalDual (predualEquiv M) ↔ IsNormalFunctional M ψ := by
  rw [mem_normalDual]
  constructor
  · rintro ⟨ξ, hξ⟩
    have h : ψ = predualFunctional M ξ := ContinuousLinearMap.ext hξ
    rw [h]
    exact predualFunctional_isNormal M ξ
  · intro h
    obtain ⟨ξ, rfl⟩ := exists_predual_of_isNormalFunctional M ψ h
    exact ⟨ξ, fun _ => rfl⟩

private theorem scalarNormalPart_contract {M X : Type u} [CStarAlgebra M]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (e : StrongDual ℂ X ≃ₗᵢ⋆[ℂ] M) (ψ : StrongDual ℂ M) :
    ‖scalarNormalPart e ψ‖ ≤ ‖ψ‖ := by
  classical
  let m := functionalModel ψ
  let ρ := m.representation
  let Q := normalProjection e ρ
  have hQ : Q ∈ Set.centralizer (Set.centralizer (Set.range ρ)) := by
    intro T hT
    exact (normalProjection_commutant e ρ T
      (fun a => (hT (ρ a) ⟨a, rfl⟩).symm)).symm
  have hsQ : IsSelfAdjoint Q := isSelfAdjoint_starProjection (normalVectors e ρ)
  have hnQ : ‖Q‖ ≤ 1 := Submodule.starProjection_norm_le _
  let b := OAI.Kadison.Kaplansky.starHomNet ρ Q hQ hsQ hnQ
  have hb (j : Finset m.H × ℕ) : ‖b j‖ ≤ 1 :=
    (OAI.Kadison.Kaplansky.starHomNet_spec ρ Q hQ hsQ hnQ j).1
  have ht : Tendsto (fun j => ρ (b j) m.rightVector) atTop (𝓝 (Q m.rightVector)) :=
    OAI.Kadison.Kaplansky.starHomNet_tendsto ρ Q hQ hsQ hnQ m.rightVector
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ψ)
  intro a
  have hnormal : scalarNormalPart e ψ a = ⟪m.leftVector, ρ a (Q m.rightVector)⟫_ℂ := rfl
  have hvalue (j : Finset m.H × ℕ) :
      ψ (a * b j) = ⟪m.leftVector, ρ a (ρ (b j) m.rightVector)⟫_ℂ := by
    calc
      ψ (a * b j) = coefficient ρ m.leftVector m.rightVector (a * b j) :=
        congrArg (fun g : StrongDual ℂ M => g (a * b j)) m.realizes.symm
      _ = _ := by simp [map_mul]
  let f := (innerSL ℂ m.leftVector).comp (ρ a)
  have hlim := (f.continuous.tendsto (Q m.rightVector)).comp ht
  change Tendsto (fun j => ⟪m.leftVector, ρ a (ρ (b j) m.rightVector)⟫_ℂ)
    atTop (𝓝 ⟪m.leftVector, ρ a (Q m.rightVector)⟫_ℂ) at hlim
  simp only [← hvalue, ← hnormal] at hlim
  apply le_of_tendsto' hlim.norm
  intro j
  calc
    ‖ψ (a * b j)‖ ≤ ‖ψ‖ * ‖a * b j‖ := ψ.le_opNorm _
    _ ≤ ‖ψ‖ * (‖a‖ * ‖b j‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ ‖ψ‖ * ‖a‖ := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (hb j)

/-- Normal parts [Tak58, Theorem 3; Bla06, III.5.2]: there is a central projection `z` in the
bidual `M**` such that `ψ(z ·)` is normal for every `ψ ∈ M*` and equals `ψ` when `ψ` is normal.
Since `z` is a central projection, `ψ ↦ ψ_n = ψ(z ·)` is a contractive linear projection onto the
normal functionals that commutes with multiplication by elements of `M` on either side, (3.1). -/
theorem exists_normalPart (M : Type u) [CStarAlgebra M] [WStarAlgebra M] :
  ∃ π : (M →L[ℂ] ℂ) →ₗ[ℂ] (M →L[ℂ] ℂ),
    (∀ ψ, IsNormalFunctional M (π ψ)) ∧
    (∀ (ψ : M →L[ℂ] ℂ), IsNormalFunctional M ψ → π ψ = ψ) ∧
    (∀ ψ, ‖π ψ‖ ≤ ‖ψ‖) ∧
    (∀ ψ (a : M), π (ψ.comp (ContinuousLinearMap.mul ℂ M a))
                    = (π ψ).comp (ContinuousLinearMap.mul ℂ M a)) ∧
    (∀ ψ (a : M), π (ψ.comp ((ContinuousLinearMap.mul ℂ M).flip a))
                    = (π ψ).comp ((ContinuousLinearMap.mul ℂ M).flip a)) := by
  let e := predualEquiv M
  refine ⟨(scalarNormalPart e).toLinearMap, ?_, ?_, scalarNormalPart_contract e, ?_, ?_⟩
  · intro ψ
    exact (mem_normalDual_iff_isNormalFunctional M _).1 (scalarNormalPart_mem e ψ)
  · intro ψ h
    exact scalarNormalPart_fixes e ((mem_normalDual_iff_isNormalFunctional M ψ).2 h)
  · exact scalarNormalPart_comp_left e
  · exact scalarNormalPart_comp_right e

end

end BoundedProjection
