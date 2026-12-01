import BoundedProjection.Basic.Defs
import OAI.Analysis.BoundedHochschild.ProjectionDefectRigidity
import OAI.Analysis.BoundedHochschild.ProjectionModuleMaps
import OAI.Analysis.BoundedHochschild.NormalGNSConvergence

/-!
# Averaging over rows

The normal representation of a W*-algebra used throughout the proof of Theorem 3.3, and the
intertwining property of a minimal invariant family of operators under averaging over rows.
-/

namespace BoundedProjection.CS95

open OAI.BoundedHochschild.KadisonRingrose
open scoped Topology ComplexOrder InnerProductSpace CStarAlgebra BigOperators

noncomputable section

universe u v w

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

variable {N : Type u} {A : Type v} [CStarAlgebra N] [WStarAlgebra N] [CStarAlgebra A]

abbrev HN (M : Type u) [CStarAlgebra M] [WStarAlgebra M] :=
  NormalGNS (predualEquiv M)

abbrev sigmaN (M : Type u) [CStarAlgebra M] [WStarAlgebra M] :
    M →⋆ₐ[ℂ] (HN M →L[ℂ] HN M) :=
  normalGNSRepresentation (predualEquiv M)

section Rows

variable {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def IsMinimalRows (β : N →⋆ₐ[ℂ] (K →L[ℂ] K)) (F : Set (HN N →WOT[ℂ] K)) : Prop :=
  F.Nonempty ∧ IsClosed F ∧ Convex ℝ F ∧
  RepresentedRightAverageInvariant β (sigmaN N) F ∧
  ∀ G : Set (HN N →WOT[ℂ] K), G ⊆ F → G.Nonempty → IsClosed G →
    Convex ℝ G → RepresentedRightAverageInvariant β (sigmaN N) G → F ⊆ G

theorem tested_intertwining (β : N →⋆ₐ[ℂ] (K →L[ℂ] K))
    {F : Set (HN N →WOT[ℂ] K)} (hF : IsMinimalRows β F)
    {W : HN N →WOT[ℂ] K} (hW : W ∈ F) (B : K →L[ℂ] HN N)
    (hr : ∀ n : N, B.comp ((β n).comp W.toCLM) ∈ Set.range (sigmaN N)) :
    ∀ n : N, B.comp ((β n).comp W.toCLM) =
      (B.comp W.toCLM).comp (sigmaN N n) := by
  obtain ⟨_, hclosed, hconv, hinv, hmin⟩ := hF
  have hσ : Function.Injective (sigmaN N) :=
    normalGNSRepresentation_injective (predualEquiv N)
  let L := B.adjoint
  have hL : L.adjoint = B := ContinuousLinearMap.adjoint_adjoint B
  have hWcand : W ∈ factorCandidates (sigmaN N) β L ‖W.toCLM‖ := by
    apply mem_factorCandidates_of_range (sigmaN N) hσ β L le_rfl
    intro a
    change L.adjoint.comp ((β a).comp W.toCLM) ∈ Set.range (sigmaN N)
    simpa only [hL] using hr a
  obtain ⟨T, _, hT⟩ :=
    factorCandidates_realize (sigmaN N) hσ β L (norm_nonneg W.toCLM) hWcand
  have hmodule : ∀ a b : N, T (a * b) = T a * b := by
    apply right_module_of_projection_defects (predualEquiv N) T
    intro a p hp
    exact projection_defect_eq_zero (predualEquiv N) β L W.toCLM T hT
      (fun f hf => minimal_family_projection_norm (predualEquiv N) β F
        hclosed hconv hinv hmin W hW hf) a hp
  intro n
  have hn : T n = T 1 * n := by simpa only [one_mul] using hmodule 1 n
  calc
    B.comp ((β n).comp W.toCLM) = sigmaN N (T n) := by rw [hT, hL]
    _ = (sigmaN N (T 1)).comp (sigmaN N n) := by
      rw [hn, map_mul, ContinuousLinearMap.mul_def]
    _ = _ := by
      rw [hT, hL, map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

end Rows

end

end BoundedProjection.CS95
