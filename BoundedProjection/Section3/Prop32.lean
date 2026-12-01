import BoundedProjection.Section3.Lemma31
import BoundedProjection.Basic.SelfNorming
import BoundedProjection.Literature.Liouville
import BoundedProjection.Literature.Traces
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Proposition 3.2

An `M`-bimodular projection whose completely bounded norm is at most the norm of the given
projection.
-/

open scoped Topology ENNReal NNReal BigOperators CStarAlgebra ComplexOrder
open Filter

namespace BoundedProjection

universe u v w

noncomputable section

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

private def adjointMap {A : Type v} {M : Type u} [CStarAlgebra A] [CStarAlgebra M]
    (R : A →L[ℂ] M) : A →L[ℂ] M :=
  (starL ℂ : M ≃L⋆[ℂ] M).toContinuousLinearMap.comp
    (R.comp (starL ℂ : A ≃L⋆[ℂ] A).toContinuousLinearMap)

private theorem adjointMap_apply {A : Type v} {M : Type u} [CStarAlgebra A] [CStarAlgebra M]
    (R : A →L[ℂ] M) (x : A) : adjointMap R x = star (R (star x)) := rfl

private theorem norm_adjointMap {A : Type v} {M : Type u} [CStarAlgebra A] [CStarAlgebra M]
    (R : A →L[ℂ] M) : ‖adjointMap R‖ = ‖R‖ := by
  have hbound (S : A →L[ℂ] M) : ‖adjointMap S‖ ≤ ‖S‖ := by
    refine (adjointMap S).opNorm_le_bound (norm_nonneg S) fun x => ?_
    simpa only [adjointMap_apply, norm_star] using S.le_opNorm (star x)
  have hinvol : adjointMap (adjointMap R) = R := by
    ext x
    simp only [adjointMap_apply, star_star]
  exact le_antisymm (hbound R) (by simpa only [hinvol] using hbound (adjointMap R))

/-- Proposition 3.2. -/
theorem proposition_3_2 {A : Type v} {M : Type u} [CStarAlgebra A] [CStarAlgebra M] [WStarAlgebra M]
    (hII : IsTypeII₁ M) (hsep : HasSeparablePredual M) (ι : M →⋆ₐ[ℂ] A) (P : A →L[ℂ] M)
    (hP : ∀ m, P (ι m) = m) :
    ∃ E : A →L[ℂ] M, (∀ m, E (ι m) = m) ∧ (∀ (a b : M) (x : A), E (ι a * x * ι b) = a * E x * b) ∧
      CBBound E ‖P‖ := by
  rcases subsingleton_or_nontrivial M with h | h
  · refine ⟨P, hP, (fun _ _ _ => Subsingleton.elim _ _), norm_nonneg P, ?_⟩
    intro k X
    rw [Subsingleton.elim (X.map P) (0 : CStarMatrix (Fin k) (Fin k) M), norm_zero]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  obtain ⟨τ⟩ := exists_trace_of_typeII₁ M hII hsep
  obtain ⟨w, u, hw, hsum, hL⟩ := exists_liouville_measure hII hsep τ
  obtain ⟨S, hS, hSP, hSharmonic, _⟩ := lemma_2_2 w u hw hsum ι P hP
  obtain ⟨_, R, _, hR, hRS, hright, _⟩ := lemma_3_1 τ w u hw hsum hL ι S hS hSharmonic
  have hRP : ‖R‖ ≤ ‖P‖ := hRS.trans hSP
  have hRstar (m : M) : adjointMap R (ι m) = m := by
    rw [adjointMap_apply, ← map_star ι, hR, star_star]
  have hleft (b : M) (x : A) : adjointMap R (ι b * x) = b * adjointMap R x := by
    simp only [adjointMap_apply, star_mul, ← map_star ι, hright, star_star]
  obtain ⟨T, hT, hTRstar, hTharmonic, hTleft⟩ :=
    lemma_2_2 w u hw hsum ι (adjointMap R) hRstar
  obtain ⟨_, E, _, hE, hET, hEright, hEleft⟩ := lemma_3_1 τ w u hw hsum hL ι T hT hTharmonic
  have hEbimod (a b : M) (x : A) : E (ι a * x * ι b) = a * E x * b := by
    rw [hEright, hEleft (hTleft hleft)]
  have hEP : ‖E‖ ≤ ‖P‖ := hET.trans (hTRstar.trans ((norm_adjointMap R).le.trans hRP))
  have hι : Function.Injective ι := (show Function.LeftInverse P ι from hP).injective
  refine ⟨E, hE, hEbimod, norm_nonneg P, ?_⟩
  intro k X
  apply norm_le_of_rowCol _ (‖P‖ * ‖X‖)
  intro r s hr hs
  have hr' : Real.sqrt ‖∑ i, ι (r i) * star (ι (r i))‖ ≤ 1 := by
    simp only [← map_star ι, ← map_mul ι, ← map_sum ι, NonUnitalStarAlgHom.norm_map ι hι]
    exact (Real.sqrt_le_sqrt hr).trans_eq Real.sqrt_one
  have hs' : Real.sqrt ‖∑ j, star (ι (s j)) * ι (s j)‖ ≤ 1 := by
    simp only [← map_star ι, ← map_mul ι, ← map_sum ι, NonUnitalStarAlgHom.norm_map ι hι]
    exact (Real.sqrt_le_sqrt hs).trans_eq Real.sqrt_one
  have hcompression : ‖∑ i, ∑ j, ι (r i) * X i j * ι (s j)‖ ≤ ‖X‖ := by
    calc
      _ ≤ Real.sqrt ‖∑ i, ι (r i) * star (ι (r i))‖ * ‖X‖ *
          Real.sqrt ‖∑ j, star (ι (s j)) * ι (s j)‖ := norm_rowCol_le X _ _
      _ ≤ 1 * ‖X‖ * 1 := by gcongr
      _ = _ := by simp
  calc
    _ = ‖E (∑ i, ∑ j, ι (r i) * X i j * ι (s j))‖ := by
      simp only [CStarMatrix.map_apply, map_sum, hEbimod]
    _ ≤ ‖E‖ * ‖∑ i, ∑ j, ι (r i) * X i j * ι (s j)‖ := E.le_opNorm _
    _ ≤ ‖P‖ * ‖X‖ := mul_le_mul hEP hcompression (norm_nonneg _) (norm_nonneg _)

end

end BoundedProjection
