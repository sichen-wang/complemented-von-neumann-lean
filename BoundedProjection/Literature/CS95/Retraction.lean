import BoundedProjection.Literature.CS95.CentralPiece
import BoundedProjection.Basic.Cluster
import OAI.Analysis.BoundedHochschild.PathStages

/-!
# Assembly over central summands

The contractive pieces on a maximal family of central summands, assembled by a weak* cluster
point.
-/

namespace BoundedProjection.CS95

open Filter
open OAI.BoundedHochschild.KadisonRingrose
open scoped Topology ComplexOrder InnerProductSpace CStarAlgebra BigOperators

noncomputable section

universe u v w

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

variable {N : Type u} {A : Type v} [CStarAlgebra N] [WStarAlgebra N] [CStarAlgebra A]

theorem retraction_of_cb {A : Type v} {M : Type u} [CStarAlgebra A] [CStarAlgebra M]
    [WStarAlgebra M] (ι : M →⋆ₐ[ℂ] A) (P : A →L[ℂ] M)
    (hP : ∀ m, P (ι m) = m) (C : ℝ) (hC : CBBound P C) :
    ∃ E : A →L[ℂ] M, (∀ m, E (ι m) = m) ∧ ‖E‖ ≤ 1 := by
  classical
  by_cases hM : Subsingleton M
  · exact ⟨0, fun m => hM.elim _ m, by simp⟩
  have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hM
  obtain ⟨D, hD⟩ := exists_central_normal_state_partition (predualEquiv M)
  obtain ⟨s⟩ := exists_spatial ι P hP C hC
  obtain ⟨k⟩ := exists_core s
  have hpiece (j : D.Index) :=
    exists_piece s k (D.projection j) (D.isProjection j) (D.central j) (D.property j)
  choose piece hnorm hsupport hfix using hpiece
  let F (I : Finset D.Index) : A →L[ℂ] M := ∑ i ∈ I, piece i
  have hF (I : Finset D.Index) : ‖F I‖ ≤ 1 := by
    refine (F I).opNorm_le_bound zero_le_one fun a => ?_
    simp only [F, sum_apply, one_mul]
    exact OAI.BoundedHochschild.supported_sum_norm_le D.projection (fun i => piece i a)
      D.isProjection D.orthogonal (fun i => hsupport i a)
      (fun i => (D.central i (piece i a)).symm.trans (hsupport i a))
      I ‖a‖ (norm_nonneg a) (fun i _ => by simpa using (piece i).le_of_opNorm_le (hnorm i) a)
  let U := Ultrafilter.of (atTop : Filter (Finset D.Index))
  obtain ⟨E, hE, hlim⟩ := exists_cluster U F 1 zero_le_one hF
  refine ⟨E, fun m => ?_, hE⟩
  apply sub_eq_zero.mp
  refine D.total (E (ι m) - m) (by rw [hD, zero_mul]) fun j => ?_
  rw [mul_sub]
  apply sub_eq_zero.mpr
  have htail : ∀ᶠ I in (U : Filter (Finset D.Index)), j ∈ I := by
    apply Filter.Eventually.filter_mono (Ultrafilter.of_le (atTop : Filter (Finset D.Index)))
    simpa only [Finset.singleton_subset_iff] using
      (eventually_ge_atTop ({j} : Finset D.Index))
  have hcut (I : Finset D.Index) (hj : j ∈ I) :
      D.projection j * F I (ι m) = D.projection j * m := by
    simp only [F, sum_apply, hfix, Finset.mul_sum]
    rw [Finset.sum_eq_single_of_mem j hj]
    · rw [← mul_assoc, (D.isProjection j).isIdempotentElem.eq]
    · intro i _ hij
      rw [← mul_assoc, D.orthogonal j i hij.symm, zero_mul]
  let := weakStar M
  have hmul : Tendsto (fun I => D.projection j * F I (ι m)) U
      (𝓝 (D.projection j * E (ι m))) :=
    ((weakStar_continuous_mul_left M (D.projection j)).tendsto _).comp (hlim (ι m))
  have hconst : Tendsto (fun I => D.projection j * F I (ι m)) U (𝓝 (D.projection j * m)) :=
    tendsto_const_nhds.congr' (htail.mono fun I hj => (hcut I hj).symm)
  exact tendsto_weakStar_unique M hmul hconst

end

end BoundedProjection.CS95
