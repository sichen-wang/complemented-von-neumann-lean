import BoundedProjection.Basic.SelfNorming
import BoundedProjection.Literature.WStar

/-!
# Cluster points of bounded maps

Pointwise weak* ultrafilter limits of bounded families of maps into a W*-algebra, with norm and
matrix-level bounds.
-/

open scoped Topology ENNReal NNReal BigOperators CStarAlgebra ComplexOrder
open Filter

set_option linter.style.haveILetI false

namespace BoundedProjection

universe u v w

noncomputable section

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

/-- Uniformly bounded maps have a pointwise weak* cluster point, taken as a limit along an
ultrafilter, with the same bound. -/
theorem exists_cluster {ι : Type w} {A : Type v} {M : Type u} [NormedAddCommGroup A]
    [NormedSpace ℂ A]
    [CStarAlgebra M] [WStarAlgebra M] (U : Ultrafilter ι) (Φ : ι → A →L[ℂ] M) (C : ℝ) (hC : 0 ≤ C)
    (hΦ : ∀ i, ‖Φ i‖ ≤ C) :
    ∃ Ψ : A →L[ℂ] M, ‖Ψ‖ ≤ C ∧ ∀ x, Tendsto (fun i => Φ i x) U (@nhds M (weakStar M) (Ψ x)) := by
  have hpoint (x : A) : ∃ y : M, ‖y‖ ≤ C * ‖x‖ ∧
      Tendsto (fun i => Φ i x) U (@nhds M (weakStar M) y) :=
    exists_tendsto_ultrafilter M U _ _ fun i =>
      ((Φ i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hΦ i) (norm_nonneg x))
  choose f hnorm hlim using hpoint
  let T : A →ₗ[ℂ] M :=
    { toFun := f
      map_add' := fun x y => by
        letI := weakStar M
        letI := continuous_add_weakStar M
        apply tendsto_weakStar_unique M (hlim (x + y))
        simpa only [map_add] using (hlim x).add (hlim y)
      map_smul' := fun c x => by
        letI := weakStar M
        apply tendsto_weakStar_unique M (hlim (c • x))
        have h := (continuous_const_smul_weakStar M c).tendsto (f x)
        simpa only [Function.comp_def, map_smul, RingHom.id_apply] using h.comp (hlim x) }
  let Ψ := T.mkContinuous C hnorm
  exact ⟨Ψ, Ψ.opNorm_le_bound hC hnorm, hlim⟩

/-- Eventual bounds at each matrix level pass to the pointwise weak* limit. -/
theorem cbBound_of_cluster {ι : Type w} {A : Type v} {M : Type u} [CStarAlgebra A] [CStarAlgebra M]
    [WStarAlgebra M] (U : Ultrafilter ι) (Φ : ι → A →L[ℂ] M) (Ψ : A →L[ℂ] M) (C : ℝ) (hC : 0 ≤ C)
    (hlim : ∀ x, Tendsto (fun i => Φ i x) U (@nhds M (weakStar M) (Ψ x)))
    (hcb : ∀ (k : ℕ) (X : CStarMatrix (Fin k) (Fin k) A), ∀ᶠ i in U, ‖X.map (Φ i)‖ ≤ C * ‖X‖) :
    CBBound Ψ C := by
  refine ⟨hC, ?_⟩
  intro k X
  apply norm_le_of_rowCol _ (C * ‖X‖)
  intro r s hr hs
  letI := weakStar M
  letI := continuous_add_weakStar M
  have hterm (i j : Fin k) :
      Tendsto (fun a => r i * Φ a (X i j) * s j) U (𝓝 (r i * Ψ (X i j) * s j)) :=
    ((weakStar_continuous_mul_right M (s j)).tendsto _).comp
      (((weakStar_continuous_mul_left M (r i)).tendsto _).comp (hlim (X i j)))
  have hsum : Tendsto (fun a => ∑ i, ∑ j, r i * Φ a (X i j) * s j) U
      (𝓝 (∑ i, ∑ j, r i * Ψ (X i j) * s j)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hterm i j
  have hball : ∀ᶠ a in U,
      (∑ i, ∑ j, r i * Φ a (X i j) * s j) ∈ Metric.closedBall (0 : M) (C * ‖X‖) := by
    filter_upwards [hcb k X] with a ha
    have hr' := (Real.sqrt_le_sqrt hr).trans_eq Real.sqrt_one
    have hs' := (Real.sqrt_le_sqrt hs).trans_eq Real.sqrt_one
    have hcompress := norm_rowCol_le (X.map (Φ a)) r s
    simp only [CStarMatrix.map_apply] at hcompress
    rw [Metric.mem_closedBall, dist_zero_right]
    refine hcompress.trans (le_trans ?_ ha)
    calc
      _ ≤ 1 * ‖X.map (Φ a)‖ * 1 := by gcongr
      _ = _ := by simp
  have hmem := (isClosed_closedBall_weakStar M (C * ‖X‖)).mem_of_tendsto hsum hball
  simpa only [CStarMatrix.map_apply, Metric.mem_closedBall, dist_zero_right] using hmem

end

end BoundedProjection
