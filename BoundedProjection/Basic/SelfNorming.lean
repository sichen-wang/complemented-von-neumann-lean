module

public import BoundedProjection.Axioms

/-!
# Row and column norms

A C*-algebra is normed by itself (Pop–Sinclair–Smith, Lemma 2.3(i)), and the corresponding upper
estimate for compressions by rows and columns.
-/

open scoped Topology ENNReal NNReal BigOperators CStarAlgebra ComplexOrder
  InnerProductSpace WithCStarModule
open Filter

@[expose] public section

namespace BoundedProjection

universe u v w

noncomputable section

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

private theorem matrixInner {A : Type u} [CStarAlgebra A] {n : ℕ}
    (X : CStarMatrix (Fin n) (Fin n) A) (v w : C⋆ᵐᵒᵈ(A, Fin n → A)) :
    ⟪w, CStarMatrix.toCLM X v⟫_A = ∑ i, ∑ j, v i * X i j * star (w j) := by
  simp only [CStarMatrix.toCLM_apply_eq_sum, WithCStarModule.pi_inner,
    WithCStarModule.equiv_symm_pi_apply, WithCStarModule.inner_def, Finset.sum_mul]
  exact Finset.sum_comm

private theorem rowNorm_sq {A : Type u} [CStarAlgebra A] {n : ℕ}
    (v : C⋆ᵐᵒᵈ(A, Fin n → A)) : ‖∑ i, v i * star (v i)‖ = ‖v‖ ^ 2 := by
  simpa only [WithCStarModule.pi_inner, WithCStarModule.inner_def] using
    (CStarModule.norm_sq_eq (A := A) (x := v)).symm

/-- PSS00 Lemma 2.3(i): a C*-algebra is normed by itself. -/
theorem norm_le_of_rowCol {M : Type u} [CStarAlgebra M] {n : ℕ} (Y : CStarMatrix (Fin n) (Fin n) M)
    (C : ℝ) (h : ∀ r s : Fin n → M, ‖∑ i, r i * star (r i)‖ ≤ 1 → ‖∑ j, star (s j) * s j‖ ≤ 1 →
      ‖∑ i, ∑ j, r i * Y i j * s j‖ ≤ C) : ‖Y‖ ≤ C := by
  have hC : 0 ≤ C := by simpa using h (fun _ => 0) (fun _ => 0) (by simp) (by simp)
  rw [CStarMatrix.norm_def]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hC fun v hv => ?_
  rw [CStarModule.norm_eq_csSup (A := M) (CStarMatrix.toCLM Y v)]
  refine csSup_le ⟨_, ⟨0, by simp, rfl⟩⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [matrixInner]
  refine h (fun i => v i) (fun j => star (w j)) ?_ ?_
  · simp [rowNorm_sq, hv]
  · simp only [star_star, rowNorm_sq]
    simpa using pow_le_pow_left₀ (norm_nonneg w) hw 2

/-- A row and a column compress a matrix with the corresponding product of norm bounds. -/
theorem norm_rowCol_le {A : Type v} [CStarAlgebra A] {n : ℕ} (X : CStarMatrix (Fin n) (Fin n) A)
    (r s : Fin n → A) : ‖∑ i, ∑ j, r i * X i j * s j‖ ≤
      Real.sqrt ‖∑ i, r i * star (r i)‖ * ‖X‖ * Real.sqrt ‖∑ j, star (s j) * s j‖ := by
  let v : C⋆ᵐᵒᵈ(A, Fin n → A) := (WithCStarModule.equiv _ _).symm r
  let w : C⋆ᵐᵒᵈ(A, Fin n → A) := (WithCStarModule.equiv _ _).symm (fun j => star (s j))
  have hv : Real.sqrt ‖∑ i, r i * star (r i)‖ = ‖v‖ := by
    change Real.sqrt ‖∑ i, v i * star (v i)‖ = _
    rw [rowNorm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hw : Real.sqrt ‖∑ j, star (s j) * s j‖ = ‖w‖ := by
    simpa only [w, WithCStarModule.equiv_symm_pi_apply, star_star] using
      (show Real.sqrt ‖∑ j, w j * star (w j)‖ = ‖w‖ by
        rw [rowNorm_sq, Real.sqrt_sq (norm_nonneg _)])
  rw [hv, hw]
  calc
    _ = ‖⟪w, CStarMatrix.toCLM X v⟫_A‖ := by
      simp [matrixInner, v, w]
    _ ≤ ‖w‖ * ‖CStarMatrix.toCLM X v‖ := CStarModule.norm_inner_le _
    _ ≤ ‖w‖ * (‖X‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left ((CStarMatrix.toCLM X).le_opNorm v) (norm_nonneg _)
    _ = _ := by ring

end

end BoundedProjection
