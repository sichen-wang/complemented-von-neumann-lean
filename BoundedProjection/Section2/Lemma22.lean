module

public import BoundedProjection.Basic.Cluster

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Lemma 2.2

The averaging operator `D` and a pointwise weak* cluster point of the Cesàro means of its iterates,
which is a μ-harmonic projection of no larger norm.
-/

open scoped Topology ENNReal NNReal BigOperators CStarAlgebra ComplexOrder
open Filter

set_option linter.style.haveILetI false

@[expose] public section

namespace BoundedProjection

universe u v w

noncomputable section

/-- `Φ` is μ-harmonic for `μ = Σ wₖ δ_{uₖ}`: `Φ x = Σₖ wₖ Φ(x uₖ) uₖ*` for all `x`, as in (1.1). -/
def IsHarmonic {A : Type v} {M : Type u} [CStarAlgebra A] [CStarAlgebra M]
    (ι : M →⋆ₐ[ℂ] A) (w : ℕ → ℝ) (u : ℕ → unitary M) (Φ : A →L[ℂ] M) : Prop :=
  ∀ x : A, HasSum (fun k => (w k : ℂ) • (Φ (x * ι (u k)) * star (u k : M))) (Φ x)

open ContinuousLinearMap

namespace HarmonicAverage

variable {A : Type v} {M : Type u} [CStarAlgebra A] [CStarAlgebra M]

/-- Right translation of a map by a unitary, with inverse translation in the range. -/
def translate (ι : M →⋆ₐ[ℂ] A) (a : unitary M) :
    (A →L[ℂ] M) →L[ℂ] (A →L[ℂ] M) :=
  (((mul ℂ M).flip (star (a : M))).postcomp A).comp
    (((mul ℂ A).flip (ι a)).precomp M)

@[simp]
theorem translate_apply (ι : M →⋆ₐ[ℂ] A) (a : unitary M) (Φ : A →L[ℂ] M) (x : A) :
    translate ι a Φ x = Φ (x * ι a) * star (a : M) := rfl

theorem norm_translate_apply_le (ι : M →⋆ₐ[ℂ] A) (a : unitary M)
    (Φ : A →L[ℂ] M) (x : A) :
    ‖translate ι a Φ x‖ ≤ ‖Φ‖ * ‖x‖ := by
  let b : unitary A := ⟨ι a, Unitary.map_mem ι a.property⟩
  change ‖Φ (x * (b : A)) * (star a : unitary M)‖ ≤ ‖Φ‖ * ‖x‖
  simpa only [CStarRing.norm_mul_coe_unitary] using Φ.le_opNorm (x * (b : A))

private theorem norm_weighted_translate_le (ι : M →⋆ₐ[ℂ] A) (a : unitary M)
    (r : ℝ) (hr : 0 ≤ r) : ‖(r : ℂ) • translate ι a‖ ≤ r := by
  refine opNorm_le_bound _ hr fun Φ => ?_
  refine opNorm_le_bound _ (mul_nonneg hr (norm_nonneg Φ)) fun x => ?_
  rw [smul_apply, smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_translate_apply_le ι a Φ x) hr

/-- The operator `D` of §2. For nonnegative weights of sum one,
`(D Φ)(x) = Σₖ wₖ Φ(x uₖ) uₖ*` (`operator_hasSum_apply`). -/
def operator (ι : M →⋆ₐ[ℂ] A) (w : ℕ → ℝ) (u : ℕ → unitary M) :
    (A →L[ℂ] M) →L[ℂ] (A →L[ℂ] M) :=
  ∑' k, (w k : ℂ) • translate ι (u k)

theorem norm_operator_le (ι : M →⋆ₐ[ℂ] A) (w : ℕ → ℝ) (u : ℕ → unitary M)
    (hw : ∀ k, 0 ≤ w k) (hsum : HasSum w 1) :
    ‖operator ι w u‖ ≤ 1 :=
  tsum_of_norm_bounded (f := fun k => (w k : ℂ) • translate ι (u k)) hsum
    (fun k => norm_weighted_translate_le ι (u k) (w k) (hw k))

theorem operator_hasSum (ι : M →⋆ₐ[ℂ] A) (w : ℕ → ℝ) (u : ℕ → unitary M)
    (hw : ∀ k, 0 ≤ w k) (hwSum : Summable w) (Φ : A →L[ℂ] M) :
    HasSum (fun k => (w k : ℂ) • translate ι (u k) Φ) (operator ι w u Φ) := by
  have h := hwSum.of_norm_bounded (f := fun k => (w k : ℂ) • translate ι (u k))
    (fun k => norm_weighted_translate_le ι (u k) (w k) (hw k))
  simpa only [operator, apply_apply, smul_apply] using h.hasSum.mapL (apply ℂ _ Φ)

theorem operator_hasSum_apply (ι : M →⋆ₐ[ℂ] A) (w : ℕ → ℝ) (u : ℕ → unitary M)
    (hw : ∀ k, 0 ≤ w k) (hwSum : Summable w) (Φ : A →L[ℂ] M) (x : A) :
    HasSum (fun k => (w k : ℂ) • (Φ (x * ι (u k)) * star (u k : M))) (operator ι w u Φ x) := by
  simpa only [apply_apply, smul_apply, translate_apply] using
    (operator_hasSum ι w u hw hwSum Φ).mapL (apply ℂ M x)

private theorem operator_retract (ι : M →⋆ₐ[ℂ] A) (w : ℕ → ℝ) (u : ℕ → unitary M)
    (hw : ∀ k, 0 ≤ w k) (hsum : HasSum w 1) (Φ : A →L[ℂ] M)
    (hΦ : ∀ m, Φ (ι m) = m) (m : M) :
    operator ι w u Φ (ι m) = m := by
  have h := operator_hasSum_apply ι w u hw hsum.summable Φ (ι m)
  simp only [← map_mul, hΦ, mul_assoc, Unitary.mul_star_self_of_mem (u _).property, mul_one] at h
  exact h.unique (by simpa using (hsum.mapL Complex.ofRealCLM).smul_const m)

private theorem operator_leftModule (ι : M →⋆ₐ[ℂ] A) (w : ℕ → ℝ) (u : ℕ → unitary M)
    (hw : ∀ k, 0 ≤ w k) (hwSum : Summable w) (Φ : A →L[ℂ] M)
    (hΦ : ∀ b x, Φ (ι b * x) = b * Φ x) (b : M) (x : A) :
    operator ι w u Φ (ι b * x) = b * operator ι w u Φ x := by
  refine (operator_hasSum_apply ι w u hw hwSum Φ (ι b * x)).unique ?_
  simpa only [comp_apply, mul_apply', mul_smul_comm, mul_assoc, hΦ] using
    (operator_hasSum_apply ι w u hw hwSum Φ x).mapL (mul ℂ M b)

private theorem operator_tendsto {I : Type w} {l : Filter I} [WStarAlgebra M]
    (ι : M →⋆ₐ[ℂ] A) (w : ℕ → ℝ) (u : ℕ → unitary M)
    (hw : ∀ k, 0 ≤ w k) (hwSum : Summable w)
    (Φ : I → A →L[ℂ] M) (S : A →L[ℂ] M) (C : ℝ) (hΦ : ∀ i, ‖Φ i‖ ≤ C)
    (hlim : ∀ x, Tendsto (fun i => Φ i x) l (@nhds M (weakStar M) (S x))) (x : A) :
    Tendsto (fun i => operator ι w u (Φ i) x) l
      (@nhds M (weakStar M) (operator ι w u S x)) := by
  refine (tendsto_weakStar_iff M).2 fun ξ => ?_
  let ψ := predualFunctional M ξ
  have hseries (T : A →L[ℂ] M) :
      (∑' k, (w k : ℂ) • ψ (translate ι (u k) T x)) = ψ (operator ι w u T x) := by
    simpa only [map_smul, translate_apply] using
      ((operator_hasSum_apply ι w u hw hwSum T x).mapL ψ).tsum_eq
  change Tendsto (fun i => ψ (operator ι w u (Φ i) x)) l (𝓝 (ψ (operator ι w u S x)))
  simp_rw [← hseries]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun k => (‖ξ‖ * (C * ‖x‖)) * w k)
    (hwSum.mul_left _) (fun k => ?_) (Eventually.of_forall fun i k => ?_)
  · letI := weakStar M
    have hm := (weakStar_continuous_mul_right M (star (u k : M))).tendsto (S (x * ι (u k)))
    have ht := (tendsto_weakStar_iff M).1
      (hm.comp (hlim (x * ι (u k)))) ξ
    simpa only [translate_apply, Function.comp_def, ψ] using ht.const_smul (w k : ℂ)
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw k), mul_comm (w k)]
    refine mul_le_mul_of_nonneg_right ?_ (hw k)
    exact (norm_predualFunctional_apply_le M ξ _).trans
      (mul_le_mul_of_nonneg_left
        ((norm_translate_apply_le ι (u k) (Φ i) x).trans
          (mul_le_mul_of_nonneg_right (hΦ i) (norm_nonneg x))) (norm_nonneg ξ))

end HarmonicAverage

open HarmonicAverage

private def cesaroCoeff (n : ℕ) : ℂ := ((↑(n + 1) : ℂ))⁻¹

private def cesaro {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : ℕ → E)
    (n : ℕ) : E :=
  cesaroCoeff n • ∑ j ∈ Finset.range (n + 1), T j

private theorem tendsto_cesaro_defect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : E →L[ℂ] E) (T : ℕ → E) (C : ℝ) (hT : ∀ n, ‖T n‖ ≤ C)
    (hnext : ∀ n, T (n + 1) = D (T n)) :
    Tendsto (fun n => D (cesaro T n) - cesaro T n) atTop (𝓝 0) := by
  have hdiff (n : ℕ) : D (cesaro T n) - cesaro T n = cesaroCoeff n • (T (n + 1) - T 0) := by
    simp only [cesaro, map_smul, map_sum, ← hnext]
    rw [← smul_sub (cesaroCoeff n), ← Finset.sum_sub_distrib, Finset.sum_range_sub]
  have hc : Tendsto cesaroCoeff atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  refine tendsto_zero_iff_norm_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (g := fun n => ‖cesaroCoeff n‖ * (C + C))
      (fun n => ?_) ?_)
  · rw [hdiff, norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (hT (n + 1)) (hT 0))) (norm_nonneg _)
  · simpa only [norm_zero, zero_mul] using hc.norm.mul_const (C + C)

set_option maxHeartbeats 800000 in
/-- Lemma 2.2. -/
theorem lemma_2_2 {A : Type v} {M : Type u} [CStarAlgebra A] [CStarAlgebra M] [WStarAlgebra M]
    (w : ℕ → ℝ) (u : ℕ → unitary M) (hw : ∀ k, 0 ≤ w k) (hsum : HasSum w 1)
    (ι : M →⋆ₐ[ℂ] A) (P : A →L[ℂ] M) (hP : ∀ m, P (ι m) = m) :
    ∃ S : A →L[ℂ] M, (∀ m, S (ι m) = m) ∧ ‖S‖ ≤ ‖P‖ ∧ IsHarmonic ι w u S ∧
      ((∀ b x, P (ι b * x) = b * P x) → ∀ b x, S (ι b * x) = b * S x) := by
  classical
  let D := operator ι w u
  have hD (Φ : A →L[ℂ] M) : ‖D Φ‖ ≤ ‖Φ‖ := by
    simpa only [one_mul] using D.le_of_opNorm_le (norm_operator_le ι w u hw hsum) Φ
  let T : ℕ → A →L[ℂ] M := fun n => D^[n] P
  have hTsucc (n : ℕ) : T (n + 1) = D (T n) := Function.iterate_succ_apply' D n P
  have hTnorm (n : ℕ) : ‖T n‖ ≤ ‖P‖ := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [hTsucc]; exact (hD _).trans ih
  have hTretract (n : ℕ) : ∀ m : M, T n (ι m) = m := by
    induction n with
    | zero => exact hP
    | succ n ih =>
      rw [hTsucc]
      exact operator_retract ι w u hw hsum (T n) ih
  let c := cesaroCoeff
  let F := cesaro T
  have hc (n : ℕ) : cesaroCoeff n * (↑(n + 1) : ℂ) = 1 :=
    inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n)
  have hFnorm (n : ℕ) : ‖F n‖ ≤ ‖P‖ := by
    rw [show ‖F n‖ = ‖c n‖ * ‖∑ j ∈ Finset.range (n + 1), T j‖ by
      exact norm_smul _ _]
    calc
      _ ≤ ‖c n‖ * ∑ j ∈ Finset.range (n + 1), ‖T j‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
      _ ≤ ‖c n‖ * ∑ _j ∈ Finset.range (n + 1), ‖P‖ := by
        gcongr with j
        exact hTnorm j
      _ = ‖P‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
          ← Complex.norm_natCast, ← norm_mul, show c n * (↑(n + 1) : ℂ) = 1 from hc n, norm_one,
          one_mul]
  have hFretract (n : ℕ) (m : M) : F n (ι m) = m := by
    simp only [F, cesaro, smul_apply, sum_apply, hTretract, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hc, one_smul]
  have hFmodule (hmod : ∀ b x, P (ι b * x) = b * P x) (n : ℕ) (b : M) (x : A) :
      F n (ι b * x) = b * F n x := by
    have hTmodule (j : ℕ) : ∀ b x, T j (ι b * x) = b * T j x := by
      induction j with
      | zero => exact hmod
      | succ j ih =>
        rw [hTsucc]
        exact operator_leftModule ι w u hw hsum.summable (T j) ih
    simp only [F, cesaro, smul_apply, sum_apply, hTmodule, mul_smul_comm, Finset.mul_sum]
  have hdiffLim := tendsto_cesaro_defect D T ‖P‖ hTnorm hTsucc
  let U := hyperfilter ℕ
  obtain ⟨S, hSnorm, hlim⟩ := exists_cluster U F ‖P‖ (norm_nonneg P) hFnorm
  refine ⟨S, fun m => ?_, hSnorm, ?_, fun hmod b x => ?_⟩
  · letI := weakStar M
    apply tendsto_weakStar_unique M (hlim (ι m))
    simpa only [hFretract] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => m) (U : Filter ℕ) (@nhds M (weakStar M) m))
  · have hDS : D S = S := by
      ext x
      refine ext_predual M fun ξ => ?_
      let ψ := predualFunctional M ξ
      have hDlim := operator_tendsto ι w u hw hsum.summable F S ‖P‖ hFnorm hlim x
      have hsub := ((tendsto_weakStar_iff M).1 hDlim ξ).sub
        ((tendsto_weakStar_iff M).1 (hlim x) ξ)
      have hzero := (ψ.comp (apply ℂ M x)).continuous.tendsto (0 : A →L[ℂ] M) |>.comp
        (hdiffLim.mono_left Nat.hyperfilter_le_atTop)
      have hz : Tendsto (fun n => ψ (D (F n) x) - ψ (F n x)) U (𝓝 0) := by
        simpa only [F, U, Function.comp_def, comp_apply, apply_apply, sub_apply, map_sub, map_zero]
          using hzero
      exact sub_eq_zero.mp (tendsto_nhds_unique hsub hz)
    intro x
    simpa only [show operator ι w u S = S from hDS] using
      operator_hasSum_apply ι w u hw hsum.summable S x
  · apply tendsto_weakStar_unique M (hlim (ι b * x))
    letI := weakStar M
    have hm := (weakStar_continuous_mul_left M b).tendsto (S x)
    simpa only [Function.comp_def, hFmodule hmod] using hm.comp (hlim x)


end

end BoundedProjection
