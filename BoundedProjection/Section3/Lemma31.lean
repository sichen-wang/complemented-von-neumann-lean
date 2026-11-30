module

public import BoundedProjection.Section2.Lemma22
public import BoundedProjection.Section3.NormalPart

/-!
# Lemma 3.1

Normal parts of the functionals `a ↦ ω(P(xa))` turn a μ-harmonic projection into a right
`M`-modular projection of no larger norm.
-/

open scoped Topology ENNReal NNReal BigOperators CStarAlgebra ComplexOrder
open Filter

set_option linter.style.haveILetI false

@[expose] public section

namespace BoundedProjection

universe u v w

noncomputable section

open ContinuousLinearMap

/-- The map `a ↦ S (x * ι a)`, as a bounded linear function of `x`. -/
def rightMulMap {A : Type v} {M : Type u} [CStarAlgebra A] [CStarAlgebra M]
    (ι : M →⋆ₐ[ℂ] A) (S : A →L[ℂ] M) : A →L[ℂ] (M →L[ℂ] M) :=
  let j : M →L[ℂ] A := ι.toAlgHom.toLinearMap.mkContinuous 1 fun a => by
    change ‖ι a‖ ≤ 1 * ‖a‖
    simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le ι a
  (j.precomp M).comp ((S.postcomp A).comp (mul ℂ A))

theorem rightMulMap_apply {A : Type v} {M : Type u} [CStarAlgebra A] [CStarAlgebra M]
    (ι : M →⋆ₐ[ℂ] A) (S : A →L[ℂ] M) (x : A) (a : M) :
    rightMulMap ι S x a = S (x * ι a) := rfl

private theorem norm_rightMulMap_le {A : Type v} {M : Type u}
    [CStarAlgebra A] [CStarAlgebra M] (ι : M →⋆ₐ[ℂ] A) (S : A →L[ℂ] M) (x : A) :
    ‖rightMulMap ι S x‖ ≤ ‖S‖ * ‖x‖ := by
  refine opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun a => ?_
  rw [rightMulMap_apply, mul_assoc]
  exact S.le_of_opNorm_le le_rfl (x * ι a) |>.trans
    (mul_le_mul_of_nonneg_left
      ((norm_mul_le x (ι a)).trans
        (mul_le_mul_of_nonneg_left (NonUnitalStarAlgHom.norm_apply_le ι a) (norm_nonneg x)))
      (norm_nonneg S))

set_option maxHeartbeats 900000 in
/-- Normal parts of a μ-harmonic projection `S`: the map `R` with
`ω(R(x)) = (ω(S(x ·)))_n(1)` is a μ-harmonic projection of no larger norm, every map
`a ↦ R (x * ι a)` is normal, and `R` is left `M`-modular if `S` is. -/
theorem normalize {A : Type v} {M : Type u} [CStarAlgebra A] [CStarAlgebra M] [WStarAlgebra M]
    (w : ℕ → ℝ) (u : ℕ → unitary M) (hw : ∀ k, 0 ≤ w k) (hsum : HasSum w 1)
    (ι : M →⋆ₐ[ℂ] A) (S : A →L[ℂ] M) (hS : ∀ m, S (ι m) = m) (hh : IsHarmonic ι w u S) :
    ∃ R : A →L[ℂ] M,
      (∀ (x : A) (ξ : Predual M), predualFunctional M ξ (R x) =
          normalPart M ((predualFunctional M ξ).comp (rightMulMap ι S x)) 1) ∧
      (∀ m, R (ι m) = m) ∧ ‖R‖ ≤ ‖S‖ ∧
      (∀ x : A, IsNormalMap (fun a : M => R (x * ι a))) ∧ IsHarmonic ι w u R ∧
      ((∀ b x, S (ι b * x) = b * S x) → ∀ b x, R (ι b * x) = b * R x) := by
  classical
  let O := rightMulMap ι S
  let ω := predualFunctional M
  let E (ψ : M →L[ℂ] ℂ) : (M →L[ℂ] M) →L[ℂ] ℂ :=
    (apply ℂ ℂ (1 : M)).comp ((normalPart M).comp (ψ.postcomp M))
  have hE (ψ : M →L[ℂ] ℂ) (T : M →L[ℂ] M) : E ψ T = normalPart M (ψ.comp T) 1 := rfl
  have hone : ‖(1 : M)‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial M with h | h
    · rw [Subsingleton.elim (1 : M) 0, norm_zero]
      exact zero_le_one
    · exact norm_one.le
  have hrepr (x : A) : ∃ a : M, (∀ ξ, ω ξ a = E (ω ξ) (O x)) ∧
      ‖a‖ ≤ ‖S‖ * ‖x‖ := by
    refine exists_of_conjLinear M (fun ξ => E (ω ξ) (O x)) (fun ξ η => ?_)
      (fun z ξ => ?_) _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun ξ => ?_)
    · simp only [hE, ω, predualFunctional_add, add_comp, map_add, add_apply]
    · simp only [hE, ω, predualFunctional_smul, smul_comp, map_smul, smul_apply, smul_eq_mul]
    · have hω : ‖ω ξ‖ ≤ ‖ξ‖ :=
        opNorm_le_bound _ (norm_nonneg _) (norm_predualFunctional_apply_le M ξ)
      rw [hE]
      calc
        _ ≤ ‖normalPart M ((ω ξ).comp (O x))‖ * ‖(1 : M)‖ := le_opNorm _ _
        _ ≤ ‖normalPart M ((ω ξ).comp (O x))‖ := mul_le_of_le_one_right (norm_nonneg _) hone
        _ ≤ ‖(ω ξ).comp (O x)‖ := norm_normalPart_le _
        _ ≤ ‖ω ξ‖ * ‖O x‖ := opNorm_comp_le _ _
        _ ≤ ‖ξ‖ * (‖S‖ * ‖x‖) :=
          mul_le_mul hω (norm_rightMulMap_le ι S x) (norm_nonneg _) (norm_nonneg _)
        _ = ‖S‖ * ‖x‖ * ‖ξ‖ := mul_comm _ _
  choose r hr hbound using hrepr
  let R₀ : A →ₗ[ℂ] M :=
    { toFun := r
      map_add' := by
        intro x y
        apply ext_predual M
        intro ξ
        change ω ξ (r (x + y)) = ω ξ (r x + r y)
        simp only [map_add, hr]
      map_smul' := by
        intro z x
        apply ext_predual M
        intro ξ
        change ω ξ (r (z • x)) = ω ξ (z • r x)
        simp only [map_smul, hr] }
  let R := R₀.mkContinuous _ hbound
  have hRψ (ψ : M →L[ℂ] ℂ) (hψ : IsNormalFunctional M ψ) (x : A) :
      ψ (R x) = normalPart M (ψ.comp (O x)) 1 := by
    obtain ⟨ξ, rfl⟩ := exists_predual_of_isNormalFunctional M ψ hψ
    exact (hr x ξ).trans (hE _ _)
  have hmulMap_mul (x : A) (a : M) : O (x * ι a) = (O x).comp (mul ℂ M a) := by
    apply ContinuousLinearMap.ext
    intro b
    simp only [O, rightMulMap_apply, comp_apply, mul_apply', map_mul, mul_assoc]
  have hnormal_left (ψ : M →L[ℂ] ℂ) (hψ : IsNormalFunctional M ψ) (a : M) :
      IsNormalFunctional M (ψ.comp (mul ℂ M a)) := by
    letI := weakStar M
    change Continuous ((ψ : M → ℂ) ∘ fun b => a * b)
    exact Continuous.comp hψ (weakStar_continuous_mul_left M a)
  have hnormal_right (ψ : M →L[ℂ] ℂ) (hψ : IsNormalFunctional M ψ) (a : M) :
      IsNormalFunctional M (ψ.comp ((mul ℂ M).flip a)) := by
    letI := weakStar M
    change Continuous ((ψ : M → ℂ) ∘ fun b => b * a)
    exact Continuous.comp hψ (weakStar_continuous_mul_right M a)
  refine ⟨R, (fun x ξ => hRψ _ (predualFunctional_isNormal M ξ) x), ?_,
    opNorm_le_bound _ (norm_nonneg _) hbound, ?_, ?_, ?_⟩
  · intro m
    apply ext_predual M
    intro ξ
    have hO : O (ι m) = mul ℂ M m := by
      apply ContinuousLinearMap.ext
      intro a
      simp only [O, rightMulMap_apply, ← map_mul, hS, mul_apply']
    rw [hRψ _ (predualFunctional_isNormal M ξ), hO]
    rw [normalPart_of_isNormal _ (hnormal_left _ (predualFunctional_isNormal M ξ) m)]
    simp only [comp_apply, mul_apply', mul_one, ω]
  · intro x
    refine (isNormalMap_iff M _).2 fun ξ => ?_
    have hfun : (predualFunctional M ξ ∘ fun a => R (x * ι a)) =
        (normalPart M ((ω ξ).comp (O x)) : M → ℂ) := by
      funext a
      change ω ξ (R (x * ι a)) = normalPart M ((ω ξ).comp (O x)) a
      rw [hRψ _ (predualFunctional_isNormal M ξ), hmulMap_mul]
      change normalPart M (((ω ξ).comp (O x)).comp (mul ℂ M a)) 1 = _
      rw [normalPart_comp_mul_left]
      simp only [comp_apply, mul_apply', mul_one]
    rw [hfun]
    exact normalPart_isNormal _
  · intro x
    let idM := StarAlgHom.id ℂ M
    have hsumO := HarmonicAverage.operator_hasSum idM w u hw hsum.summable (O x)
    have hfixO : HarmonicAverage.operator idM w u (O x) = O x := by
      apply ContinuousLinearMap.ext
      intro a
      refine (HarmonicAverage.operator_hasSum_apply idM w u hw hsum.summable (O x) a).unique ?_
      simpa only [idM, StarAlgHom.coe_id, id_eq, O, rightMulMap_apply, map_mul, mul_assoc] using
        hh (x * ι a)
    rw [hfixO] at hsumO
    have hRsum := HarmonicAverage.operator_hasSum_apply ι w u hw hsum.summable R x
    have hfixR : HarmonicAverage.operator ι w u R x = R x := by
      apply ext_predual M
      intro ξ
      let ψ := ω ξ
      have hψ : IsNormalFunctional M ψ := predualFunctional_isNormal M ξ
      have hterm (k : ℕ) : E ψ (HarmonicAverage.translate idM (u k) (O x)) =
          ψ (R (x * ι (u k)) * star (u k : M)) := by
        let ψ' := ψ.comp ((mul ℂ M).flip (star (u k : M)))
        rw [hE]
        change normalPart M (ψ.comp (HarmonicAverage.translate idM (u k) (O x))) 1 =
          ψ' (R (x * ι (u k)))
        rw [hRψ ψ' (hnormal_right ψ hψ _) _, hmulMap_mul]
        change normalPart M ((ψ'.comp (O x)).comp ((mul ℂ M).flip (u k : M))) 1 =
          normalPart M ((ψ'.comp (O x)).comp (mul ℂ M (u k : M))) 1
        rw [normalPart_comp_mul_right, normalPart_comp_mul_left]
        simp only [comp_apply, mul_apply', flip_apply, one_mul, mul_one]
      have hsumE := hsumO.mapL (E ψ)
      simp only [map_smul, hterm] at hsumE
      rw [hE, ← hRψ ψ hψ] at hsumE
      have hsumψ := hRsum.mapL ψ
      simp only [map_smul] at hsumψ
      exact hsumψ.unique hsumE
    rwa [← hfixR]
  · intro hmod b x
    apply ext_predual M
    intro ξ
    let ψ := ω ξ
    let ψ' := ψ.comp (mul ℂ M b)
    have hψ : IsNormalFunctional M ψ := predualFunctional_isNormal M ξ
    change ψ (R (ι b * x)) = ψ' (R x)
    rw [hRψ ψ hψ, hRψ ψ' (hnormal_left ψ hψ b)]
    congr 2
    apply ContinuousLinearMap.ext
    intro a
    simp only [ψ', O, comp_apply, rightMulMap_apply, mul_apply', mul_assoc, hmod]

/-- Lemma 3.1. -/
theorem lemma_3_1 {A : Type v} {M : Type u} [CStarAlgebra A] [CStarAlgebra M] [WStarAlgebra M]
    (τ : FaithfulNormalTrace M) (w : ℕ → ℝ) (u : ℕ → unitary M) (hw : ∀ k, 0 ≤ w k)
    (hsum : HasSum w 1) (hL : LiouvilleProperty M τ w u)
    (ι : M →⋆ₐ[ℂ] A) (P : A →L[ℂ] M) (hP : ∀ m, P (ι m) = m) (hh : IsHarmonic ι w u P) :
    (∀ x : A, ∃! r : M, ∀ ξ : Predual M,
        predualFunctional M ξ r =
          normalPart M ((predualFunctional M ξ).comp (rightMulMap ι P x)) 1) ∧
    ∃ R : A →L[ℂ] M,
      (∀ (x : A) (ξ : Predual M), predualFunctional M ξ (R x) =
          normalPart M ((predualFunctional M ξ).comp (rightMulMap ι P x)) 1) ∧
      (∀ m, R (ι m) = m) ∧ ‖R‖ ≤ ‖P‖ ∧ (∀ x a, R (x * ι a) = R x * a) ∧
      ((∀ b x, P (ι b * x) = b * P x) → ∀ b x, R (ι b * x) = b * R x) := by
  obtain ⟨R, hRξ, hR, hRnorm, hRnormal, hRharmonic, hRleft⟩ :=
    normalize w u hw hsum ι P hP hh
  refine ⟨?_, R, hRξ, hR, hRnorm, ?_, hRleft⟩
  · intro x
    refine ⟨R x, hRξ x, fun r hr => ?_⟩
    exact ext_predual M fun ξ => (hr ξ).trans (hRξ x ξ).symm
  · intro x a
    let W := rightMulMap ι R x
    have hWnormal : IsNormalMap W := hRnormal x
    have hWharmonic (b : M) :
        HasSum (fun k => (w k : ℂ) • (W (b * (u k : M)) * star (u k : M))) (W b) := by
      simpa only [W, rightMulMap_apply, map_mul, mul_assoc] using hRharmonic (x * ι b)
    have h := hL W (normal_l2ContOnBounded τ W hWnormal) hWharmonic a
    simpa only [W, rightMulMap_apply, map_one, mul_one] using h

end

end BoundedProjection
