module

public import BoundedProjection.Basic.Defs

import BoundedProjection.Axioms
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional

/-!
# Example 2.3

A bounded projection `P` and an element `x` for which `a ↦ P(xa)` is not continuous on the unit
ball for the 2-norm.
-/

open scoped Topology ENNReal NNReal BigOperators CStarAlgebra ComplexOrder
open Filter

@[expose] public section

namespace BoundedProjection

universe u v w

noncomputable section

section Compressions

variable {M : Type u} [CStarAlgebra M]

private theorem mul_eq_of_le (e : ℕ → M) (he : ∀ j, IsStarProjection (e j))
    (hdec : ∀ j, e (j + 1) * e j = e (j + 1)) {j k : ℕ} (hjk : j ≤ k) :
    e k * e j = e k := by
  induction k, hjk using Nat.le_induction with
  | base => exact (he j).isIdempotentElem.eq
  | succ k _ ih =>
    calc
      e (k + 1) * e j = (e (k + 1) * e k) * e j := by rw [hdec k]
      _ = e (k + 1) := by rw [mul_assoc, ih, hdec k]

variable [WStarAlgebra M]

private def compressTrace (τ : FaithfulNormalTrace M) (p : M) : M →L[ℂ] ℂ :=
  τ.toCLM.comp (((ContinuousLinearMap.mul ℂ M).flip p).comp
    (ContinuousLinearMap.mul ℂ M p))

private theorem compressTrace_apply (τ : FaithfulNormalTrace M) (p a : M) :
    compressTrace τ p a = τ.toCLM (p * a * p) := rfl

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

private theorem norm_compressTrace (τ : FaithfulNormalTrace M) {p : M}
    (hp : IsStarProjection p) : ‖compressTrace τ p‖ = ‖τ.toCLM p‖ := by
  have hpos (a : M) (ha : 0 ≤ a) : 0 ≤ compressTrace τ p a := by
    let b := CFC.sqrt a
    have hb : star b = b := (CFC.sqrt_nonneg a).star_eq
    have hbb : b * b = a := CFC.sqrt_mul_sqrt_self a ha
    rw [compressTrace_apply, ← hbb]
    simpa [star_mul, hp.isSelfAdjoint.star_eq, hb, mul_assoc] using τ.nonneg (b * p)
  let f : M →P[ℂ] ℂ :=
    { __ := compressTrace τ p
      monotone' := (monotone_iff_map_nonneg (compressTrace τ p)).2 hpos }
  have hnorm := f.ofReal_opNorm_eq_map_one
  change (‖compressTrace τ p‖ : ℂ) = compressTrace τ p 1 at hnorm
  simpa [compressTrace_apply, hp.isIdempotentElem.eq] using congrArg norm hnorm

private theorem exists_functional_eq_one (τ : FaithfulNormalTrace M) (e : ℕ → M)
    (he : ∀ j, IsStarProjection (e j)) (hne : ∀ j, e j ≠ 0)
    (hdec : ∀ j, e (j + 1) * e j = e (j + 1)) :
    ∃ φ : M →L[ℂ] ℂ, φ 1 = 1 ∧ ‖φ‖ ≤ 1 ∧ ∀ j, φ (e j) = 1 := by
  have hτ (k : ℕ) : τ.toCLM (e k) ≠ 0 := by
    intro hk
    apply hne k
    apply τ.faithful
    simpa [(he k).isSelfAdjoint.star_eq, (he k).isIdempotentElem.eq] using hk
  let f (k : ℕ) : StrongDual ℂ M := (τ.toCLM (e k))⁻¹ • compressTrace τ (e k)
  have hnorm (k : ℕ) : ‖f k‖ = 1 := by
    change ‖(τ.toCLM (e k))⁻¹ • compressTrace τ (e k)‖ = 1
    rw [norm_smul, norm_inv, norm_compressTrace τ (he k),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hτ k))]
  have hone (k : ℕ) : f k 1 = 1 := by
    simp [f, compressTrace_apply, (he k).isIdempotentElem.eq, hτ k]
  have hf (j k : ℕ) (hjk : j ≤ k) : f k (e j) = 1 := by
    simp [f, compressTrace_apply, mul_eq_of_le e he hdec hjk, (he k).isIdempotentElem.eq,
      hτ k]
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  let g (k : ℕ) : WeakDual ℂ M := StrongDual.toWeakDual (f k)
  have hg : WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ M) 1 ∈ U.map g :=
    Ultrafilter.mem_map.mpr (Eventually.of_forall fun k => by
      simp [g, Metric.mem_closedBall, dist_zero_right, hnorm k])
  obtain ⟨φ, hφball, hlim⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℂ M) 1)
    |>.ultrafilter_le_nhds' (U.map g) hg
  change WeakDual.toStrongDual φ ∈ Metric.closedBall (0 : StrongDual ℂ M) 1 at hφball
  have hφnorm : ‖WeakDual.toStrongDual φ‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hφball
  have heval (a : M) : Tendsto (fun k => f k a) (U : Filter ℕ) (𝓝 (φ a)) :=
    ((WeakDual.eval_continuous (𝕜 := ℂ) a).tendsto φ).comp (show Tendsto g U (𝓝 φ) from hlim)
  refine ⟨WeakDual.toStrongDual φ, ?_, hφnorm, fun j => ?_⟩
  · exact tendsto_nhds_unique (heval 1)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun k => (hone k).symm))
  have htail : ∀ᶠ k in (U : Filter ℕ), f k (e j) = 1 :=
    (eventually_ge_atTop j).filter_mono (Ultrafilter.of_le atTop) |>.mono (fun k hk => hf j k hk)
  exact tendsto_nhds_unique (heval (e j))
    (tendsto_const_nhds.congr' (htail.mono fun _ hk => hk.symm))

private theorem exists_half_trace_subprojection (hII : IsTypeII₁ M) (τ : FaithfulNormalTrace M)
    {e : M} (he : IsStarProjection e) (hne : e ≠ 0) :
    ∃ f : M, IsStarProjection f ∧ f ≠ 0 ∧ f * e = f ∧
      (τ.toCLM f).re ≤ (τ.toCLM e).re / 2 := by
  obtain ⟨f, hf, hfe, hfne, hfne'⟩ :=
    exists_proper_subprojection e he (fun h => hne (hII.2 e h))
  by_cases hsmall : (τ.toCLM f).re ≤ (τ.toCLM e).re / 2
  · exact ⟨f, hf, hfne, hfe, hsmall⟩
  refine ⟨e - f, hf.sub_of_mul_eq_left he hfe, ?_, ?_, ?_⟩
  · exact sub_ne_zero.mpr (Ne.symm hfne')
  · rw [sub_mul, he.isIdempotentElem.eq, hfe]
  · rw [map_sub, Complex.sub_re]
    linarith only [lt_of_not_ge hsmall]

end Compressions

/-- The projection of Example 2.3 from `A = M₀ ⊕ M₀` onto the diagonal, identified with `M₀`:
`P (y₁, y₂) = y₁ + φ (y₂ - y₁) • 1`. -/
def exampleProjection {M₀ : Type u} [CStarAlgebra M₀] (φ : M₀ →L[ℂ] ℂ) : (M₀ × M₀) →L[ℂ] M₀ :=
  ContinuousLinearMap.fst ℂ M₀ M₀ +
    (φ.comp (ContinuousLinearMap.snd ℂ M₀ M₀ - ContinuousLinearMap.fst ℂ M₀ M₀)).smulRight (1 : M₀)

/-- The formula for `exampleProjection`. -/
theorem exampleProjection_apply {M₀ : Type u} [CStarAlgebra M₀] (φ : M₀ →L[ℂ] ℂ) (y : M₀ × M₀) :
    exampleProjection φ y = y.1 + φ (y.2 - y.1) • 1 := by
  simp [exampleProjection]

private theorem norm_exampleProjection_le {M₀ : Type u} [CStarAlgebra M₀] [Nontrivial M₀]
    {φ : M₀ →L[ℂ] ℂ} (hφ : ‖φ‖ ≤ 1) : ‖exampleProjection φ‖ ≤ 3 := by
  refine (exampleProjection φ).opNorm_le_bound (by norm_num) fun y => ?_
  have hfst : ‖y.1‖ ≤ ‖y‖ := le_max_left _ _
  have hsnd : ‖y.2‖ ≤ ‖y‖ := le_max_right _ _
  have hvalue : ‖φ (y.2 - y.1)‖ ≤ ‖y.2‖ + ‖y.1‖ := calc
    ‖φ (y.2 - y.1)‖ ≤ ‖φ‖ * ‖y.2 - y.1‖ := φ.le_opNorm _
    _ ≤ 1 * ‖y.2 - y.1‖ := mul_le_mul_of_nonneg_right hφ (norm_nonneg _)
    _ ≤ ‖y.2‖ + ‖y.1‖ := by simpa only [one_mul] using norm_sub_le y.2 y.1
  rw [exampleProjection_apply]
  calc
    ‖y.1 + φ (y.2 - y.1) • (1 : M₀)‖ ≤ ‖y.1‖ + ‖φ (y.2 - y.1) • (1 : M₀)‖ :=
      norm_add_le _ _
    _ = ‖y.1‖ + ‖φ (y.2 - y.1)‖ := by rw [norm_smul, norm_one, mul_one]
    _ ≤ 3 * ‖y‖ := by linarith only [hfst, hsnd, hvalue]

/-- Example 2.3. -/
theorem example_2_3 {M₀ : Type u} [CStarAlgebra M₀] [WStarAlgebra M₀] (hII : IsTypeII₁ M₀)
    (τ : FaithfulNormalTrace M₀) :
    ∃ φ : M₀ →L[ℂ] ℂ, φ 1 = 1 ∧ ‖φ‖ ≤ 1 ∧
      (∀ a, exampleProjection φ (a, a) = a) ∧ ‖exampleProjection φ‖ ≤ 3 ∧
      ¬ ∀ ε > 0, ∃ δ > 0, ∀ a : M₀, ‖a‖ ≤ 1 → l2norm M₀ τ a < δ →
          l2norm M₀ τ (exampleProjection φ ((0, 1) * (a, a))) < ε := by
  classical
  have hone : (1 : M₀) ≠ 0 := by
    intro h
    have hτ := τ.map_one
    rw [h, map_zero] at hτ
    exact zero_ne_one hτ
  letI : Nontrivial M₀ := ⟨⟨1, 0, hone⟩⟩
  let next (p : {a : M₀ // IsStarProjection a ∧ a ≠ 0}) : M₀ :=
    (exists_half_trace_subprojection hII τ p.property.1 p.property.2).choose
  have hnext (p : {a : M₀ // IsStarProjection a ∧ a ≠ 0}) :
      IsStarProjection (next p) ∧ next p ≠ 0 ∧ next p * p.val = next p ∧
        (τ.toCLM (next p)).re ≤ (τ.toCLM p.val).re / 2 :=
    (exists_half_trace_subprojection hII τ p.property.1 p.property.2).choose_spec
  let p : ℕ → {a : M₀ // IsStarProjection a ∧ a ≠ 0} :=
    Nat.rec ⟨1, IsStarProjection.one M₀, hone⟩
      (fun _ q => ⟨next q, (hnext q).1, (hnext q).2.1⟩)
  let e (j : ℕ) : M₀ := (p j).val
  have he (j : ℕ) : IsStarProjection (e j) := (p j).property.1
  have hne (j : ℕ) : e j ≠ 0 := (p j).property.2
  have hdec (j : ℕ) : e (j + 1) * e j = e (j + 1) := (hnext (p j)).2.2.1
  have hhalf (j : ℕ) : (τ.toCLM (e (j + 1))).re ≤ (τ.toCLM (e j)).re / 2 :=
    (hnext (p j)).2.2.2
  have hnonneg (j : ℕ) : 0 ≤ (τ.toCLM (e j)).re := by
    simpa only [(he j).isSelfAdjoint.star_eq, (he j).isIdempotentElem.eq] using
      (Complex.nonneg_iff.mp (τ.nonneg (e j))).1
  have hbound (j : ℕ) : (τ.toCLM (e j)).re ≤ (1 / 2 : ℝ) ^ j := by
    induction j with
    | zero => simp [e, p, τ.map_one]
    | succ j ih =>
      calc
        _ ≤ (τ.toCLM (e j)).re / 2 := hhalf j
        _ ≤ (1 / 2 : ℝ) ^ j / 2 := div_le_div_of_nonneg_right ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (j + 1) := by rw [pow_succ, div_eq_mul_inv, one_div]
  have htr : Tendsto (fun j => (τ.toCLM (e j)).re) atTop (𝓝 0) :=
    squeeze_zero hnonneg hbound (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨φ, hφone, hφnorm, hφ⟩ := exists_functional_eq_one τ e he hne hdec
  refine ⟨φ, hφone, hφnorm, fun a => ?_, norm_exampleProjection_le hφnorm, ?_⟩
  · simp [exampleProjection_apply]
  intro hcont
  obtain ⟨δ, hδ, hsmall⟩ := hcont 1 zero_lt_one
  have hl2_eq (j : ℕ) : l2norm M₀ τ (e j) = Real.sqrt (τ.toCLM (e j)).re := by
    rw [l2norm, (he j).isSelfAdjoint.star_eq, (he j).isIdempotentElem.eq]
  have hl2 : Tendsto (fun j => l2norm M₀ τ (e j)) atTop (𝓝 0) := by
    simpa only [hl2_eq, Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp htr
  obtain ⟨j, hj⟩ := (hl2.eventually (gt_mem_nhds hδ)).exists
  have hvalue : exampleProjection φ ((0, 1) * (e j, e j)) = 1 := by
    simp [exampleProjection_apply, hφ j]
  have hlt := hsmall (e j) ((he j).norm_le (e j)) hj
  rw [hvalue] at hlt
  simp [l2norm, τ.map_one] at hlt

end

end BoundedProjection
