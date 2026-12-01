import BoundedProjection.Literature.Bridge
import OAI.Analysis.BoundedHochschild.FiniteTracialDecomposition
import OAI.Analysis.BoundedHochschild.PositiveCompleteAdditivity

/-!
# Normal states detecting central projections

Transfer of normality between two preduals, and a normal state that detects every nonzero
central projection when the predual is separable.
-/

open scoped ComplexOrder
open Filter Topology TopologicalSpace
open OAI.BoundedHochschild OAI.BoundedHochschild.KadisonRingrose OAI.HochschildNormalPart

namespace BoundedProjection

universe u

noncomputable section

variable {M X Y : Type u} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

theorem traceInPredual_change
    (e : StrongDual ℂ X ≃ₗᵢ⋆[ℂ] M) (e' : StrongDual ℂ Y ≃ₗᵢ⋆[ℂ] M)
    (ψ : M →ₚ[ℂ] ℂ) (hψ : TraceInPredual e ψ) : TraceInPredual e' ψ :=
  positive_normal_of_completelyAdditive e' ψ
    (normal_completelyAdditive e ((mem_normalDual e (positiveFunctionalCLM ψ)).mpr hψ))

private theorem state_norm (ψ : M →ₚ[ℂ] ℂ) (hψ : ψ 1 = 1) : ‖positiveFunctionalCLM ψ‖ = 1 := by
  let ψc : M →P[ℂ] ℂ := { __ := positiveFunctionalCLM ψ, monotone' := ψ.monotone }
  have h := ψc.ofReal_opNorm_eq_map_one
  change (↑‖positiveFunctionalCLM ψ‖ : ℂ) = ψ 1 at h
  simpa only [hψ, Complex.ofReal_re, Complex.one_re] using congrArg Complex.re h

private theorem exists_state_sequence [Nontrivial M] [SeparableSpace X]
    (e : StrongDual ℂ X ≃ₗᵢ⋆[ℂ] M) :
    ∃ ρ : ℕ → M →ₚ[ℂ] ℂ, (∀ n, TraceInPredual e (ρ n)) ∧ (∀ n, ρ n 1 = 1) ∧
      ∀ p : M, IsStarProjection p → (∀ n, ρ n p = 0) → p = 0 := by
  classical
  let S := {z : X // ∃ ρ : M →ₚ[ℂ] ℂ, ρ 1 = 1 ∧ ∀ a, ρ a = star (e.symm a z)}
  letI : Nonempty S := by
    obtain ⟨ρ, ⟨z, hz⟩, hρ, _, _⟩ :=
      exists_normal_state_on_projection e (IsStarProjection.one M) one_ne_zero
    exact ⟨⟨z, ρ, hρ, hz⟩⟩
  obtain ⟨s, hs⟩ := exists_dense_seq S
  let ρ (n : ℕ) : M →ₚ[ℂ] ℂ := (s n).property.choose
  have hρ1 (n : ℕ) : ρ n 1 = 1 := (s n).property.choose_spec.1
  have hρ (n : ℕ) (a : M) : ρ n a = star (e.symm a (s n : X)) :=
    (s n).property.choose_spec.2 a
  refine ⟨ρ, fun n => ⟨s n, hρ n⟩, hρ1, ?_⟩
  intro p hp hzero
  by_contra hp0
  obtain ⟨ρ₀, ⟨z, hz⟩, hρ₀1, hρ₀p, _⟩ := exists_normal_state_on_projection e hp hp0
  have hz' : star (e.symm p z) = 1 := (hz p).symm.trans hρ₀p
  have hc : Continuous (fun x : S => star (e.symm p (x : X))) :=
    ((e.symm p).continuous.comp continuous_subtype_val).star
  have heq : (fun x : S => star (e.symm p (x : X))) = fun _ => (0 : ℂ) :=
    hs.equalizer hc continuous_const (funext fun n => (hρ n p).symm.trans (hzero n))
  exact one_ne_zero (hz'.symm.trans (congrFun heq ⟨z, ρ₀, hρ₀1, hz⟩))

theorem exists_normal_state_detecting_projections [Nontrivial M] [SeparableSpace X]
    (e : StrongDual ℂ X ≃ₗᵢ⋆[ℂ] M) :
    ∃ ψ : M →ₚ[ℂ] ℂ, TraceInPredual e ψ ∧ ψ 1 = 1 ∧
      ∀ p : M, IsStarProjection p → ψ p = 0 → p = 0 := by
  obtain ⟨ρ, hρ, hρ1, hdetect⟩ := exists_state_sequence e
  let w (n : ℕ) : ℝ := 1 / 2 / 2 ^ n
  have hw (n : ℕ) : 0 < w n := by dsimp [w]; positivity
  have hw1 : HasSum w 1 := hasSum_geometric_two' 1
  let f (n : ℕ) : StrongDual ℂ M := (w n : ℂ) • positiveFunctionalCLM (ρ n)
  have hf : Summable f := hw1.summable.of_norm_bounded fun n => by
    rw [show ‖f n‖ = ‖(w n : ℂ) • positiveFunctionalCLM (ρ n)‖ from rfl,
      norm_smul, state_norm (ρ n) (hρ1 n), mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hw n)]
  let g : StrongDual ℂ M := ∑' n, f n
  have hgn : g ∈ normalDual e := by
    have ht (s : Finset ℕ) : (∑ n ∈ s, f n) ∈ normalDual e :=
      (normalDual e).sum_mem fun n _ =>
        (normalDual e).smul_mem _ ((mem_normalDual e _).mpr (hρ n))
    exact (normalDual_closed e).mem_of_tendsto hf.hasSum (Eventually.of_forall ht)
  have hf_apply (n : ℕ) (a : M) : f n a = (w n : ℂ) * ρ n a := rfl
  have hg (a : M) : HasSum (fun n => (w n : ℂ) * ρ n a) (g a) := by
    have h := (ContinuousLinearMap.apply ℂ ℂ a).hasSum hf.hasSum
    simpa only [ContinuousLinearMap.apply_apply, hf_apply] using h
  let ψ : M →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ g.toLinearMap fun a ha => by
    have hc : IsClosed {z : ℂ | 0 ≤ z} := by
      rw [show {z : ℂ | 0 ≤ z} = Complex.re ⁻¹' Set.Ici 0 ∩ Complex.im ⁻¹' {0} from
        Set.ext fun z => by
          change 0 ≤ z ↔ 0 ≤ z.re ∧ z.im = 0
          exact Complex.nonneg_iff.trans (and_congr_right fun _ => eq_comm)]
      exact (isClosed_Ici.preimage Complex.continuous_re).inter
        (isClosed_singleton.preimage Complex.continuous_im)
    exact hc.mem_of_tendsto (hg a) (Eventually.of_forall fun t =>
      Finset.sum_nonneg fun n _ =>
        mul_nonneg (Complex.zero_le_real.mpr (hw n).le) ((ρ n).map_nonneg ha))
  have hψ1 : ψ 1 = 1 := by
    change g 1 = 1
    have h := Complex.ofRealCLM.hasSum hw1
    apply (hg 1).unique
    simpa only [hρ1, mul_one, Complex.ofRealCLM_apply, Complex.ofReal_one] using h
  refine ⟨ψ, (mem_normalDual e g).mp hgn, hψ1, ?_⟩
  intro p hp hzero
  apply hdetect p hp
  intro n
  have hnonneg (k : ℕ) : 0 ≤ w k * (ρ k p).re :=
    mul_nonneg (hw k).le (Complex.nonneg_iff.mp ((ρ k).map_nonneg hp.nonneg)).1
  have hsum : HasSum (fun k => w k * (ρ k p).re) 0 := by
    simpa only [Complex.reCLM_apply, Complex.re_ofReal_mul, show g p = 0 from hzero,
      Complex.zero_re] using Complex.reCLM.hasSum (hg p)
  have hn := hsum.summable.le_tsum n (fun k _ => hnonneg k)
  rw [hsum.tsum_eq] at hn
  have hre : (ρ n p).re = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hn (hw n))
      (Complex.nonneg_iff.mp ((ρ n).map_nonneg hp.nonneg)).1
  exact Complex.ext hre (Complex.nonneg_iff.mp ((ρ n).map_nonneg hp.nonneg)).2.symm

end

end BoundedProjection
