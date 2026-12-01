import BoundedProjection.Section4.Theorem11
import BoundedProjection.Literature.Concrete
import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap

/-!
# Corollary 1.2

A nonzero von Neumann algebra `M ⊂ B(H)` is complemented in `B(H)` if and only if it is injective,
and its projection constant is `1` if `M` is injective and `∞` otherwise.
-/

open scoped Topology ENNReal NNReal BigOperators CStarAlgebra ComplexOrder
open Filter

namespace BoundedProjection

universe u v w

noncomputable section

private theorem exists_contractive_concrete_projection {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (P : (H →L[ℂ] H) →L[ℂ] M) (hP : ∀ m : M, P m = m) :
    ∃ E : (H →L[ℂ] H) →L[ℂ] M, (∀ m : M, E m = m) ∧ ‖E‖ ≤ 1 := by
  let _ : WStarAlgebra M := vonNeumannAlgebra_wstar M
  exact theorem_1_1 M.toStarSubalgebra.subtype.toNonUnitalStarAlgHom P hP

/-- Corollary 1.2, first part. -/
theorem corollary_1_2 {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) :
    (∃ P : (H →L[ℂ] H) →L[ℂ] M, ∀ m : M, P m = m) ↔ IsInjectiveCStar.{u, u, u} M := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨E, hE, hnorm⟩ := exists_contractive_concrete_projection M P hP
    exact injective_of_contractive_projection M E hE hnorm
  · intro h
    let _ := CStarAlgebra.spectralOrder M
    let _ := CStarAlgebra.spectralOrderedRing M
    let _ := CStarAlgebra.spectralOrder (H →L[ℂ] H)
    let _ := CStarAlgebra.spectralOrderedRing (H →L[ℂ] H)
    let j : M →⋆ₐ[ℂ] (H →L[ℂ] H) := M.toStarSubalgebra.subtype
    obtain ⟨ψ, hψ⟩ := h M (H →L[ℂ] H) j Subtype.val_injective
      (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap (StarAlgHom.id ℂ M))
    obtain ⟨C, hC⟩ := PositiveLinearMap.exists_norm_apply_le (.ofClass ψ)
    exact ⟨ψ.toLinearMap.mkContinuous C hC, hψ⟩

/-- The projection constant of `M` in `B(H)`: the infimum of `‖P‖` over the bounded projections
`P` from `B(H)` onto `M`. -/
def projectionConstant {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) : ℝ≥0∞ :=
  ⨅ (P : (H →L[ℂ] H) →L[ℂ] M) (_ : ∀ m : M, P m = m), (‖P‖₊ : ℝ≥0∞)

/-- Corollary 1.2, second part. -/
theorem corollary_1_2_projectionConstant {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] (M : VonNeumannAlgebra H) :
    (IsInjectiveCStar.{u, u, u} M → projectionConstant M = 1) ∧
      (¬ IsInjectiveCStar.{u, u, u} M → projectionConstant M = ⊤) := by
  constructor
  · intro h
    obtain ⟨P, hP⟩ := (corollary_1_2 M).mpr h
    obtain ⟨E, hE, hnorm⟩ := exists_contractive_concrete_projection M P hP
    apply le_antisymm
    · exact (iInf_le_of_le E (iInf_le_of_le hE le_rfl)).trans
        (by exact_mod_cast hnorm)
    · refine le_iInf fun Q => le_iInf fun hQ => ?_
      have hnormQ : 1 ≤ ‖Q‖ := by
        have hfix : Q 1 = 1 := hQ 1
        have : Nontrivial M := (M.toStarSubalgebra.subtype).domain_nontrivial
        simpa [hfix] using Q.le_opNorm 1
      exact_mod_cast hnormQ
  · intro h
    apply top_unique
    refine le_iInf fun P => le_iInf fun hP => ?_
    exact (h ((corollary_1_2 M).mp ⟨P, hP⟩)).elim

end

end BoundedProjection
