module

public import BoundedProjection.Section1.InvariantMean
public import BoundedProjection.Section4.Theorem11

/-!
# Corollary 1.3

`L(G)` is complemented in `B(ℓ²(G))` if and only if `G` is amenable.
-/

open scoped Topology ENNReal NNReal BigOperators CStarAlgebra ComplexOrder
open Filter

@[expose] public section

namespace BoundedProjection

universe u v w

noncomputable section

/-- Corollary 1.3. -/
theorem corollary_1_3 (G : Type u) [Group G] :
    (∃ P : (L2G G →L[ℂ] L2G G) →L[ℂ] groupVNA G, ∀ m : groupVNA G, P m = m) ↔
      IsAmenableGroup G := by
  constructor
  · rintro ⟨P, hP⟩
    let _ : WStarAlgebra (groupVNA G) := vonNeumannAlgebra_wstar (groupVNA G)
    let _ := CStarAlgebra.spectralOrder (groupVNA G)
    let _ := CStarAlgebra.spectralOrderedRing (groupVNA G)
    let _ := CStarAlgebra.spectralOrder (L2G G →L[ℂ] L2G G)
    let _ := CStarAlgebra.spectralOrderedRing (L2G G →L[ℂ] L2G G)
    let j : groupVNA G →⋆ₐ[ℂ] (L2G G →L[ℂ] L2G G) := (groupVNA G).toStarSubalgebra.subtype
    obtain ⟨E, hfix, hnorm⟩ := theorem_1_1 j.toNonUnitalStarAlgHom P hP
    have hE (y : groupVNA G) : E (j y) = y := hfix y
    obtain ⟨hmod, hpos⟩ := tomiyama j E hE hnorm
    let inclusion := (LinearMap.ofClass j).mkContinuous 1 fun x => by
      change ‖j x‖ ≤ 1 * ‖x‖
      simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le j x
    let multiplier := (LinearMap.ofClass (groupMultiplier G)).mkContinuous 1 fun f => by
      change ‖groupMultiplier G f‖ ≤ 1 * ‖f‖
      simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le (groupMultiplier G) f
    let m : lp (fun _ : G => ℂ) ∞ →L[ℂ] ℂ :=
      (groupVectorState G).comp (inclusion.comp (E.comp multiplier))
    refine ⟨m, ?_, ?_, ?_⟩
    · change groupVectorState G (j (E (groupMultiplier G 1))) = 1
      rw [map_one (groupMultiplier G), ← map_one j, hE, map_one j, groupVectorState_one]
    · intro f hf
      change 0 ≤ groupVectorState G (j (E (groupMultiplier G f)))
      have hp := hpos _ (groupMultiplier_nonneg G f hf)
      obtain ⟨b, hb, _, hs⟩ :=
        CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts hp.1 hp.2
      have hsquare : E (groupMultiplier G f) = star b * b := by
        simpa only [sub_zero, hb.star_eq] using hs.symm
      rw [hsquare, map_mul j, map_star j]
      exact groupVectorState_nonneg G (star_mul_self_nonneg (j b))
    · intro g f
      let a : groupVNA G := ⟨leftReg G g, leftReg_mem_groupVNA G g⟩
      change groupVectorState G (j (E (groupMultiplier G (leftTranslate G g f)))) =
        groupVectorState G (j (E (groupMultiplier G f)))
      rw [groupMultiplier_leftTranslate]
      change groupVectorState G (j (E (j a * groupMultiplier G f * j (star a)))) = _
      rw [hmod, map_mul j, map_mul j, map_star j]
      exact groupVectorState_leftReg_conj G g (E (groupMultiplier G f))
  · intro h
    obtain ⟨E, hE, _⟩ := contractive_groupProjection_of_amenable G h
    exact ⟨E, hE⟩

end

end BoundedProjection
