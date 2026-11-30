module

public import BoundedProjection.Basic.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Regular representations and amenability

`ℓ²(G)`, the left and right regular representations, the group von Neumann algebra `λ(G)''`,
left translation on `ℓ∞(G)` and amenability.
-/

open scoped ENNReal ComplexOrder

public section

namespace BoundedProjection

universe u v w

noncomputable section

/-- The Hilbert space of square-summable complex functions on `G`. -/
abbrev L2G (G : Type u) := lp (fun _ : G => ℂ) 2

private theorem two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private def reindexL2 (G : Type u) (e : Equiv.Perm G) (ξ : L2G G) : L2G G :=
  ⟨fun h => ξ (e h), (memℓp_gen_iff two_toReal_pos).2 <|
    e.summable_iff.mpr ((lp.memℓp ξ).summable two_toReal_pos)⟩

private def reindexL2Equiv (G : Type u) (e : Equiv.Perm G) : L2G G ≃ₗᵢ[ℂ] L2G G where
  toFun := reindexL2 G e
  invFun := reindexL2 G e.symm
  left_inv ξ := lp.ext (funext fun h => by
    change ξ (e (e.symm h)) = ξ h
    rw [e.apply_symm_apply])
  right_inv ξ := lp.ext (funext fun h => by
    change ξ (e.symm (e h)) = ξ h
    rw [e.symm_apply_apply])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' ξ := by
    rw [lp.norm_eq_tsum_rpow two_toReal_pos, lp.norm_eq_tsum_rpow two_toReal_pos]
    congr 1
    exact e.tsum_eq (fun h => ‖ξ h‖ ^ (2 : ℝ≥0∞).toReal)

variable (G : Type u) [Group G]

/-- Left regular representation: (λ_g ξ)(h) = ξ(g⁻¹ h). -/
def leftReg (g : G) : L2G G →L[ℂ] L2G G :=
  (reindexL2Equiv G (Equiv.mulLeft g⁻¹)).toLinearIsometry.toContinuousLinearMap

/-- Right regular representation: (ρ_g ξ)(h) = ξ(h g). -/
def rightReg (g : G) : L2G G →L[ℂ] L2G G :=
  (reindexL2Equiv G (Equiv.mulRight g)).toLinearIsometry.toContinuousLinearMap

@[simp]
theorem leftReg_apply (g : G) (ξ : L2G G) (h : G) : leftReg G g ξ h = ξ (g⁻¹ * h) := (rfl)

@[simp]
theorem rightReg_apply (g : G) (ξ : L2G G) (h : G) : rightReg G g ξ h = ξ (h * g) := (rfl)

theorem leftReg_isometry (g : G) : Isometry (leftReg G g) :=
  (reindexL2Equiv G (Equiv.mulLeft g⁻¹)).isometry

theorem rightReg_isometry (g : G) : Isometry (rightReg G g) :=
  (reindexL2Equiv G (Equiv.mulRight g)).isometry

@[simp]
theorem leftReg_mul (g h : G) : leftReg G g * leftReg G h = leftReg G (g * h) := by
  ext ξ k
  simp [mul_assoc]

@[simp]
theorem rightReg_mul (g h : G) : rightReg G g * rightReg G h = rightReg G (g * h) := by
  ext ξ k
  simp [mul_assoc]

@[simp]
theorem star_leftReg (g : G) : star (leftReg G g) = leftReg G g⁻¹ := by
  change star (reindexL2Equiv G (Equiv.mulLeft g⁻¹) : L2G G →L[ℂ] L2G G) = _
  rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.adjoint_eq_symm]
  apply ContinuousLinearMap.ext
  intro ξ
  apply lp.ext
  funext k
  change ξ ((Equiv.mulLeft g⁻¹).symm k) = ξ (g⁻¹⁻¹ * k)
  simp only [Equiv.mulLeft_symm_apply]

@[simp]
theorem star_rightReg (g : G) : star (rightReg G g) = rightReg G g⁻¹ := by
  change star (reindexL2Equiv G (Equiv.mulRight g) : L2G G →L[ℂ] L2G G) = _
  rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.adjoint_eq_symm]
  apply ContinuousLinearMap.ext
  intro ξ
  apply lp.ext
  funext k
  change ξ ((Equiv.mulRight g).symm k) = ξ (k * g⁻¹)
  simp only [Equiv.mulRight_symm_apply]

private theorem star_range_leftReg : star (Set.range (leftReg G)) = Set.range (leftReg G) := by
  ext T
  change star T ∈ Set.range (leftReg G) ↔ T ∈ Set.range (leftReg G)
  constructor <;> rintro ⟨g, hg⟩
  · exact ⟨g⁻¹, by rw [← star_leftReg, hg, star_star]⟩
  · exact ⟨g⁻¹, by rw [← star_leftReg, hg]⟩

/-- L(G) = λ(G)'' as a `VonNeumannAlgebra (L2G G)` (double commutant of λ(G)). -/
def groupVNA : VonNeumannAlgebra (L2G G) where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (Set.range (leftReg G)) : Set (L2G G →L[ℂ] L2G G))
  centralizer_centralizer' := by
    let S : Set (L2G G →L[ℂ] L2G G) := StarSubalgebra.centralizer ℂ
      (StarSubalgebra.centralizer ℂ (Set.range (leftReg G)) : Set (L2G G →L[ℂ] L2G G))
    change S.centralizer.centralizer = S
    dsimp only [S]
    rw [StarSubalgebra.coe_centralizer_centralizer, Set.centralizer_centralizer_centralizer]

@[simp]
theorem coe_groupVNA :
    (groupVNA G : Set (L2G G →L[ℂ] L2G G)) = (Set.range (leftReg G)).centralizer.centralizer := by
  change (StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ (Set.range (leftReg G)) :
    Set (L2G G →L[ℂ] L2G G)) : Set (L2G G →L[ℂ] L2G G)) = _
  rw [StarSubalgebra.coe_centralizer_centralizer, star_range_leftReg, Set.union_self]

theorem leftReg_mem_groupVNA (g : G) : leftReg G g ∈ groupVNA G := by
  rw [← SetLike.mem_coe, coe_groupVNA]
  exact Set.subset_centralizer_centralizer ⟨g, rfl⟩

/-- Left translation on ℓ∞(G): (g · f)(h) = f(g⁻¹ h). -/
def leftTranslate (g : G) (f : lp (fun _ : G => ℂ) ∞) : lp (fun _ : G => ℂ) ∞ :=
  ⟨fun h => f (g⁻¹ * h), memℓp_infty ⟨‖f‖, by
    rintro _ ⟨h, rfl⟩
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero f (g⁻¹ * h)⟩⟩

@[simp]
theorem leftTranslate_apply (g : G) (f : lp (fun _ : G => ℂ) ∞) (h : G) :
    leftTranslate G g f h = f (g⁻¹ * h) := (rfl)

@[simp]
theorem norm_leftTranslate (g : G) (f : lp (fun _ : G => ℂ) ∞) :
    ‖leftTranslate G g f‖ = ‖f‖ := by
  apply le_antisymm
  · exact lp.norm_le_of_forall_le (norm_nonneg _) fun h =>
      lp.norm_apply_le_norm ENNReal.top_ne_zero f (g⁻¹ * h)
  · apply lp.norm_le_of_forall_le (norm_nonneg _)
    intro h
    simpa only [leftTranslate_apply, inv_mul_cancel_left] using
      lp.norm_apply_le_norm ENNReal.top_ne_zero (leftTranslate G g f) (g * h)

/-- G is amenable: ℓ∞(G) has a left-invariant mean. -/
@[expose]
def IsAmenableGroup : Prop :=
  ∃ m : lp (fun _ : G => ℂ) ∞ →L[ℂ] ℂ, m 1 = 1 ∧ (∀ f, (∀ g, 0 ≤ f g) → 0 ≤ m f) ∧
    ∀ g f, m (leftTranslate G g f) = m f

end

end BoundedProjection
