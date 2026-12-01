import BoundedProjection.Literature.Concrete
import BoundedProjection.Basic.Group
import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional

/-!
# Invariant means and projections onto L(G)

Multiplication operators of `ℓ∞(G)`, the invariant mean obtained from a conditional expectation
onto `L(G)`, and the projection onto `L(G)` obtained from an invariant mean.
-/

open scoped ENNReal CStarAlgebra ComplexOrder InnerProductSpace

namespace BoundedProjection

universe u v w

noncomputable section

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

/-- On operators on `ℓ²(G)` the spectral order is used, not the Loewner order from Mathlib. -/
local instance (priority := high) (G : Type u) : PartialOrder (lp (fun _ : G => ℂ) 2 →L[ℂ]
    lp (fun _ : G => ℂ) 2) :=
  CStarAlgebra.spectralOrder _

local notation "ℓ∞[" G "]" => lp (fun _ : G => ℂ) ∞
local notation "𝓑[" G "]" => L2G G →L[ℂ] L2G G

private theorem spectral_nonneg_exists_star_mul_self {A : Type u} [CStarAlgebra A]
    {x : A} (hx : 0 ≤ x) : ∃ a, x = star a * a := by
  obtain ⟨a, ha, _, h⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts hx.1 hx.2
  exact ⟨a, by simpa only [sub_zero, ha.star_eq] using h.symm⟩

variable (G : Type u)

private def boundedGroupFunction (f : G → ℂ) (C : ℝ) (hC : ∀ g, ‖f g‖ ≤ C) :
    ℓ∞[G] :=
  ⟨f, memℓp_infty ⟨C, by rintro _ ⟨g, rfl⟩; exact hC g⟩⟩

private theorem exists_star_mul_self {f : ℓ∞[G]} (hf : ∀ g, 0 ≤ f g) :
    ∃ r : ℓ∞[G], star r * r = f := by
  let r := boundedGroupFunction G (fun g => (√(f g).re : ℂ)) (√‖f‖) fun g => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((Complex.re_le_norm _).trans
      (lp.norm_apply_le_norm ENNReal.top_ne_zero f g))
  refine ⟨r, lp.ext (funext fun g => ?_)⟩
  change star (√(f g).re : ℂ) * (√(f g).re : ℂ) = f g
  have hg := Complex.nonneg_iff.mp (hf g)
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt hg.1]
  exact Complex.ext rfl hg.2

private theorem norm_mul_apply_le (f : ℓ∞[G]) (ξ : L2G G) (g : G) :
    ‖f g * ξ g‖ ≤ ‖((‖f‖ : ℂ) • ξ) g‖ := by
  change ‖f g * ξ g‖ ≤ ‖(‖f‖ : ℂ) * ξ g‖
  rw [norm_mul, norm_mul, Complex.norm_real, norm_norm]
  exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero f g)
    (norm_nonneg _)

private def multiplyVector (f : ℓ∞[G]) (ξ : L2G G) : L2G G :=
  ⟨fun g => f g * ξ g, (lp.memℓp ((‖f‖ : ℂ) • ξ)).mono' (norm_mul_apply_le G f ξ)⟩

private def multiplicationOperator (f : ℓ∞[G]) : 𝓑[G] :=
  LinearMap.mkContinuous
    { toFun := multiplyVector G f
      map_add' := fun ξ η => lp.ext (funext fun g => mul_add (f g) (ξ g) (η g))
      map_smul' := fun c ξ => lp.ext (funext fun g => mul_left_comm (f g) c (ξ g)) }
    ‖f‖ fun ξ => by
      change ‖multiplyVector G f ξ‖ ≤ ‖f‖ * ‖ξ‖
      calc
        ‖multiplyVector G f ξ‖ ≤ ‖(‖f‖ : ℂ) • ξ‖ := by
          exact lp.norm_mono (by norm_num) (norm_mul_apply_le G f ξ)
        _ = _ := by rw [norm_smul, Complex.norm_real, norm_norm]

private theorem multiplicationOperator_apply (f : ℓ∞[G]) (ξ : L2G G) (g : G) :
    multiplicationOperator G f ξ g = f g * ξ g := rfl

/-- The unital star representation of bounded functions by diagonal multiplication. -/
def groupMultiplier : ℓ∞[G] →⋆ₐ[ℂ] 𝓑[G] where
  toFun := multiplicationOperator G
  map_one' := by ext ξ g; simp [multiplicationOperator_apply]
  map_mul' f k := by ext ξ g; simp [multiplicationOperator_apply, mul_assoc]
  map_zero' := by ext ξ g; simp [multiplicationOperator_apply]
  map_add' f k := by ext ξ g; simp [multiplicationOperator_apply, add_mul]
  commutes' c := by ext ξ g; simp [multiplicationOperator_apply, Algebra.algebraMap_eq_smul_one]
  map_star' f := by
    apply ContinuousLinearMap.ext
    intro ξ
    apply ext_inner_right ℂ
    intro η
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    simp only [lp.inner_eq_tsum, multiplicationOperator_apply, lp.star_apply]
    congr 1
    funext g
    simp [mul_assoc, mul_left_comm, mul_comm]

@[simp]
theorem groupMultiplier_apply (f : ℓ∞[G]) (ξ : L2G G) (g : G) :
    groupMultiplier G f ξ g = f g * ξ g := by
  exact multiplicationOperator_apply G f ξ g

theorem groupMultiplier_nonneg (f : ℓ∞[G]) (hf : ∀ g, 0 ≤ f g) :
    0 ≤ groupMultiplier G f := by
  obtain ⟨r, rfl⟩ := exists_star_mul_self G hf
  rw [map_mul, map_star]
  exact star_mul_self_nonneg _

variable [Group G]

theorem groupMultiplier_leftTranslate (g : G) (f : ℓ∞[G]) :
    groupMultiplier G (leftTranslate G g f) =
      leftReg G g * groupMultiplier G f * star (leftReg G g) := by
  ext ξ k
  simp

theorem rightReg_commutes_groupVNA (g : G) (y : groupVNA G) :
    rightReg G g * (y : 𝓑[G]) = (y : 𝓑[G]) * rightReg G g := by
  have h : (y : 𝓑[G]) ∈ (Set.range (leftReg G)).centralizer.centralizer := by
    rw [← coe_groupVNA]
    exact y.property
  apply Set.mem_centralizer_iff.mp h (rightReg G g)
  rintro _ ⟨k, rfl⟩
  ext ξ j
  simp [mul_assoc]

private def deltaOne : L2G G := by
  classical
  exact lp.single 2 (1 : G) (1 : ℂ)

private theorem norm_deltaOne : ‖deltaOne G‖ = 1 := by
  simp [deltaOne, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]

private theorem star_leftReg_deltaOne (g : G) :
    star (leftReg G g) (deltaOne G) = rightReg G g (deltaOne G) := by
  classical
  apply lp.ext
  funext k
  have h : g * k = 1 ↔ k * g = 1 := by
    rw [mul_eq_one_iff_eq_inv', mul_eq_one_iff_eq_inv]
  simp [deltaOne, lp.single_apply, Pi.single_apply, h]

/-- The vector functional at the identity vector in the regular representation. -/
def groupVectorState : 𝓑[G] →L[ℂ] ℂ :=
  (innerSL ℂ (deltaOne G)).comp (ContinuousLinearMap.apply ℂ (L2G G) (deltaOne G))

@[simp]
theorem groupVectorState_one : groupVectorState G 1 = 1 := by
  change ⟪deltaOne G, deltaOne G⟫_ℂ = 1
  simp [inner_self_eq_norm_sq_to_K, norm_deltaOne]

theorem groupVectorState_nonneg {T : 𝓑[G]} (hT : 0 ≤ T) :
    0 ≤ groupVectorState G T := by
  obtain ⟨S, rfl⟩ := spectral_nonneg_exists_star_mul_self hT
  change 0 ≤ ⟪deltaOne G, star S (S (deltaOne G))⟫_ℂ
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [← inner_self_ofReal_re]
  exact (RCLike.ofReal_nonneg (K := ℂ)).mpr inner_self_nonneg

theorem groupVectorState_leftReg_conj (g : G) (y : groupVNA G) :
    groupVectorState G (leftReg G g * (y : 𝓑[G]) * star (leftReg G g)) =
      groupVectorState G y := by
  change ⟪deltaOne G, leftReg G g (y.val (star (leftReg G g) (deltaOne G)))⟫_ℂ =
    ⟪deltaOne G, y.val (deltaOne G)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    star_leftReg_deltaOne]
  have h := DFunLike.congr_fun (rightReg_commutes_groupVNA G g y) (deltaOne G)
  change rightReg G g (y.val (deltaOne G)) = y.val (rightReg G g (deltaOne G)) at h
  rw [← h]
  exact LinearIsometry.inner_map_map
    ⟨(rightReg G g).toLinearMap, (rightReg_isometry G g).norm_map_of_map_zero (map_zero _)⟩ _ _

omit [Group G] in
private theorem norm_mean_le_one (m : ℓ∞[G] →L[ℂ] ℂ) (hm : m 1 = 1)
    (hpos : ∀ f : ℓ∞[G], (∀ g, 0 ≤ f g) → 0 ≤ m f) : ‖m‖ ≤ 1 := by
  have hmono : Monotone m := by
    intro a b hab
    rw [← sub_nonneg, ← map_sub]
    obtain ⟨f, hf⟩ := spectral_nonneg_exists_star_mul_self (sub_nonneg.mpr hab)
    apply hpos
    intro g
    rw [hf]
    exact star_mul_self_nonneg (f g)
  have h := ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mp hmono
  rw [hm] at h
  exact (Complex.ofReal_injective (h.trans Complex.ofReal_one.symm)).le

private theorem rightReg_one : rightReg G 1 = 1 := by
  ext ξ g
  simp

private theorem rightReg_mul_star (g : G) : rightReg G g * star (rightReg G g) = 1 := by
  rw [star_rightReg, rightReg_mul, mul_inv_cancel, rightReg_one]

private theorem star_rightReg_mul (g : G) : star (rightReg G g) * rightReg G g = 1 := by
  rw [star_rightReg, rightReg_mul, inv_mul_cancel, rightReg_one]

private def rightConjugate (g : G) (x : 𝓑[G]) : 𝓑[G] :=
  rightReg G g * x * star (rightReg G g)

private theorem rightConjugate_mul (g h : G) (x : 𝓑[G]) :
    rightConjugate G g (rightConjugate G h x) = rightConjugate G (g * h) x := by
  simp only [rightConjugate, ← rightReg_mul G g h, star_mul, mul_assoc]

private theorem norm_rightConjugate_apply_le (g : G) (x : 𝓑[G]) (ξ : L2G G) :
    ‖rightConjugate G g x ξ‖ ≤ ‖x‖ * ‖ξ‖ := by
  have hρ (h : G) (ζ : L2G G) : ‖rightReg G h ζ‖ = ‖ζ‖ :=
    (rightReg_isometry G h).norm_map_of_map_zero (map_zero _) ζ
  change ‖rightReg G g (x (star (rightReg G g) ξ))‖ ≤ _
  rw [star_rightReg, hρ]
  simpa only [hρ] using x.le_opNorm (rightReg G g⁻¹ ξ)

private def conjCoefficient (x : 𝓑[G]) (η ξ : L2G G) : ℓ∞[G] :=
  boundedGroupFunction G (fun g => ⟪η, rightConjugate G g x ξ⟫_ℂ) (‖x‖ * ‖ξ‖ * ‖η‖)
    fun g => (norm_inner_le_norm _ _).trans <| by
      rw [mul_comm _ ‖η‖]
      exact mul_le_mul_of_nonneg_left (norm_rightConjugate_apply_le G g x ξ) (norm_nonneg _)

private theorem conjCoefficient_apply (x : 𝓑[G]) (η ξ : L2G G) (g : G) :
    conjCoefficient G x η ξ g = ⟪η, rightConjugate G g x ξ⟫_ℂ := rfl

private theorem norm_conjCoefficient_le (x : 𝓑[G]) (η ξ : L2G G) :
    ‖conjCoefficient G x η ξ‖ ≤ ‖x‖ * ‖ξ‖ * ‖η‖ := by
  apply lp.norm_le_of_forall_le (by positivity)
  intro g
  rw [conjCoefficient_apply]
  calc
    ‖⟪η, rightConjugate G g x ξ⟫_ℂ‖ ≤ ‖η‖ * ‖rightConjugate G g x ξ‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖x‖ * ‖ξ‖ * ‖η‖ := by
      rw [mul_comm _ ‖η‖]
      exact mul_le_mul_of_nonneg_left (norm_rightConjugate_apply_le G g x ξ) (norm_nonneg _)

private theorem conjCoefficient_add_left (x : 𝓑[G]) (η₁ η₂ ξ : L2G G) :
    conjCoefficient G x (η₁ + η₂) ξ =
      conjCoefficient G x η₁ ξ + conjCoefficient G x η₂ ξ :=
  lp.ext (funext fun _ => inner_add_left _ _ _)

private theorem conjCoefficient_smul_left (x : 𝓑[G]) (c : ℂ) (η ξ : L2G G) :
    conjCoefficient G x (c • η) ξ = star c • conjCoefficient G x η ξ :=
  lp.ext (funext fun _ => inner_smul_left _ _ _)

private theorem conjCoefficient_add_right (x : 𝓑[G]) (η ξ₁ ξ₂ : L2G G) :
    conjCoefficient G x η (ξ₁ + ξ₂) =
      conjCoefficient G x η ξ₁ + conjCoefficient G x η ξ₂ :=
  lp.ext (funext fun _ => by simp [conjCoefficient_apply])

private theorem conjCoefficient_smul_right (x : 𝓑[G]) (c : ℂ) (η ξ : L2G G) :
    conjCoefficient G x η (c • ξ) = c • conjCoefficient G x η ξ :=
  lp.ext (funext fun _ => by simp [conjCoefficient_apply, smul_eq_mul])

private def meanDual (m : ℓ∞[G] →L[ℂ] ℂ) (hm : ‖m‖ ≤ 1) (x : 𝓑[G]) (ξ : L2G G) :
    StrongDual ℂ (L2G G) :=
  LinearMap.mkContinuous
    { toFun := fun η => star (m (conjCoefficient G x η ξ))
      map_add' := fun η₁ η₂ => by rw [conjCoefficient_add_left, map_add, star_add]
      map_smul' := fun c η => by
        simp [conjCoefficient_smul_left, smul_eq_mul] }
    (‖x‖ * ‖ξ‖) fun η => by
      change ‖star (m (conjCoefficient G x η ξ))‖ ≤ _
      rw [norm_star]
      exact (m.le_opNorm _).trans <|
        (mul_le_of_le_one_left (norm_nonneg _) hm).trans (norm_conjCoefficient_le G x η ξ)

private theorem meanDual_apply (m : ℓ∞[G] →L[ℂ] ℂ) (hm : ‖m‖ ≤ 1) (x : 𝓑[G])
    (ξ η : L2G G) : meanDual G m hm x ξ η = star (m (conjCoefficient G x η ξ)) := rfl

private theorem norm_meanDual_le (m : ℓ∞[G] →L[ℂ] ℂ) (hm : ‖m‖ ≤ 1) (x : 𝓑[G])
    (ξ : L2G G) : ‖meanDual G m hm x ξ‖ ≤ ‖x‖ * ‖ξ‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

private def meanForm (m : ℓ∞[G] →L[ℂ] ℂ) (hm : ‖m‖ ≤ 1) (x : 𝓑[G]) :
    L2G G →L⋆[ℂ] StrongDual ℂ (L2G G) :=
  LinearMap.mkContinuous
    { toFun := meanDual G m hm x
      map_add' := fun ξ₁ ξ₂ => ContinuousLinearMap.ext fun η => by
        simp [meanDual_apply, conjCoefficient_add_right, star_add]
      map_smul' := fun c ξ => ContinuousLinearMap.ext fun η => by
        simp [meanDual_apply, conjCoefficient_smul_right, smul_eq_mul] }
    ‖x‖ (norm_meanDual_le G m hm x)

private def averagedOperator (m : ℓ∞[G] →L[ℂ] ℂ) (hm : ‖m‖ ≤ 1) (x : 𝓑[G]) : 𝓑[G] :=
  InnerProductSpace.continuousLinearMapOfBilin (meanForm G m hm x)

private theorem inner_averagedOperator (m : ℓ∞[G] →L[ℂ] ℂ) (hm : ‖m‖ ≤ 1) (x : 𝓑[G])
    (η ξ : L2G G) : ⟪η, averagedOperator G m hm x ξ⟫_ℂ = m (conjCoefficient G x η ξ) := by
  rw [← inner_conj_symm, averagedOperator, InnerProductSpace.continuousLinearMapOfBilin_apply]
  change star (meanDual G m hm x ξ η) = _
  rw [meanDual_apply, star_star]

private theorem norm_averagedOperator_le (m : ℓ∞[G] →L[ℂ] ℂ) (hm : ‖m‖ ≤ 1) (x : 𝓑[G]) :
    ‖averagedOperator G m hm x‖ ≤ ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ξ => ?_
  change ‖(InnerProductSpace.toDual ℂ (L2G G)).symm (meanDual G m hm x ξ)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact norm_meanDual_le G m hm x ξ

private theorem conjCoefficient_translate (g : G) (x : 𝓑[G]) (η ξ : L2G G) :
    conjCoefficient G x (star (rightReg G g) η) (star (rightReg G g) ξ) =
      leftTranslate G g⁻¹ (conjCoefficient G x η ξ) := by
  apply lp.ext
  funext h
  simp only [conjCoefficient_apply, leftTranslate_apply, inv_inv]
  rw [← rightConjugate_mul]
  change ⟪star (rightReg G g) η, rightConjugate G h x (star (rightReg G g) ξ)⟫_ℂ =
    ⟪η, rightReg G g (rightConjugate G h x (star (rightReg G g) ξ))⟫_ℂ
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

private theorem averagedOperator_mem (m : ℓ∞[G] →L[ℂ] ℂ) (hm : ‖m‖ ≤ 1)
    (hinv : ∀ g f, m (leftTranslate G g f) = m f) (x : 𝓑[G]) :
    averagedOperator G m hm x ∈ groupVNA G := by
  apply commutant_rightRegular_subset G
  rintro _ ⟨g, rfl⟩
  have hfix : rightConjugate G g (averagedOperator G m hm x) = averagedOperator G m hm x := by
    apply ContinuousLinearMap.ext
    intro ξ
    apply ext_inner_left ℂ
    intro η
    change ⟪η, rightReg G g (averagedOperator G m hm x (star (rightReg G g) ξ))⟫_ℂ = _
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      inner_averagedOperator, inner_averagedOperator, conjCoefficient_translate, hinv]
  have h := congrArg (fun T : 𝓑[G] => T * rightReg G g) hfix
  simpa only [rightConjugate, mul_assoc, star_rightReg_mul, mul_one] using h

private theorem averagedOperator_fixes (m : ℓ∞[G] →L[ℂ] ℂ) (hm : ‖m‖ ≤ 1)
    (hm₁ : m 1 = 1) (y : groupVNA G) :
    averagedOperator G m hm (y : 𝓑[G]) = y := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply ext_inner_left ℂ
  intro η
  rw [inner_averagedOperator]
  have hconstant : conjCoefficient G (y : 𝓑[G]) η ξ = ⟪η, y.val ξ⟫_ℂ • 1 := by
    apply lp.ext
    funext g
    have h : rightConjugate G g (y : 𝓑[G]) = y := by
      simp only [rightConjugate, rightReg_commutes_groupVNA, mul_assoc, rightReg_mul_star, mul_one]
    simp [conjCoefficient_apply, h, lp.coeFn_smul, lp.infty_coeFn_one]
  rw [hconstant, map_smul, hm₁, smul_eq_mul, mul_one]

private theorem averagedOperator_add (m : ℓ∞[G] →L[ℂ] ℂ) (hm : ‖m‖ ≤ 1) (x y : 𝓑[G]) :
    averagedOperator G m hm (x + y) = averagedOperator G m hm x + averagedOperator G m hm y := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply ext_inner_left ℂ
  intro η
  have h : conjCoefficient G (x + y) η ξ =
      conjCoefficient G x η ξ + conjCoefficient G y η ξ := by
    apply lp.ext
    funext g
    simp [conjCoefficient_apply, rightConjugate, mul_add, add_mul]
  simp [inner_add_right, inner_averagedOperator, h]

private theorem averagedOperator_smul (m : ℓ∞[G] →L[ℂ] ℂ) (hm : ‖m‖ ≤ 1) (c : ℂ) (x : 𝓑[G]) :
    averagedOperator G m hm (c • x) = c • averagedOperator G m hm x := by
  apply ContinuousLinearMap.ext
  intro ξ
  apply ext_inner_left ℂ
  intro η
  have h : conjCoefficient G (c • x) η ξ = c • conjCoefficient G x η ξ := by
    apply lp.ext
    funext g
    simp [conjCoefficient_apply, rightConjugate, mul_smul_comm, smul_mul_assoc, smul_eq_mul]
  simp [inner_smul_right, inner_averagedOperator, h, smul_eq_mul]

/-- An invariant mean gives a contractive projection onto the group von Neumann algebra. -/
theorem contractive_groupProjection_of_amenable (h : IsAmenableGroup G) :
    ∃ E : 𝓑[G] →L[ℂ] groupVNA G, (∀ y : groupVNA G, E y = y) ∧ ‖E‖ ≤ 1 := by
  obtain ⟨m, hm₁, hpos, hinv⟩ := h
  have hm := norm_mean_le_one G m hm₁ hpos
  let F : 𝓑[G] →ₗ[ℂ] groupVNA G :=
    { toFun := fun x => ⟨averagedOperator G m hm x, averagedOperator_mem G m hm hinv x⟩
      map_add' := fun x y => Subtype.ext (averagedOperator_add G m hm x y)
      map_smul' := fun c x => Subtype.ext (averagedOperator_smul G m hm c x) }
  have hF (x : 𝓑[G]) : ‖F x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    exact norm_averagedOperator_le G m hm x
  exact ⟨F.mkContinuous 1 hF, fun y => Subtype.ext (averagedOperator_fixes G m hm hm₁ y),
    F.mkContinuous_norm_le zero_le_one hF⟩

end

end BoundedProjection
