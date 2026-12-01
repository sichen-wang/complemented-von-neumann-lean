import BoundedProjection.Literature.CS95.PositiveCore
import OAI.Analysis.BoundedHochschild.NormalStatePartitions
import BoundedProjection.Literature.Bridge
import Mathlib.Analysis.Convex.KreinMilman
import OAI.Analysis.FactorGeneration.OperatorLimits
import OAI.Analysis.BoundedHochschild.CentralSupportRows

/-!
# A contractive left inverse on a central summand

For a central projection `p` carrying a normal state faithful on the central projections under
`p`, a contractive linear map from the ambient algebra onto `pN` fixing `pN`.
-/

namespace BoundedProjection.CS95

open Filter Set
open OAI.BoundedHochschild
open OAI.BoundedHochschild.KadisonRingrose
open ContinuousLinearMapWOT (ofCLM)
open ContinuousLinearMap (comp_assoc)
open scoped Topology ComplexOrder InnerProductSpace CStarAlgebra BigOperators CFC

noncomputable section

universe u v w

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

variable {N : Type u} {A : Type v} [CStarAlgebra N] [WStarAlgebra N] [CStarAlgebra A]

section Operators

variable {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private abbrev Op (K : Type w) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :=
  K →L[ℂ] K

private theorem maximizing_projection (U : StarSubalgebra ℂ (Op K))
    (hU : IsClosed {x : K →WOT[ℂ] K | x.toCLM ∈ U})
    (g : Op K →ₗ[ℝ] ℝ) (P : Op K) (hP : IsStarProjection P) (hPU : P ∈ U)
    (hg : ContinuousOn (fun x : K →WOT[ℂ] K => g x.toCLM)
      {x | x.toCLM ∈ U ∧ 0 ≤ x.toCLM ∧ x.toCLM ≤ P}) :
    ∃ q ∈ U, IsStarProjection q ∧ q ≤ P ∧
      ∀ x ∈ U, 0 ≤ x → x ≤ P → g x ≤ g q := by
  let B : Set (K →WOT[ℂ] K) := {x | x.toCLM ∈ U ∧ 0 ≤ x.toCLM ∧ x.toCLM ≤ P}
  let G (x : K →WOT[ℂ] K) := g x.toCLM
  have hBclosed : IsClosed B := hU.inter
    (OAI.Generator.weakOperator_nonneg_isClosed.inter
      (OAI.Generator.weakOperator_upperBound_isClosed P))
  have hB : IsCompact B := (rectangularWeakBall_isCompact 1).of_isClosed_subset hBclosed
    fun x hx => (CStarAlgebra.norm_le_one_iff_of_nonneg _ hx.2.1).mpr
      (hx.2.2.trans hP.le_one)
  obtain ⟨x, hx, hmax⟩ := hB.exists_isMaxOn ⟨ofCLM P, hPU, hP.nonneg, le_rfl⟩ hg
  have hmax' : ∀ y ∈ B, G y ≤ G x := fun y hy => hmax hy
  let M : Set (K →WOT[ℂ] K) := B ∩ G ⁻¹' {G x}
  have hM : IsCompact M := hB.of_isClosed_subset
    (hg.preimage_isClosed_of_isClosed hBclosed isClosed_singleton) inter_subset_left
  obtain ⟨y, hy⟩ := hM.extremePoints_nonempty ⟨x, hx, rfl⟩
  rcases mem_extremePoints_iff_left.mp hy with ⟨⟨hyB, hyG⟩, hext⟩
  change G y = G x at hyG
  let a := y.toCLM
  have ha : a ∈ U ∧ 0 ≤ a ∧ a ≤ P := hyB
  have haP := hP.mul_right_and_mul_left_of_nonneg_of_le ha.2.1 ha.2.2
  have ha2 : a * a ≤ a := CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one ha.2.1
    ((CStarAlgebra.norm_le_one_iff_of_nonneg _ ha.2.1).mpr (ha.2.2.trans hP.le_one))
  have hsq {b : Op K} (hb : IsSelfAdjoint b) : 0 ≤ b * b := by
    simpa only [hb.star_eq] using star_mul_self_nonneg b
  let b := a * a
  let c := a + (a - a * a)
  have hb : ofCLM b ∈ B := ⟨U.mul_mem ha.1 ha.1, hsq ha.2.1.isSelfAdjoint,
    ha2.trans ha.2.2⟩
  have hc : ofCLM c ∈ B := by
    refine ⟨U.add_mem ha.1 (U.sub_mem ha.1 (U.mul_mem ha.1 ha.1)),
      add_nonneg ha.2.1 (sub_nonneg.mpr ha2), ?_⟩
    apply sub_nonneg.mp
    have hcalc : P - c = (P - a) * (P - a) := by
      simp only [c, sub_mul, mul_sub, hP.isIdempotentElem.eq, haP.1, haP.2]
      abel
    rw [hcalc]
    exact hsq (hP.isSelfAdjoint.sub ha.2.1.isSelfAdjoint)
  have hsum : g b + g c = g a + g a := by
    rw [← map_add, ← map_add]
    congr 1
    dsimp [b, c]
    abel
  have hbmax : g b ≤ g a := by
    have h := hmax' _ hb
    rwa [← hyG] at h
  have hcmax : g c ≤ g a := by
    have h := hmax' _ hc
    rwa [← hyG] at h
  have hmid : y ∈ openSegment ℝ (ofCLM b) (ofCLM c) := by
    convert midpoint_mem_openSegment (𝕜 := ℝ) (ofCLM b) (ofCLM c) using 1
    apply ContinuousLinearMapWOT.toCLM_injective
    rw [midpoint_eq_smul_add]
    change a = (⅟2 : ℝ) • (b + c)
    dsimp [b, c]
    rw [invOf_eq_inv]
    module
  have hby := hext _ ⟨hb, show g b = G x by change g a = G x at hyG; linarith⟩
    _ ⟨hc, show g c = G x by change g a = G x at hyG; linarith⟩ hmid
  have hid : a * a = a := congrArg ContinuousLinearMapWOT.toCLM hby
  refine ⟨a, ha.1, ⟨hid, ha.2.1.isSelfAdjoint⟩, ha.2.2, ?_⟩
  intro d hd hd0 hdP
  have h := hmax' (ofCLM d) ⟨hd, hd0, hdP⟩
  rwa [← hyG] at h

private theorem maximizing_projection_offdiag (U : StarSubalgebra ℂ (Op K))
    (g : Op K →ₗ[ℝ] ℝ) {q : Op K} (hq : IsStarProjection q) (hqU : q ∈ U)
    (hmax : ∀ x ∈ U, 0 ≤ x → x ≤ 1 → g x ≤ g q)
    {v : Op K} (hvU : v ∈ U) (hqv : q * v = v) (hvq : v * q = 0) :
    g (v + star v) = 0 := by
  have hvq' : star v * q = star v := by
    simpa only [star_mul, hq.isSelfAdjoint.star_eq] using congrArg star hqv
  have hqv' : q * star v = 0 := by
    simpa only [star_mul, hq.isSelfAdjoint.star_eq, star_zero] using congrArg star hvq
  have hbound (t : ℝ) : t * g (v + star v) +
      t ^ 2 * (g (star v * v) - ‖v‖ ^ 2 * g q) ≤ 0 := by
    let b := q + t • v
    let d := 1 + t ^ 2 * ‖v‖ ^ 2
    have hd : 0 < d := by dsimp [d]; positivity
    have hbU : b ∈ U := U.add_mem hqU (U.smul_mem hvU (t : ℂ))
    have hstar : star b = q + t • star v := by
      simp [b, star_add, star_smul, hq.isSelfAdjoint.star_eq]
    -- The norm bound for the perturbed factor has no term linear in t.
    have hbs : b * star b = q + t ^ 2 • (v * star v) := by
      rw [hstar]
      simp [b, add_mul, mul_add, smul_smul, sq,
        hq.isIdempotentElem.eq, hqv', hvq]
    have hsb : star b * b = q + t • (v + star v) + t ^ 2 • (star v * v) := by
      rw [hstar]
      simp only [b, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, sq,
        hq.isIdempotentElem.eq, hqv, hvq', smul_add]
      abel
    have hbpos : 0 ≤ b * star b := mul_star_self_nonneg b
    have hbx : b * star b ≤ d • (1 : Op K) := by
      rw [hbs]
      have hv := CStarAlgebra.mul_star_le_algebraMap_norm_sq v
      rw [Algebra.algebraMap_eq_smul_one] at hv
      simpa only [d, add_smul, one_smul, smul_smul] using
        add_le_add hq.le_one (smul_le_smul_of_nonneg_left hv (sq_nonneg t))
    have hbn : ‖b‖ ^ 2 ≤ d := by
      have h := (CStarAlgebra.norm_le_iff_le_algebraMap (b * star b) hd.le hbpos).mpr
        (by simpa only [Algebra.algebraMap_eq_smul_one] using hbx)
      have hnorm := CStarRing.norm_star_mul_self (x := star b)
      rw [star_star, norm_star, ← sq] at hnorm
      rwa [hnorm] at h
    have heffect : d⁻¹ • (star b * b) ≤ (1 : Op K) := by
      have hb' := CStarAlgebra.star_mul_le_algebraMap_norm_sq b
      rw [Algebra.algebraMap_eq_smul_one] at hb'
      have h := smul_le_smul_of_nonneg_left
        (hb'.trans (smul_le_smul_of_nonneg_right hbn zero_le_one)) (inv_nonneg.mpr hd.le)
      simpa only [smul_smul, inv_mul_cancel₀ hd.ne', one_smul] using h
    have h := hmax (d⁻¹ • (star b * b))
      ((U.toSubalgebra.toSubmodule.restrictScalars ℝ).smul_mem _ <|
        U.mul_mem (show star b ∈ U from star_mem hbU) hbU)
      (smul_nonneg (inv_nonneg.mpr hd.le) (star_mul_self_nonneg b)) heffect
    simp only [map_smul, smul_eq_mul, ← div_eq_inv_mul, div_le_iff₀ hd] at h
    rw [hsb] at h
    simp only [map_add, map_smul, smul_eq_mul] at h
    dsimp [d] at h
    simp only [map_add]
    nlinarith only [h]
  by_contra h0
  let C := g (star v * v) - ‖v‖ ^ 2 * g q
  let t := g (v + star v) / (|C| + 1)
  have hC : 0 < |C| + 1 := by positivity
  have ht : t ≠ 0 := div_ne_zero h0 hC.ne'
  have he : g (v + star v) = t * (|C| + 1) :=
    (div_mul_cancel₀ _ hC.ne').symm
  have hh := hbound t
  change t * g (v + star v) + t ^ 2 * C ≤ 0 at hh
  rw [he, show t * (t * (|C| + 1)) + t ^ 2 * C = t ^ 2 * (|C| + 1 + C) by ring] at hh
  exact (not_lt_of_ge hh) (mul_pos (sq_pos_of_ne_zero ht) (by linarith [neg_abs_le C]))

private theorem maximizing_projection_dominates (U : StarSubalgebra ℂ (Op K))
    (g : Op K →ₗ[ℝ] ℝ) {q : Op K} (hq : IsStarProjection q) (hqU : q ∈ U)
    (hmax : ∀ x ∈ U, 0 ≤ x → x ≤ 1 → g x ≤ g q)
    {x : Op K} (hxU : x ∈ U) (hx : 0 ≤ x) :
    0 ≤ g (q * x * q) ∧ g x ≤ g (q * x * q) := by
  let r := 1 - q
  have hr := hq.one_sub
  have hrU : r ∈ U := U.sub_mem U.one_mem hqU
  let R := ‖x‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let y := R⁻¹ • x
  have hyU : y ∈ U := U.smul_mem hxU (↑(R⁻¹) : ℂ)
  have hy : 0 ≤ y := smul_nonneg (inv_nonneg.mpr hR.le) hx
  have hy1 : y ≤ 1 := by
    apply (CStarAlgebra.norm_le_one_iff_of_nonneg y hy).mp
    rw [show y = R⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR), inv_mul_le_one₀ hR]
    exact le_add_of_nonneg_right zero_le_one
  have hcompress (e : Op K) (he : IsStarProjection e) :
      0 ≤ e * y * e ∧ e * y * e ≤ e := by
    refine ⟨?_, ?_⟩
    · simpa only [he.isSelfAdjoint.star_eq] using star_left_conjugate_nonneg hy e
    · simpa only [he.isSelfAdjoint.star_eq, mul_one, he.isIdempotentElem.eq] using
        star_left_conjugate_le_conjugate hy1 e
  have hleft := hmax (q - q * y * q) (U.sub_mem hqU (U.mul_mem (U.mul_mem hqU hyU) hqU))
    (sub_nonneg.mpr (hcompress q hq).2)
    ((sub_le_self _ (hcompress q hq).1).trans hq.le_one)
  have hright := hmax (q + r * y * r) (U.add_mem hqU (U.mul_mem (U.mul_mem hrU hyU) hrU))
    (add_nonneg hq.nonneg (hcompress r hr).1)
    ((add_le_add_right (hcompress r hr).2 q).trans_eq (by dsimp [r]; abel))
  let v := q * y * r
  have hvU : v ∈ U := U.mul_mem (U.mul_mem hqU hyU) hrU
  have hqv : q * v = v := by dsimp [v]; simp only [← mul_assoc, hq.isIdempotentElem.eq]
  have hvq : v * q = 0 := by
    dsimp [v, r]
    rw [mul_assoc (q * y), hq.one_sub_mul_self, mul_zero]
  have hoff := maximizing_projection_offdiag U g hq hqU hmax hvU hqv hvq
  have hdecomp : y = q * y * q + r * y * r + (v + star v) := by
    have he : star v = r * y * q := by
      change star (q * y * r) = _
      rw [star_mul, star_mul, hq.isSelfAdjoint.star_eq, hy.star_eq,
        show star r = r from hr.isSelfAdjoint.star_eq, mul_assoc]
    rw [he]
    simp only [v, r, sub_mul, mul_sub, one_mul, mul_one, mul_assoc]
    abel
  have hdom : g y ≤ g (q * y * q) := by
    have hh := congrArg g hdecomp
    simp only [map_add] at hh hright hoff
    linarith only [hh, hoff, hright]
  simp only [map_sub] at hleft
  have hpos : 0 ≤ g (q * y * q) := by linarith only [hleft]
  simp only [y, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul] at hpos hdom
  exact ⟨nonneg_of_mul_nonneg_right hpos (inv_pos.mpr hR),
    (mul_le_mul_iff_of_pos_left (inv_pos.mpr hR)).mp hdom⟩

end Operators

variable {ι : N →⋆ₐ[ℂ] A}

private abbrev pieceBeta (s : Spatial ι) := s.φ.comp ι

private def pieceAlg (s : Spatial ι) : StarSubalgebra ℂ (Op s.K) :=
  StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (Set.range s.φ) : Set (Op s.K))

private theorem pieceAlg_carrier (s : Spatial ι) :
    (pieceAlg s : Set (Op s.K)) = generated s.φ := by
  have hr : star (Set.range s.φ) ⊆ Set.range s.φ := by
    intro x hx
    rcases Set.mem_star.mp hx with ⟨a, ha⟩
    exact ⟨star a, by rw [map_star, ha, star_star]⟩
  rw [pieceAlg, StarSubalgebra.coe_centralizer_centralizer, Set.union_eq_left.mpr hr]
  rfl

private theorem pieceAlg_phi (s : Spatial ι) (a : A) : s.φ a ∈ pieceAlg s := by
  change s.φ a ∈ (pieceAlg s : Set (Op s.K))
  rw [pieceAlg_carrier]
  exact Set.subset_centralizer_centralizer ⟨a, rfl⟩

private theorem pieceAlg_closed (s : Spatial ι) :
    IsClosed {x : s.K →WOT[ℂ] s.K | x.toCLM ∈ pieceAlg s} := by
  let C := Set.centralizer (Set.range s.φ)
  have he : {x : s.K →WOT[ℂ] s.K | x.toCLM ∈ pieceAlg s} =
      ⋂ q : C, {x | ofCLM q.val * x = x * ofCLM q.val} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    change x.toCLM ∈ (pieceAlg s : Set (Op s.K)) ↔ _
    rw [pieceAlg_carrier]
    constructor
    · intro hx q
      exact congrArg ofCLM (hx q.val q.property)
    · intro hx q hq
      exact ContinuousLinearMapWOT.ofCLM_injective (hx ⟨q, hq⟩)
  rw [he]
  exact isClosed_iInter fun q =>
    isClosed_eq (continuous_const_mul _) (continuous_mul_const _)

private def piecePhi (s : Spatial ι) : A →⋆ₐ[ℂ] pieceAlg s :=
  s.φ.codRestrict (pieceAlg s) (pieceAlg_phi s)

private abbrev pieceBetaD (s : Spatial ι) : N →⋆ₐ[ℂ] pieceAlg s := (piecePhi s).comp ι

private theorem pieceSigma_le_iff {a b : N} :
    sigmaN N a ≤ sigmaN N b ↔ a ≤ b :=
  NonUnitalStarAlgHom.map_le_map_iff (sigmaN N)
    (normalGNSRepresentation_injective (predualEquiv N))

private def pieceOutput (s : Spatial ι) (d : pieceAlg s) : N :=
  (s.range_eq d.val (pieceAlg_carrier s ▸ d.property)).choose

private theorem pieceOutput_spec (s : Spatial ι) (d : pieceAlg s) :
    sigmaN N (pieceOutput s d) = s.S.comp (d.val.comp s.T) :=
  (s.range_eq d.val (pieceAlg_carrier s ▸ d.property)).choose_spec

private def pieceF (s : Spatial ι) : pieceAlg s →L[ℂ] N :=
  LinearMap.mkContinuous
    { toFun := pieceOutput s
      map_add' := fun d e => by
        apply normalGNSRepresentation_injective (predualEquiv N)
        rw [map_add, pieceOutput_spec, pieceOutput_spec, pieceOutput_spec]
        change s.S.comp ((d.val + e.val).comp s.T) = _
        rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      map_smul' := fun t d => by
        apply normalGNSRepresentation_injective (predualEquiv N)
        rw [RingHom.id_apply, map_smul, pieceOutput_spec, pieceOutput_spec]
        change s.S.comp ((t • d.val).comp s.T) = _
        rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul] }
    (‖s.S‖ * ‖s.T‖) fun d => by
      change ‖pieceOutput s d‖ ≤ _
      rw [← normalGNSRepresentation_norm (predualEquiv N) (pieceOutput s d), pieceOutput_spec]
      calc
        ‖s.S.comp (d.val.comp s.T)‖ ≤ ‖s.S‖ * ‖d.val.comp s.T‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖s.S‖ * (‖d.val‖ * ‖s.T‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
        _ = ‖s.S‖ * ‖s.T‖ * ‖d‖ := by change _ = ‖s.S‖ * ‖s.T‖ * ‖d.val‖; ring

private theorem pieceF_spec (s : Spatial ι) (d : pieceAlg s) :
    sigmaN N (pieceF s d) = s.S.comp (d.val.comp s.T) := pieceOutput_spec s d

private theorem pieceF_one (s : Spatial ι) : pieceF s 1 = (1 : N) := by
  apply normalGNSRepresentation_injective (predualEquiv N)
  rw [pieceF_spec, map_one]
  change s.S.comp ((ContinuousLinearMap.id ℂ s.K).comp s.T) = 1
  rw [ContinuousLinearMap.id_comp]
  exact s.unit_eq

private theorem pieceF_star (s : Spatial ι) (d : pieceAlg s) :
    pieceF s (star d) = star (pieceF s d) := by
  apply normalGNSRepresentation_injective (predualEquiv N)
  rw [map_star (sigmaN N), pieceF_spec, pieceF_spec]
  change s.S.comp ((star d.val).comp s.T) = star (s.S.comp (d.val.comp s.T))
  rw [s.hermitian d.val (pieceAlg_carrier s ▸ d.property)]
  simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, comp_assoc]

private theorem pieceF_left (s : Spatial ι) (n : N) (d : pieceAlg s) :
    pieceF s (pieceBetaD s n * d) = n * pieceF s d := by
  apply normalGNSRepresentation_injective (predualEquiv N)
  simp only [pieceF_spec, map_mul, ContinuousLinearMap.mul_def, ← comp_assoc]
  rw [s.left_eq n]
  rfl

private theorem pieceF_right (s : Spatial ι) (n : N) (d : pieceAlg s) :
    pieceF s (d * pieceBetaD s n) = pieceF s d * n := by
  apply normalGNSRepresentation_injective (predualEquiv N)
  rw [map_mul (sigmaN N)]
  change _ = (sigmaN N (pieceF s d)).comp (sigmaN N n)
  rw [pieceF_spec, pieceF_spec, comp_assoc, comp_assoc]
  change s.S.comp (d.val.comp ((pieceBeta s n).comp s.T)) =
    s.S.comp (d.val.comp (s.T.comp (sigmaN N n)))
  rw [show (pieceBeta s n).comp s.T = _ from s.right_eq n]

private theorem pieceF_tendsto (s : Spatial ι) {I : Type*} {l : Filter I}
    {d : I → pieceAlg s} {b : pieceAlg s} {R : ℝ} (hd : ∀ᶠ i in l, ‖d i‖ ≤ R)
    (ht : Tendsto (fun i => ofCLM (d i).val) l (𝓝 (ofCLM b.val))) :
    PredualTendsto (predualEquiv N) (fun i => pieceF s (d i)) l (pieceF s b) := by
  apply predual_tendsto_of_normalGNS (predualEquiv N)
    (C := ‖pieceF s‖ * R) (hd.mono fun i hi =>
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _)))
  intro ξ η
  have hc := ((ContinuousLinearMapWOT.continuous_postcomp (ofCLM s.S)).comp
    (ContinuousLinearMapWOT.continuous_precomp (ofCLM s.T))).continuousAt.tendsto.comp ht
  simpa only [Function.comp_def, ← ContinuousLinearMapWOT.coe_toCLM,
    ContinuousLinearMapWOT.toCLM_comp, ContinuousLinearMapWOT.toCLM_ofCLM, pieceF_spec] using
    (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mp hc ξ η)

omit [WStarAlgebra N] in
private theorem state_supported_left (f : N →ₚ[ℂ] ℂ) {p : N} (hp : IsStarProjection p)
    (hfp : f p = f 1) (x : N) : f (p * x) = f x := by
  let r := 1 - p
  have hr := hp.one_sub
  have hfr : f r = 0 := by simp [r, hfp]
  have hCS := PositiveLinearMap.norm_map_star_mul_sq_le f r x
  rw [hr.isSelfAdjoint.star_eq, hr.isIdempotentElem.eq, hfr, norm_zero, zero_mul] at hCS
  have hz : f (r * x) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (f (r * x))])
  rw [show r * x = x - p * x by simp [r, sub_mul], map_sub] at hz
  exact (sub_eq_zero.mp hz).symm

private theorem piece_select (s : Spatial ι) (k : Core s)
    {p : N} (hp : IsStarProjection p) (hcp : IsCentral N p)
    (f : N →ₚ[ℂ] ℂ) (hfn : TraceInPredual (predualEquiv N) f) (hfp : f p = f 1) :
    ∃ q : pieceAlg s, q.val ∈ k.alg ∧ IsStarProjection q.val ∧ q.val ≤ pieceBeta s p ∧
      ∀ x : pieceAlg s, x.val ∈ k.alg → 0 ≤ x.val →
        0 ≤ (f (pieceF s (q * x * q))).re ∧
          (f (pieceF s x)).re ≤ (f (pieceF s (q * x * q))).re := by
  classical
  let D := pieceAlg s
  let B := D.toSubalgebra.toSubmodule.restrictScalars ℝ
  let gD : B →ₗ[ℝ] ℝ := Complex.reCLM.toLinearMap.comp
    ((f.toLinearMap.comp (pieceF s).toLinearMap).restrictScalars ℝ)
  obtain ⟨g, hg⟩ := gD.exists_extend
  have hval (x : D) : g x.val = (f (pieceF s x)).re :=
    congrArg (fun l : B →ₗ[ℝ] ℝ => l x) hg
  have hmem {x : Op s.K} (hx : x ∈ k.alg) : x ∈ D := by
    change x ∈ (pieceAlg s : Set (Op s.K))
    rw [pieceAlg_carrier]
    exact k.in_generated x hx
  let P := pieceBeta s p
  have hP : IsStarProjection P := hp.map (pieceBeta s)
  have hPk : P ∈ k.alg := k.central_mem p hcp
  let U : Set (s.K →WOT[ℂ] s.K) :=
    {x | x.toCLM ∈ k.alg ∧ 0 ≤ x.toCLM ∧ x.toCLM ≤ P}
  have hgcont : ContinuousOn (fun x : s.K →WOT[ℂ] s.K => g x.toCLM) U := by
    intro x hx
    let d (y : s.K →WOT[ℂ] s.K) : D :=
      if hy : y.toCLM ∈ D then ⟨y.toCLM, hy⟩ else 0
    have hxval : (d x).val = x.toCLM := by simp [d, hmem hx.1]
    have hvals : ∀ᶠ y in 𝓝[U] x, (d y).val = y.toCLM :=
      (eventually_mem_nhdsWithin (s := U)).mono fun y hy => by simp [d, hmem hy.1]
    have hd : ∀ᶠ y in 𝓝[U] x, ‖d y‖ ≤ 1 := by
      filter_upwards [hvals, eventually_mem_nhdsWithin (s := U)] with y hy hU
      change ‖(d y).val‖ ≤ 1
      rw [hy]
      exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ hU.2.1).mpr (hU.2.2.trans hP.le_one)
    have hdt : Tendsto (fun y => ofCLM (d y).val) (𝓝[U] x) (𝓝 (ofCLM (d x).val)) := by
      rw [hxval, ContinuousLinearMapWOT.ofCLM_toCLM]
      exact (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
        (hvals.mono fun y hy => by
          change y = ofCLM (d y).val
          rw [hy, ContinuousLinearMapWOT.ofCLM_toCLM])
    have ht := (Complex.continuous_re.tendsto _).comp
      (trace_predual_tendsto (predualEquiv N) f hfn (pieceF_tendsto s hd hdt))
    rw [← hval, hxval] at ht
    exact ht.congr' (hvals.mono fun y hy => by
      change (f (pieceF s (d y))).re = g y.toCLM
      rw [← hval, hy])
  obtain ⟨q, hqk, hq, hqP, hmax⟩ := maximizing_projection k.alg k.wot_closed g P hP hPk hgcont
  have hmax' (x : Op s.K) (hx : x ∈ k.alg) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : g x ≤ g q := by
    have hpx := k.alg.mul_mem (k.alg.mul_mem hPk hx) hPk
    have hpos : 0 ≤ P * x * P := by
      simpa only [hP.isSelfAdjoint.star_eq] using star_left_conjugate_nonneg hx0 P
    have hle : P * x * P ≤ P := by
      simpa only [hP.isSelfAdjoint.star_eq, mul_one, hP.isIdempotentElem.eq] using
        star_left_conjugate_le_conjugate hx1 P
    have he : g (P * x * P) = g x := by
      let X : D := ⟨x, hmem hx⟩
      change g ((pieceBetaD s p * X * pieceBetaD s p).val) = g X.val
      rw [hval, hval, pieceF_right, pieceF_left]
      rw [hcp (pieceF s X), mul_assoc, hp.isIdempotentElem.eq,
        ← hcp (pieceF s X), state_supported_left f hp hfp]
    rw [← he]
    exact hmax _ hpx hpos hle
  let Q : D := ⟨q, hmem hqk⟩
  refine ⟨Q, hqk, hq, hqP, fun x hx hx0 => ?_⟩
  have h := maximizing_projection_dominates k.alg g hq hqk hmax' hx hx0
  change 0 ≤ g (Q * x * Q).val ∧ g x.val ≤ g (Q * x * Q).val at h
  simpa only [hval] using h

private def pieceDelta (s : Spatial ι) (q : pieceAlg s) : pieceAlg s →L[ℂ] N :=
  (pieceF s).comp ((ContinuousLinearMap.mul ℂ (pieceAlg s) q).comp
    ((ContinuousLinearMap.mul ℂ (pieceAlg s)).flip q))

private theorem pieceDelta_apply (s : Spatial ι) (q d : pieceAlg s) :
    pieceDelta s q d = pieceF s (q * d * q) := by
  change pieceF s (q * (d * q)) = _
  rw [mul_assoc]

private theorem pieceDelta_spec (s : Spatial ι) (q d : pieceAlg s) :
    sigmaN N (pieceDelta s q d) = (s.S.comp q.val).comp (d.val.comp (q.val.comp s.T)) := by
  rw [pieceDelta_apply, pieceF_spec]
  rfl

private theorem pieceDelta_left (s : Spatial ι) (k : Core s) {q : pieceAlg s}
    (hqk : q.val ∈ k.alg) (n : N) (d : pieceAlg s) :
    pieceDelta s q (pieceBetaD s n * d) = n * pieceDelta s q d := by
  apply normalGNSRepresentation_injective (predualEquiv N)
  rw [map_mul (sigmaN N), pieceDelta_spec, pieceDelta_spec]
  change (s.S.comp q.val).comp (((pieceBeta s n).comp d.val).comp (q.val.comp s.T)) =
    (sigmaN N n).comp ((s.S.comp q.val).comp (d.val.comp (q.val.comp s.T)))
  have h := k.left_eq q.val hqk n
  change (sigmaN N n).comp (s.S.comp q.val) = (s.S.comp q.val).comp (pieceBeta s n) at h
  rw [← comp_assoc (sigmaN N n), h]
  simp only [comp_assoc]

private theorem pieceDelta_right (s : Spatial ι) (k : Core s) {q : pieceAlg s}
    (hqk : q.val ∈ k.alg) (n : N) (d : pieceAlg s) :
    pieceDelta s q (d * pieceBetaD s n) = pieceDelta s q d * n := by
  apply normalGNSRepresentation_injective (predualEquiv N)
  rw [map_mul (sigmaN N), pieceDelta_spec, pieceDelta_spec]
  change (s.S.comp q.val).comp ((d.val.comp (pieceBeta s n)).comp (q.val.comp s.T)) =
    ((s.S.comp q.val).comp (d.val.comp (q.val.comp s.T))).comp (sigmaN N n)
  have h := k.right_eq q.val hqk n
  change (pieceBeta s n).comp (q.val.comp s.T) = (q.val.comp s.T).comp (sigmaN N n) at h
  rw [comp_assoc d.val, h]
  simp only [comp_assoc]

private theorem pieceDelta_star (s : Spatial ι) {q : pieceAlg s} (hq : IsStarProjection q.val)
    (d : pieceAlg s) : pieceDelta s q (star d) = star (pieceDelta s q d) := by
  have hQs : star q = q := Subtype.ext hq.isSelfAdjoint.star_eq
  simp only [pieceDelta_apply, ← pieceF_star, star_mul, hQs, mul_assoc]

private theorem pieceDelta_supported (s : Spatial ι) (k : Core s) {q : pieceAlg s}
    (hqk : q.val ∈ k.alg) (hq : IsStarProjection q.val) {p : N} (hp : IsStarProjection p)
    (hqp : q.val ≤ pieceBeta s p) (d : pieceAlg s) :
    p * pieceDelta s q d = pieceDelta s q d := by
  rw [← pieceDelta_left s k hqk, pieceDelta_apply, pieceDelta_apply]
  have h : q * pieceBetaD s p = q := Subtype.ext
    ((hq.le_iff_mul_eq_left (hp.map (pieceBeta s))).mp hqp)
  rw [← mul_assoc, h]

private def pieceSandwich (s : Spatial ι) (q : pieceAlg s)
    (x : s.K →WOT[ℂ] s.K) : HN N →WOT[ℂ] HN N :=
  (ofCLM (s.S.comp q.val)).comp (x.comp (ofCLM (q.val.comp s.T)))

private theorem pieceSandwich_continuous (s : Spatial ι) (q : pieceAlg s) :
    Continuous (pieceSandwich s q) :=
  (ContinuousLinearMapWOT.continuous_postcomp _).comp
    (ContinuousLinearMapWOT.continuous_precomp _)

private theorem pieceSandwich_spec (s : Spatial ι) (q d : pieceAlg s) :
    pieceSandwich s q (ofCLM d.val) = ofCLM (sigmaN N (pieceDelta s q d)) := by
  rw [pieceDelta_spec]
  rfl

private theorem pieceDelta_bound_closed (s : Spatial ι) (q : pieceAlg s) (b : N) :
    IsClosed {x : s.K →WOT[ℂ] s.K | x.toCLM ∈ pieceAlg s ∧
      (pieceSandwich s q x).toCLM ≤ sigmaN N b} :=
  (pieceAlg_closed s).inter ((OAI.Generator.weakOperator_upperBound_isClosed _).preimage
    (pieceSandwich_continuous s q))

private theorem negative_cut {p y : N} (hp : IsStarProjection p) (hcp : IsCentral N p)
    (hy : IsSelfAdjoint y) (hyp : p * y = y) (hbad : ¬ 0 ≤ y) :
    ∃ e : N, IsStarProjection e ∧ e ≠ 0 ∧ e ≤ p ∧
      (IsCentral N y → IsCentral N e) ∧ ∃ t : ℝ, 0 < t ∧ e * y * e ≤ -(t • e) := by
  have hshift : ∃ t : ℝ, 0 < t ∧ ¬ 0 ≤ y + t • (1 : N) := by
    by_contra! h
    let l := 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)
    let _ : l.NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hc : Continuous (fun t : ℝ => y + t • (1 : N)) := by fun_prop
    have ht : Tendsto (fun t : ℝ => y + t • (1 : N)) l (𝓝 y) := by
      simpa using hc.continuousAt.tendsto.mono_left
        (show l ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
    exact hbad (isClosed_Ici.mem_of_tendsto ht
      ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).mono fun t ht => h t ht))
  obtain ⟨t, ht, htn⟩ := hshift
  let w := y + t • (1 : N)
  have hw : IsSelfAdjoint w := hy.add ((smul_nonneg ht.le zero_le_one).isSelfAdjoint)
  obtain ⟨e, he⟩ := OAI.HochschildSakai.exists_support_projection (predualEquiv N) w⁻
    (CFC.negPart_nonneg w)
  have he0 : e ≠ 0 := by
    intro h
    exact htn ((CFC.negPart_eq_zero_iff w hw).mp (by simpa [h] using he.left.symm))
  have hgap : e * y * e ≤ -(t • e) := by
    have hew : e * w⁺ = 0 := he.annihilate _ (CFC.negPart_mul_posPart w)
    have hs : 0 ≤ e * w⁻ * e := by
      simpa only [he.proj.isSelfAdjoint.star_eq] using
        star_left_conjugate_nonneg (CFC.negPart_nonneg w) e
    have hh : e * w * e ≤ 0 := by
      rw [← CFC.posPart_sub_negPart w hw, mul_sub, hew, zero_sub, neg_mul, neg_nonpos]
      exact hs
    change e * (y + t • (1 : N)) * e ≤ 0 at hh
    rw [mul_add, mul_smul_comm, mul_one, add_mul, smul_mul_assoc, he.proj.isIdempotentElem.eq,
      ← le_neg_iff_add_nonpos_right] at hh
    exact hh
  let r := 1 - p
  have hr := hp.one_sub
  have hre : Commute r e := (Commute.one_left e).sub_left (show Commute p e from hcp e)
  have hyr : y * r = 0 := by
    change y * (1 - p) = 0
    rw [mul_sub, mul_one, ← hcp y, hyp, sub_self]
  have hal : e * y * e * r = 0 := by
    rw [mul_assoc (e * y), ← hre.eq, ← mul_assoc (e * y), mul_assoc e, hyr, mul_zero, zero_mul]
  have har : r * e * r = r * e := by
    rw [mul_assoc, ← hre.eq, ← mul_assoc, hr.isIdempotentElem.eq]
  have hzr := star_left_conjugate_le_conjugate hgap r
  simp only [show star r = r from hr.isSelfAdjoint.star_eq, mul_assoc r (e * y * e), hal,
    mul_zero, mul_neg, mul_smul_comm, neg_mul, smul_mul_assoc, har, neg_nonneg] at hzr
  have hz : r * e = 0 := le_antisymm ((smul_nonpos_iff_nonpos_of_pos_left ht).mp hzr)
    (hr.mul he.proj hre).nonneg
  have hep : e ≤ p := (he.proj.le_iff_mul_eq_right hp).mpr (by
    change (1 - p) * e = 0 at hz
    simpa only [sub_mul, one_mul, sub_eq_zero, eq_comm] using hz)
  refine ⟨e, he.proj, he0, hep, fun hyc x => ?_, t, ht, hgap⟩
  have hwc : Commute w x := (show Commute y x from hyc x).add_left
    ((Commute.one_left x).smul_left t)
  have hnc : Commute w⁻ x := hwc.cfcₙ_real _
  exact (he.commute (CFC.negPart_nonneg w).isSelfAdjoint hnc).eq

private theorem pieceDelta_conjugate (s : Spatial ι) (k : Core s) {q : pieceAlg s}
    (hqk : q.val ∈ k.alg) (v : N) (d : pieceAlg s) :
    pieceDelta s q (star (pieceBetaD s v) * d * pieceBetaD s v) =
      star v * pieceDelta s q d * v := by
  rw [← map_star (pieceBetaD s), pieceDelta_right s k hqk, pieceDelta_left s k hqk]

set_option maxHeartbeats 800000 in
private theorem piece_central_negative (s : Spatial ι) (k : Core s) {q : pieceAlg s}
    (hqk : q.val ∈ k.alg) {m : pieceAlg s} (hm : 0 ≤ m.val)
    {e z : N} (he : IsStarProjection e) (hz : IsCentralSupport e z)
    {t : ℝ} (hgap : e * pieceDelta s q m * e ≤ -(t • e)) :
    ∃ a : pieceAlg s, 0 ≤ a.val ∧ pieceDelta s q a ≤ -(t • z) := by
  classical
  open OAI.HochschildComparison in
  obtain ⟨V, hV, horth, hVt⟩ := exists_central_support_row (predualEquiv N) he hz
  let d (v : V) := v.val.initial
  let β := pieceBetaD s
  let c (v : V) : pieceAlg s := star (β (v.val : N)) * m * β (v.val : N)
  let a (J : Finset V) : pieceAlg s := ∑ v ∈ J, c v
  let R := ‖m.val‖
  have hsum (J : Finset V) : (a J).val = ∑ v ∈ J, (c v).val :=
    map_sum (pieceAlg s).subtype c J
  have hnormProj (J : Finset V) : (∑ v ∈ J, d v) ≤ 1 :=
    (orthogonal_projection_finset_sum d (fun v => v.val.initial_proj)
      (fun v w h => horth v.val v.property w.val w.property
        (fun heq => h (Subtype.ext heq))) J).le_one
  have hapos (J : Finset V) : 0 ≤ (a J).val := by
    rw [hsum]
    exact Finset.sum_nonneg fun v _ => star_left_conjugate_nonneg hm (pieceBeta s v.val)
  have haBound (J : Finset V) : ‖(a J).val‖ ≤ R := by
    have hmle : m.val ≤ R • (1 : Op s.K) := by
      simpa only [Algebra.algebraMap_eq_smul_one] using hm.isSelfAdjoint.le_algebraMap_norm_self
    have hterm (v : V) : (c v).val ≤ R • pieceBeta s (d v) := by
      change star (pieceBeta s (v.val : N)) * m.val * pieceBeta s (v.val : N) ≤
        R • pieceBeta s (d v)
      have h := star_left_conjugate_le_conjugate hmle (pieceBeta s (v.val : N))
      simpa only [d, OAI.HochschildComparison.PartialIso.initial, map_mul, map_star,
        mul_smul_comm, smul_mul_assoc, mul_one] using h
    apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (norm_nonneg _) (hapos J)).mpr
    rw [hsum, Algebra.algebraMap_eq_smul_one]
    calc
      _ ≤ ∑ v ∈ J, R • pieceBeta s (d v) := Finset.sum_le_sum fun v _ => hterm v
      _ = R • pieceBeta s (∑ v ∈ J, d v) := by rw [map_sum, Finset.smul_sum]
      _ ≤ R • (1 : Op s.K) := by
        rw [← map_one (pieceBeta s)]
        exact smul_le_smul_of_nonneg_left ((OrderHomClass.mono (pieceBeta s)) (hnormProj J))
          (norm_nonneg _)
  have hterm (v : V) : pieceDelta s q (c v) ≤ -(t • d v) := by
    let u := (v.val : N)
    have hev : e * u = u := by
      have hef := (v.val.final_proj.le_iff_mul_eq_right he).mp (hV v.val v.property).1
      calc
        e * u = e * (v.val.final * u) := by rw [v.val.final_mul]
        _ = u := by rw [← mul_assoc, hef, v.val.final_mul]
    have hve : star u * e = star u := by
      simpa only [star_mul, he.isSelfAdjoint.star_eq] using congrArg star hev
    have h := star_left_conjugate_le_conjugate hgap u
    have hl : star u * (e * pieceDelta s q m * e) * u =
        star u * pieceDelta s q m * u := by
      calc
        _ = star u * e * pieceDelta s q m * (e * u) := by simp only [mul_assoc]
        _ = _ := by rw [hve, hev]
    have hr : star u * -(t • e) * u = -(t • d v) := by
      simp only [mul_neg, mul_smul_comm, neg_mul, smul_mul_assoc, mul_assoc, hev]
      rfl
    rw [hl, hr] at h
    change pieceDelta s q (star (pieceBetaD s u) * m * pieceBetaD s u) ≤ _
    rw [pieceDelta_conjugate s k hqk]
    exact h
  have hδle (J : Finset V) : pieceDelta s q (a J) ≤ -(t • (∑ v ∈ J, d v)) := by
    change pieceDelta s q (∑ v ∈ J, c v) ≤ _
    rw [map_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun v _ => hterm v
  let ω : Ultrafilter (Finset V) := Ultrafilter.of atTop
  have hω : (ω : Filter (Finset V)) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨b, _, hbt⟩ := exists_rectangular_weak_ultralimit ω (fun J => (a J).val)
    (norm_nonneg _) haBound
  have hlim : Tendsto (fun J : Finset V => ofCLM (a J).val)
      (ω : Filter (Finset V)) (𝓝 (ofCLM b)) :=
    ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr hbt
  obtain hbD : b ∈ pieceAlg s := (pieceAlg_closed s).mem_of_tendsto hlim
    (Eventually.of_forall fun J => (a J).property)
  have hb0 : 0 ≤ b := OAI.Generator.weakOperator_nonneg_isClosed.mem_of_tendsto hlim
    (Eventually.of_forall hapos)
  let B : pieceAlg s := ⟨b, hbD⟩
  have hs := ((pieceSandwich_continuous s q).tendsto (ofCLM b)).comp hlim
  -- The initial projections converge in the normal representation of N.
  have hzt : Tendsto (fun J : Finset V => ofCLM (sigmaN N (∑ v ∈ J, d v)))
      (ω : Filter (Finset V)) (𝓝 (ofCLM (sigmaN N z))) :=
    ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr fun ξ η =>
      (normalGNS_predual_tendsto (predualEquiv N) hVt ξ η).mono_left hω
  have hσ (x : N) : sigmaN N (t • x) = t • sigmaN N x :=
    (sigmaN N).toLinearMap.map_smul_of_tower t x
  have hsq := hs.add (hzt.const_smul t)
  have hw : (pieceSandwich s q (ofCLM b)).toCLM + t • sigmaN N z ≤ 0 := by
    apply (OAI.Generator.weakOperator_upperBound_isClosed
      (0 : Op (HN N))).mem_of_tendsto hsq
    refine Eventually.of_forall fun J => ?_
    have h := (pieceSigma_le_iff).mpr (hδle J)
    rw [map_neg, hσ] at h
    change (pieceSandwich s q (ofCLM (a J).val)).toCLM +
      t • sigmaN N (∑ v ∈ J, d v) ≤ 0
    rw [pieceSandwich_spec]
    exact le_neg_iff_add_nonpos_right.mp h
  refine ⟨B, hb0, pieceSigma_le_iff.mp ?_⟩
  rw [map_neg, hσ]
  rw [show ofCLM b = ofCLM B.val from rfl, pieceSandwich_spec] at hw
  exact le_neg_iff_add_nonpos_right.mpr hw

private theorem piece_exact_negative (s : Spatial ι) (k : Core s) {q : pieceAlg s}
    (hqk : q.val ∈ k.alg) {b : pieceAlg s} (hb : 0 ≤ b.val)
    {z : N} (hz : IsStarProjection z) (hzc : IsCentral N z)
    {t : ℝ} (ht : 0 < t) (hneg : pieceDelta s q b ≤ -(t • z)) :
    ∃ a : pieceAlg s, 0 ≤ a.val ∧ pieceDelta s q a = -z := by
  let y := -(t⁻¹ • (z * pieceDelta s q b * z))
  have hy : z ≤ y := by
    have h := star_left_conjugate_le_conjugate hneg z
    simp only [hz.isSelfAdjoint.star_eq, mul_neg, neg_mul, mul_smul_comm,
      smul_mul_assoc, hz.isIdempotentElem.eq] at h
    have hs := smul_le_smul_of_nonneg_left h (inv_nonneg.mpr ht.le)
    simpa only [y, smul_neg, smul_smul, inv_mul_cancel₀ ht.ne', one_smul, neg_neg] using
      neg_le_neg hs
  have hyz : y * z = y := by
    dsimp only [y]
    rw [neg_mul, smul_mul_assoc, mul_assoc (z * pieceDelta s q b), hz.isIdempotentElem.eq]
  let w := 1 - z + y
  have hw : 1 ≤ w := by
    have h := add_le_add_right hy (1 - z)
    rwa [show 1 - z + z = 1 by abel] at h
  have hws : IsStrictlyPositive w :=
    ⟨zero_le_one.trans hw, CStarAlgebra.isUnit_of_le 1 hw ⟨zero_le_one, isUnit_one⟩⟩
  let r := w ^ (-(1 / 2) : ℝ)
  have hrs : IsSelfAdjoint r := (CFC.rpow_nonneg (a := w)).isSelfAdjoint
  have hwr : r * w * r = 1 := CFC.conjugate_rpow_neg_one_half w hws
  have hwz : w * z = y := by
    simp only [w, add_mul, hz.one_sub_mul_self, zero_add, hyz]
  have hry : r * y * r = z := calc
    _ = r * (w * z) * r := by rw [hwz]
    _ = (r * w * r) * z := by simp only [mul_assoc, hzc r]
    _ = z := by rw [hwr, one_mul]
  let v := pieceBetaD s (r * z)
  let a := t⁻¹ • (star v * b * v)
  have ha : 0 ≤ a.val := by
    have h : 0 ≤ (t⁻¹ : ℝ) • (star v.val * b.val * v.val) :=
      smul_nonneg (inv_nonneg.mpr ht.le) (star_left_conjugate_nonneg hb v.val)
    exact h
  refine ⟨a, ha, ?_⟩
  change pieceDelta s q (t⁻¹ • (star v * b * v)) = _
  rw [ContinuousLinearMap.map_smul_of_tower, pieceDelta_conjugate s k hqk]
  calc
    _ = -(r * y * r) := by
      simp only [y, star_mul, hz.isSelfAdjoint.star_eq, hrs.star_eq, hzc r, mul_neg, neg_mul,
        mul_smul_comm, smul_mul_assoc, mul_assoc, neg_neg]
    _ = -z := by rw [hry]

omit [WStarAlgebra N] in
private theorem state_re_pos (f : N →ₚ[ℂ] ℂ) {x : N} (hx : 0 ≤ x) (hne : f x ≠ 0) :
    0 < (f x).re := by
  have h := RCLike.nonneg_iff.mp (f.map_nonneg hx)
  exact lt_of_le_of_ne h.1 (fun he => hne (Complex.ext he.symm h.2))

private theorem piece_positive (s : Spatial ι) (k : Core s) {q : pieceAlg s}
    (hqk : q.val ∈ k.alg) (hq : IsStarProjection q.val) {p : N} (hp : IsStarProjection p)
    (hcp : IsCentral N p) (hqp : q.val ≤ pieceBeta s p)
    (f : N →ₚ[ℂ] ℂ)
    (hf : ∀ z : N, IsStarProjection z → IsCentral N z → z ≤ p → f z = 0 → z = 0)
    (hpos : ∀ b : pieceAlg s, b.val ∈ k.alg → 0 ≤ b.val →
      0 ≤ (f (pieceDelta s q b)).re)
    (m : pieceAlg s) (hm : 0 ≤ m.val) : 0 ≤ pieceDelta s q m := by
  by_contra hbad
  have hmstar : star m = m := Subtype.ext hm.star_eq
  have hy : IsSelfAdjoint (pieceDelta s q m) := by
    rw [isSelfAdjoint_iff, ← pieceDelta_star s hq, hmstar]
  obtain ⟨e, he, he0, hep, _, t, ht, hgap⟩ := negative_cut hp hcp hy
    (pieceDelta_supported s k hqk hq hp hqp m) hbad
  obtain ⟨z, hz⟩ := exists_central_support (predualEquiv N) he
  have hzc : IsCentral N z := fun x => (hz.1.2 x).eq
  have hzp : z ≤ p := by
    have hpe := (he.le_iff_mul_eq_right hp).mp hep
    have h := hz.2.2 (1 - p)
      ⟨hp.one_sub, fun x => (Commute.one_left x).sub_left (show Commute p x from hcp x)⟩
      (by rw [sub_mul, one_mul, hpe, sub_self])
    exact (hz.1.1.le_iff_mul_eq_right hp).mpr (by
      simpa only [sub_mul, one_mul, sub_eq_zero, eq_comm] using h)
  have hz0 : z ≠ 0 := fun h => he0 (le_antisymm (h ▸ hz.2.1) he.nonneg)
  obtain ⟨C, hC, hCneg⟩ := piece_central_negative s k hqk hm he hz hgap
  obtain ⟨a, ha0, ha⟩ := piece_exact_negative s k hqk hC hz.1.1 hzc ht hCneg
  let B := {x : s.K →WOT[ℂ] s.K | x.toCLM ∈ pieceAlg s ∧
    (pieceSandwich s q x).toCLM ≤ sigmaN N (-z)}
  have horbit : representedAveragingOrbit (pieceBeta s) (pieceBeta s) (ofCLM a.val) ⊆ B := by
    rintro _ ⟨n, row, hrow, rfl⟩
    let D : pieceAlg s :=
      ∑ i, pieceBetaD s (row i) * a * pieceBetaD s (star (row i))
    have hD : weakRepresentedRightAverage (pieceBeta s) (pieceBeta s) row (ofCLM a.val) =
        ofCLM D.val := by
      apply ContinuousLinearMapWOT.toCLM_injective
      change (∑ i, (pieceBeta s (row i)).comp
        (a.val.comp (pieceBeta s (row i)).adjoint)) = D.val
      rw [show D.val = ∑ i, (pieceBeta s (row i)) * a.val * pieceBeta s (star (row i))
        from map_sum (pieceAlg s).subtype _ _]
      simp only [map_star (pieceBeta s), ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.mul_def, comp_assoc]
    rw [hD]
    refine ⟨D.property, ?_⟩
    rw [pieceSandwich_spec]
    apply pieceSigma_le_iff.mpr
    dsimp only [D]
    simp only [map_sum, pieceDelta_right s k hqk, pieceDelta_left s k hqk]
    have hnegc (x : N) : Commute (-z) x := (show Commute z x from hzc x).neg_left
    simp_rw [ha, ← (hnegc (row _)).eq, mul_assoc (-z)]
    rw [← Finset.mul_sum, hrow, mul_one]
  obtain ⟨b, hbk, hb0, hborbit⟩ := k.average_pos a.val
    (pieceAlg_carrier s ▸ a.property) ha0
  have hbB := closure_minimal horbit (pieceDelta_bound_closed s q (-z)) hborbit
  let bD : pieceAlg s := ⟨b, hbB.1⟩
  have hble := hbB.2
  change (pieceSandwich s q (ofCLM bD.val)).toCLM ≤ sigmaN N (-z) at hble
  rw [pieceSandwich_spec] at hble
  have hfble := RCLike.re_le_re (f.mono (pieceSigma_le_iff.mp hble))
  change (f (pieceDelta s q bD)).re ≤ (f (-z)).re at hfble
  have hfz := state_re_pos f hz.1.1.nonneg (fun h => hz0 (hf z hz.1.1 hzc hzp h))
  simp only [map_neg, Complex.neg_re] at hfble
  linarith only [hfble, hpos bD hbk hb0, hfz]

private theorem piece_unit_lower (s : Spatial ι) (k : Core s) {q : pieceAlg s}
    (hqk : q.val ∈ k.alg) (hq : IsStarProjection q.val) {p : N} (hp : IsStarProjection p)
    (hcp : IsCentral N p) (hqp : q.val ≤ pieceBeta s p)
    (f : N →ₚ[ℂ] ℂ)
    (hf : ∀ z : N, IsStarProjection z → IsCentral N z → z ≤ p → f z = 0 → z = 0)
    (hdom : ∀ r : N, IsCentral N r → 0 ≤ r →
      (f r).re ≤ (f (pieceDelta s q (pieceBetaD s r))).re) :
    p ≤ pieceDelta s q 1 := by
  let u := pieceDelta s q 1
  have huc (n : N) : u * n = n * u := by
    have hl := pieceDelta_left s k hqk n 1
    have hr := pieceDelta_right s k hqk n 1
    simp only [mul_one, one_mul] at hl hr
    exact hr.symm.trans hl
  have hu : IsSelfAdjoint u := by
    rw [isSelfAdjoint_iff]
    simpa only [u, star_one] using (pieceDelta_star s hq (1 : pieceAlg s)).symm
  have hup : p * u = u := pieceDelta_supported s k hqk hq hp hqp 1
  by_contra h
  obtain ⟨e, he, he0, hep, hec, t, ht, hgap⟩ := negative_cut hp hcp
    (hu.sub hp.isSelfAdjoint) (by rw [mul_sub, hup, hp.isIdempotentElem.eq])
    (fun h0 => h (sub_nonneg.mp h0))
  have hce : IsCentral N e := hec fun n =>
    ((show Commute u n from huc n).sub_left (show Commute p n from hcp n)).eq
  have hep' := (he.le_iff_mul_eq_left hp).mp hep
  rw [mul_sub, hep', sub_mul, ← huc e, mul_assoc u, he.isIdempotentElem.eq, huc e]
    at hgap
  have htest := hdom e hce he.nonneg
  have heq : pieceDelta s q (pieceBetaD s e) = e * u := by
    simpa only [mul_one] using pieceDelta_left s k hqk e 1
  rw [heq] at htest
  have hneg := RCLike.re_le_re (f.mono hgap)
  change (f (e * u - e)).re ≤ (f (-(t • e))).re at hneg
  have hfe := state_re_pos f he.nonneg (fun hz => he0 (hf e he hce hep hz))
  simp only [map_sub, map_neg, f.map_smul_of_tower,
    Complex.sub_re, Complex.neg_re, Complex.smul_re, smul_eq_mul] at hneg
  linarith only [hneg, htest, mul_pos ht hfe]

private theorem piece_normalize (s : Spatial ι) (k : Core s) {q : pieceAlg s}
    (hqk : q.val ∈ k.alg) (hq : IsStarProjection q.val) {p : N} (hp : IsStarProjection p)
    (hcp : IsCentral N p) (hqp : q.val ≤ pieceBeta s p)
    (hpos : ∀ d : pieceAlg s, 0 ≤ d.val → 0 ≤ pieceDelta s q d)
    (hunit : p ≤ pieceDelta s q 1) :
    ∃ E : A →L[ℂ] N, ‖E‖ ≤ 1 ∧ (∀ a, p * E a = E a) ∧
      ∀ n : N, E (ι n) = p * n := by
  let δ := pieceDelta s q
  let u := δ 1
  have hleft (n : N) (d : pieceAlg s) := pieceDelta_left s k hqk n d
  have hright (n : N) (d : pieceAlg s) := pieceDelta_right s k hqk n d
  have hsupp (d : pieceAlg s) := pieceDelta_supported s k hqk hq hp hqp d
  have huc (n : N) : Commute u n := by
    have hl := hleft n 1
    have hr := hright n 1
    simp only [mul_one, one_mul] at hl hr
    exact hr.symm.trans hl
  let w := 1 - p + u
  have hw : 1 ≤ w := by
    change (1 : N) ≤ 1 - p + u
    have h := add_le_add_right hunit (1 - p)
    rwa [show 1 - p + p = 1 by abel] at h
  have hwc (n : N) : Commute w n :=
    ((Commute.one_left n).sub_left (show Commute p n from hcp n)).add_left (huc n)
  obtain ⟨W, hW⟩ := CStarAlgebra.isUnit_of_le (1 : N) hw ⟨zero_le_one, isUnit_one⟩
  let v : N := ↑W⁻¹
  have hv : 0 ≤ v := CFC.inv_nonneg_of_nonneg W (hW.symm ▸ zero_le_one.trans hw)
  have hvc (n : N) : Commute v n :=
    (show Commute (↑W : N) n by rw [hW]; exact hwc n).units_inv_left
  have hwpu : w * p = u := by
    change (1 - p + u) * p = u
    rw [add_mul, hp.one_sub_mul_self, zero_add, (huc p).eq, hsupp 1]
  have hvu : v * u = p := by
    rw [← hwpu, ← mul_assoc, ← hW]
    exact (Units.inv_mul W).symm ▸ one_mul p
  let J := (ContinuousLinearMap.mul ℂ N v).comp δ
  have hJleft (n : N) (d : pieceAlg s) : J (pieceBetaD s n * d) = n * J d := by
    change v * δ (pieceBetaD s n * d) = n * (v * δ d)
    rw [hleft, ← mul_assoc, (hvc n).eq, mul_assoc]
  have hJright (n : N) (d : pieceAlg s) : J (d * pieceBetaD s n) = J d * n := by
    change v * δ (d * pieceBetaD s n) = v * δ d * n
    rw [hright, mul_assoc]
  have hJp (d : pieceAlg s) : p * J d = J d := by
    change p * (v * δ d) = v * δ d
    rw [← mul_assoc, ← (hvc p).eq, mul_assoc, hsupp]
  have hJone : J 1 = p := hvu
  have hJβ (n : N) : J (pieceBetaD s n) = p * n := by
    simpa only [one_mul, hJone] using hJright n 1
  have hJpos (d : pieceAlg s) (hd : 0 ≤ d.val) : 0 ≤ J d :=
    Commute.mul_nonneg hv (hpos d hd) (hvc (δ d))
  have hJstar (d : pieceAlg s) : J (star d) = star (J d) := by
    change v * δ (star d) = star (v * δ d)
    rw [pieceDelta_star s hq, star_mul, hv.star_eq, (hvc (star (δ d))).eq]
  have hJnorm (d : pieceAlg s) : ‖J d‖ ≤ ‖d.val‖ := by
    let z := J d
    let b := d - pieceBetaD s z
    have hz : J (pieceBetaD s z) = z := (hJβ z).trans (hJp d)
    have hSchwarz : star z * z ≤ J (star d * d) := by
      have h := hJpos (star b * b) (star_mul_self_nonneg b.val)
      have hexp : J (star b * b) = J (star d * d) - star z * z := by
        dsimp only [b]
        simp only [star_sub, sub_mul, mul_sub, map_sub, ← map_star (pieceBetaD s),
          hJleft, hJright, hJstar, hz]
        change J (star d * d) - star z * z - (star z * z - star z * z) = _
        abel
      rw [hexp] at h
      exact sub_nonneg.mp h
    let C := ‖d.val‖ ^ 2
    have hupper : J (star d * d) ≤ C • p := by
      have h : 0 ≤ (C • (1 : pieceAlg s) - star d * d).val := by
        change 0 ≤ C • (1 : Op s.K) - star d.val * d.val
        apply sub_nonneg.mpr
        simpa only [Algebra.algebraMap_eq_smul_one, C] using
          CStarAlgebra.star_mul_le_algebraMap_norm_sq d.val
      have hh := hJpos _ h
      rwa [map_sub, ContinuousLinearMap.map_smul_of_tower, hJone, sub_nonneg] at hh
    have hn := CStarAlgebra.norm_le_norm_of_le_of_nonneg (hSchwarz.trans hupper)
      (star_mul_self_nonneg z)
    rw [CStarRing.norm_star_mul_self, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      at hn
    have hp1 := (CStarAlgebra.norm_le_one_iff_of_nonneg p hp.nonneg).mpr hp.le_one
    have hh : ‖z‖ * ‖z‖ ≤ ‖d.val‖ ^ 2 :=
      hn.trans (mul_le_of_le_one_right (sq_nonneg _) hp1)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa only [sq] using hh)
  let Φ : A →L[ℂ] pieceAlg s := LinearMap.mkContinuous (piecePhi s).toLinearMap 1
    (fun a => by
      change ‖s.φ a‖ ≤ 1 * ‖a‖
      rw [one_mul]
      exact NonUnitalStarAlgHom.norm_apply_le s.φ a)
  let E := J.comp Φ
  refine ⟨E, E.opNorm_le_bound zero_le_one (fun a => ?_), fun a => hJp (Φ a), hJβ⟩
  rw [one_mul]
  exact (hJnorm (Φ a)).trans (NonUnitalStarAlgHom.norm_apply_le s.φ a)

theorem exists_piece {ι : N →⋆ₐ[ℂ] A} (s : Spatial ι) (k : Core s)
    (p : N) (hp : IsStarProjection p) (hc : IsCentral N p)
    (hf : HasCentralFaithfulNormalState (predualEquiv N) p) :
    ∃ E : A →L[ℂ] N, ‖E‖ ≤ 1 ∧ (∀ a, p * E a = E a) ∧
      ∀ n : N, E (ι n) = p * n := by
  obtain ⟨f, hfn, hf1, hfp, hf⟩ := hf
  obtain ⟨q, hqk, hq, hqp, htest⟩ := piece_select s k hp hc f hfn (hfp.trans hf1.symm)
  have hpos := piece_positive s k hqk hq hp hc hqp f hf (fun b hb hb0 => by
    rw [pieceDelta_apply]
    exact (htest b hb hb0).1)
  have hunit := piece_unit_lower s k hqk hq hp hc hqp f hf (fun r hrc hr => by
    have hh := (htest (pieceBetaD s r) (k.central_mem r hrc)
      (map_nonneg (pieceBeta s) hr)).2
    have he : pieceF s (pieceBetaD s r) = r := by
      simpa only [mul_one, pieceF_one] using pieceF_left s r 1
    rw [pieceDelta_apply]
    rwa [he] at hh)
  exact piece_normalize s k hqk hq hp hc hqp hpos hunit

end

end BoundedProjection.CS95
