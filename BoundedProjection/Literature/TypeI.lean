import BoundedProjection.Basic.Cluster
import BoundedProjection.Literature.Bridge
import OAI.Analysis.BoundedHochschild.FiniteTypeIVanishing
import OAI.Analysis.BoundedHochschild.ScalarMatrixActions

/-!
# Finite type I algebras

Finite type I von Neumann algebras are injective.
-/

open scoped Topology ENNReal NNReal BigOperators CStarAlgebra ComplexOrder
open Filter

namespace BoundedProjection

universe u v w

noncomputable section

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

open OAI.HochschildMatrixSystems OAI.HochschildCorners
open OAI.BoundedHochschild (supported_sum_norm_le)
open OAI.BoundedHochschild.KadisonRingrose

private theorem row_sum_norm_le {A : Type*} [CStarAlgebra A] {n : ℕ}
    (v : Fin n → A) (p : A) (hp : ‖p‖ ≤ 1)
    (hv : ∀ i j, v i * star (v j) = if i = j then p else 0)
    (r : Fin n → ℂ) (hr : ‖∑ i, r i * star (r i)‖ ≤ 1) :
    ‖∑ i, r i • v i‖ ≤ 1 := by
  classical
  have h : (∑ i, r i • v i) * star (∑ i, r i • v i) =
      (∑ i, r i * star (r i)) • p := by
    simp only [star_sum, star_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm, hv, smul_smul, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm]
  have hn : ‖∑ i, r i • v i‖ * ‖∑ i, r i • v i‖ ≤ 1 := by
    rw [← CStarRing.norm_self_mul_star, h, norm_smul]
    exact mul_le_one₀ hr (norm_nonneg _) hp
  nlinarith [norm_nonneg (∑ i, r i • v i)]

private theorem matrix_coefficients_norm_le {A : Type*} [CStarAlgebra A] {n : ℕ}
    (v : Fin n → A) (p : A) (hp : ‖p‖ ≤ 1)
    (hv : ∀ i j, v i * star (v j) = if i = j then p else 0)
    (f : A →L[ℂ] ℂ) (hf : ‖f‖ ≤ 1) (x : A) :
    ‖CStarMatrix.ofMatrix (fun i j => f (v i * x * star (v j)))‖ ≤ ‖x‖ := by
  apply norm_le_of_rowCol
  intro r s hr hs
  have hleft := row_sum_norm_le v p hp hv r hr
  have hright : ‖∑ j, s j • star (v j)‖ ≤ 1 := by
    have h := row_sum_norm_le v p hp hv (fun j => star (s j)) (by simpa using hs)
    simpa only [← norm_star (∑ j, star (s j) • v j), star_sum, star_smul, star_star] using h
  have he : (∑ i, ∑ j, r i * f (v i * x * star (v j)) * s j) =
      f ((∑ i, r i • v i) * x * (∑ j, s j • star (v j))) := by
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc,
      mul_smul_comm, map_smul, smul_eq_mul]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  change ‖∑ i, ∑ j, r i * f (v i * x * star (v j)) * s j‖ ≤ ‖x‖
  rw [he]
  calc
    _ ≤ ‖f‖ * ‖((∑ i, r i • v i) * x) * (∑ j, s j • star (v j))‖ := f.le_opNorm _
    _ ≤ ‖f‖ * ((‖∑ i, r i • v i‖ * ‖x‖) * ‖∑ j, s j • star (v j)‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg f)
      refine (norm_mul_le _ _).trans ?_
      exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ 1 * ((1 * ‖x‖) * 1) := by gcongr
    _ = ‖x‖ := by simp

private theorem matrix_block_retraction {A M : Type*} [CStarAlgebra A] [CStarAlgebra M]
    (ι : M →⋆ₙₐ[ℂ] A) (hι : Function.Injective ι)
    {n : ℕ} (j : Fin n) (b : Fin n → Fin n → M) (p : M) (hp : IsStarProjection p)
    (hb : ∀ a c, star (b a c) = b c a)
    (hmul : ∀ a c d e, b a c * b d e = if c = d then b a e else 0)
    (hsum : ∑ a, b a a = p) :
    ∃ F : A →L[ℂ] M, ‖F‖ ≤ 1 ∧
      (∀ x, p * F x = F x ∧ F x * p = F x) ∧
      (∀ x, F (ι p * x) = F x) ∧
      (∀ a c, F (ι (b a c)) = b a c) := by
  classical
  have hdiag : ∀ i, IsStarProjection (b i i) := fun i =>
    ⟨by simp [IsIdempotentElem, hmul], hb i i⟩
  have hleft (a c : Fin n) : p * b a c = b a c := by
    rw [← hsum, Finset.sum_mul]
    simp [hmul]
  have hright (a c : Fin n) : b a c * p = b a c := by
    rw [← hsum, Finset.mul_sum]
    simp [hmul]
  let v (i : Fin n) := ι (b j i)
  have hv (i k : Fin n) : v i * star (v k) = if i = k then ι (b j j) else 0 := by
    simp only [v, ← map_star, hb, ← map_mul, hmul]
    split_ifs <;> simp
  obtain ⟨f, hf, hfv⟩ := exists_dual_vector'' ℂ (ι (b j j))
  let T : A →ₗ[ℂ] M :=
    { toFun := fun x => ∑ a, ∑ c, f (v a * x * star (v c)) • b a c
      map_add' := fun x y => by simp [mul_add, add_mul, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x => by simp [mul_smul_comm, smul_mul_assoc, smul_smul, Finset.smul_sum] }
  have hT (x : A) : ‖T x‖ ≤ 1 * ‖x‖ := by
    let Q : CStarMatrix (Fin n) (Fin n) ℂ :=
      CStarMatrix.ofMatrix (fun a c => f (v a * x * star (v c)))
    have hQ : ‖Q‖ ≤ ‖x‖ :=
      matrix_coefficients_norm_le v _ ((hdiag j).map ι).norm_le hv f hf x
    let X := scalarMatrixHom M n Q
    have hX : ‖X‖ ≤ ‖Q‖ :=
      NonUnitalStarAlgHom.norm_apply_le (scalarMatrixHom M n).toNonUnitalStarAlgHom Q
    have he : T x = ∑ a, ∑ c, b a j * X a c * b j c := by
      simp only [T, X, Q, LinearMap.coe_mk, AddHom.coe_mk, scalarMatrixHom_apply,
        CStarMatrix.ofMatrix_apply, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
        smul_mul_assoc, hmul, if_true]
      rfl
    have hl : (∑ a, b a j * star (b a j)) = p := by simpa [hb, hmul] using hsum
    have hr : (∑ c, star (b j c) * b j c) = p := by simpa [hb, hmul] using hsum
    rw [he]
    apply (norm_rowCol_le X (fun a => b a j) (fun c => b j c)).trans
    rw [hl, hr]
    have hsqrt : Real.sqrt ‖p‖ ≤ 1 := (Real.sqrt_le_sqrt hp.norm_le).trans_eq Real.sqrt_one
    calc
      _ ≤ 1 * ‖x‖ * 1 := by gcongr; exact hX.trans hQ
      _ = _ := mul_one _
  let F := T.mkContinuous 1 hT
  refine ⟨F, F.opNorm_le_bound zero_le_one hT, ?_, ?_, ?_⟩
  · intro x
    constructor
    · change p * T x = T x
      simp [T, Finset.mul_sum, mul_smul_comm, hleft]
    · change T x * p = T x
      simp [T, Finset.sum_mul, smul_mul_assoc, hright]
  · intro x
    change T (ι p * x) = T x
    have hvp (i : Fin n) : v i * ι p = v i := by
      change ι (b j i) * ι p = ι (b j i)
      rw [← map_mul, hright]
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, ← mul_assoc, hvp]
  · intro a c
    change T (ι (b a c)) = b a c
    have hval (i k : Fin n) :
        v i * ι (b a c) * star (v k) =
          if i = a ∧ c = k then ι (b j j) else 0 := by
      simp only [v, ← map_star, hb, ← map_mul, hmul]
      split_ifs with h₁ h₂ <;> simp_all
    have he : T (ι (b a c)) = f (ι (b j j)) • b a c := by
      simp [T, hval, ite_and, apply_ite f, ite_smul, Finset.sum_ite_eq, Finset.sum_ite_eq']
    rw [he, hfv]
    by_cases hz : b j j = 0
    · have hzero : b a c = 0 := by
        have ha : b a j = 0 := by
          simpa [hz] using (hmul a j j j).symm
        simpa [ha] using (hmul a j j c).symm
      rw [hzero, smul_zero]
    · have hn : ‖ι (b j j)‖ = 1 := by
        rw [NonUnitalStarAlgHom.norm_map ι hι]
        apply mul_left_cancel₀ (norm_ne_zero_iff.mpr hz)
        rw [mul_one, ← CStarRing.norm_star_mul_self, hb, hmul, if_pos rfl]
      simp [hn]

private theorem partition_retraction {A M : Type*} [CStarAlgebra A] [CStarAlgebra M]
    (ι : M →⋆ₙₐ[ℂ] A) (hι : Function.Injective ι)
    {n r : ℕ} (E : MatrixSystem M n) (j : Fin n)
    (hcomm : ∀ a b : E.commutant, Commute a b)
    (p : Fin r → E.commutant) (hp : ∀ k, IsStarProjection (p k))
    (ho : ∀ k l, k ≠ l → p k * p l = 0) (hs : ∑ k, p k = 1) :
    ∃ F : A →L[ℂ] M, ‖F‖ ≤ 1 ∧
      ∀ (q : E.commutant), (∀ k, q * p k = 0 ∨ q * p k = p k) →
        ∀ a b, F (ι ((q : M) * E.entry a b)) = (q : M) * E.entry a b := by
  classical
  have hblock (k : Fin r) := by
    let z : M := p k
    let b (a c : Fin n) := z * E.entry a c
    have hz := E.partition_coe_projection p hp k
    have hc (x : M) : z * x = x * z := E.commutant_central hcomm (p k) x
    have hb (a c : Fin n) : star (b a c) = b c a := by
      have hzstar : star z = z := hz.isSelfAdjoint.star_eq
      simp only [b, star_mul, E.star_entry, hzstar]
      exact (hc _).symm
    have hmul (a c d e : Fin n) : b a c * b d e = if c = d then b a e else 0 := by
      change (z * E.entry a c) * (z * E.entry d e) = _
      calc
        _ = z * (E.entry a c * z) * E.entry d e := by simp only [mul_assoc]
        _ = z * (E.entry a c * E.entry d e) := by
          rw [← hc (E.entry a c), ← mul_assoc z z, hz.isIdempotentElem.eq, mul_assoc]
        _ = _ := by rw [E.entry_mul, mul_ite, mul_zero]
    have hsum : ∑ a, b a a = z := by
      simp only [b, ← Finset.mul_sum, E.sum_diagonal, mul_one]
    exact matrix_block_retraction ι hι j b z hz hb hmul hsum
  choose F hF hsupport hcompress hfix using hblock
  let T : A →L[ℂ] M := ∑ k, F k
  refine ⟨T, ?_, ?_⟩
  · apply T.opNorm_le_bound zero_le_one
    intro x
    simp only [T, ContinuousLinearMap.sum_apply, one_mul]
    exact supported_sum_norm_le (fun k => (p k : M)) (fun k => F k x)
      (E.partition_coe_projection p hp) (E.partition_coe_orthogonal p ho)
      (fun k => (hsupport k x).1) (fun k => (hsupport k x).2) Finset.univ ‖x‖ (norm_nonneg x)
      (fun k _ => ((F k).le_opNorm x).trans (by
        simpa using (mul_le_mul_of_nonneg_right (hF k) (norm_nonneg x))))
  · intro q hq a b
    have hf (k : Fin r) :
        F k (ι ((q : M) * E.entry a b)) = ((q : M) * (p k : M)) * E.entry a b := by
      rw [← hcompress k (ι ((q : M) * E.entry a b)), ← map_mul, ← mul_assoc,
        E.commutant_central hcomm (p k) (q : M)]
      rcases hq k with hk | hk
      · have he : (q : M) * (p k : M) = 0 := congrArg Subtype.val hk
        rw [he, zero_mul, map_zero, map_zero]
      · have he : (q : M) * (p k : M) = (p k : M) := congrArg Subtype.val hk
        rw [he]
        exact hfix k a b
    simp only [T, ContinuousLinearMap.sum_apply, hf, ← Finset.sum_mul, ← Finset.mul_sum,
      E.partition_coe_sum p hs, mul_one]

private theorem homogeneous_retraction {A M : Type*} [CStarAlgebra A] [CStarAlgebra M]
    [WStarAlgebra M] (ι : M →⋆ₙₐ[ℂ] A) (hι : Function.Injective ι)
    {n : ℕ} (E : MatrixSystem M n) (j : Fin n)
    (hcomm : ∀ a b : E.commutant, Commute a b) :
    ∃ F : A →L[ℂ] M, ‖F‖ ≤ 1 ∧ ∀ x, F (ι x) = x := by
  classical
  let : CommCStarAlgebra E.commutant := { mul_comm := fun a b => (hcomm a b).eq }
  let Q := {q : E.commutant // IsStarProjection q}
  choose r p hp ho hs href using fun S : Finset Q => exists_refining_partition S
  choose F hF hfix using fun S : Finset Q =>
    partition_retraction ι hι E j hcomm (p S) (hp S) (ho S) (hs S)
  let U : Ultrafilter (Finset Q) := Ultrafilter.of atTop
  have hU : (U : Filter (Finset Q)) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨T, hT, hlim⟩ := exists_cluster U F 1 zero_le_one hF
  have hproj (q : Q) (a b : Fin n) :
      T (ι ((q.val : M) * E.entry a b)) = (q.val : M) * E.entry a b := by
    have he : ∀ᶠ S in U, F S (ι ((q.val : M) * E.entry a b)) =
        (q.val : M) * E.entry a b := by
      apply hU
      filter_upwards [eventually_ge_atTop ({q} : Finset Q)] with S hS
      exact hfix S q.val (href S q (hS (Finset.mem_singleton_self q))) a b
    letI := weakStar M
    apply tendsto_weakStar_unique M (hlim _)
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with S hS using hS.symm
  let e := predualEquiv M
  obtain ⟨P, _, hP⟩ := OAI.HochschildSakai.exists_abstract_star_preadjoint e
  let eC := E.commutantPredualEquiv e (OAI.HochschildSakai.mul_hasPreadjoint e)
    (OAI.HochschildSakai.mul_right_hasPreadjoint e) P hP
  let ιL := (LinearMap.ofClass ι : M →ₗ[ℂ] A).mkContinuous 1 fun x => by
    simpa using NonUnitalStarAlgHom.norm_apply_le ι x
  let D := T.comp ιL - ContinuousLinearMap.id ℂ M
  have hcoord (a b : Fin n) (c : E.commutant) : D ((c : M) * E.entry a b) = 0 := by
    let L : E.commutant →L[ℂ] M := D.comp
      (((ContinuousLinearMap.mul ℂ M).flip (E.entry a b)).comp
        E.commutant.toSubalgebra.toSubmodule.subtypeL)
    have hspan : Submodule.span ℂ {q : E.commutant | IsStarProjection q} ≤ L.ker := by
      apply Submodule.span_le.mpr
      intro q hq
      change T (ι ((q : M) * E.entry a b)) - ((q : M) * E.entry a b) = 0
      exact sub_eq_zero.mpr (hproj ⟨q, hq⟩ a b)
    have hclosed := Submodule.topologicalClosure_minimal _ hspan L.isClosed_ker
    rw [OAI.HochschildSakai.projection_span_dense eC] at hclosed
    exact hclosed (Submodule.mem_top : c ∈ (⊤ : Submodule ℂ E.commutant))
  refine ⟨T, hT, fun x => sub_eq_zero.mp ?_⟩
  change D x = 0
  rw [← E.reconstruct x, map_sum]
  apply Finset.sum_eq_zero
  intro a _
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro b _
  have h := hcoord a b ⟨_, E.coefficient_mem a b x⟩
  exact ((E.coefficient_mem a b x a b).eq ▸ h)


/-- Finite type I von Neumann algebras are injective [Bla06, IV.2.2.10], so the identity of M
extends to a unital completely positive, hence contractive, map from any unital C*-algebra
containing M [Bla06, IV.2.1.3]. -/
theorem contractive_of_finite_typeI {A : Type v} {M : Type u} [CStarAlgebra A] [CStarAlgebra M]
    [WStarAlgebra M] (hfin : IsFiniteW M) (hI : IsTypeI M) (ι : M →⋆ₐ[ℂ] A)
    (hι : Function.Injective ι) : ∃ E : A →L[ℂ] M, (∀ m, E (ι m) = m) ∧ ‖E‖ ≤ 1 := by
  classical
  have htype : OAI.FinitePathMain.TypeICentralSummand (1 : M) := by
    refine ⟨⟨IsStarProjection.one M, fun a => by simp [Commute, SemiconjBy]⟩, ?_⟩
    intro z hz _ hz0
    obtain ⟨p, hp, hp0, hpz⟩ := hI z hz.1 (fun a => (hz.2 a).eq) hz0
    exact ⟨p, ⟨hp.1, fun a b => hp.2 a b⟩, (hp.1.le_iff_mul_eq_left hz.1).mpr hpz, hp0⟩
  obtain ⟨D, hD⟩ := finite_typeI_central_partition (predualEquiv M) hfin htype
  have hpiece (i : D.Index) : ∃ F : A →L[ℂ] M, ‖F‖ ≤ 1 ∧
      (∀ x, D.projection i * F x = F x ∧ F x * D.projection i = F x) ∧
      ∀ m, F (ι m) = D.projection i * m := by
    obtain ⟨hp, n, E, j, hj⟩ := D.property i
    let p := D.projection i
    let e := predualEquiv M
    letI : WStarAlgebra (Corner p hp) :=
      ⟨⟨CornerPredual p hp e, inferInstance, inferInstance, inferInstance,
        ⟨cornerPredualEquiv p hp e⟩⟩⟩
    let σ := ι.toNonUnitalStarAlgHom.comp (NonUnitalStarSubalgebraClass.subtype (corner p hp))
    have hσ : Function.Injective σ := hι.comp Subtype.val_injective
    obtain ⟨F, hF, hfix⟩ :=
      homogeneous_retraction σ hσ E j (E.commutant_commutative_of_abelian_diagonal j hj)
    let C := ContinuousLinearMap.mul ℂ A (ι p)
    let G := (OAI.BoundedHochschild.CentralCorner.includeMap p hp).comp (F.comp C)
    refine ⟨G, ?_, fun x => (F (C x)).property, ?_⟩
    · apply G.opNorm_le_bound zero_le_one
      intro x
      change ‖F (ι p * x)‖ ≤ 1 * ‖x‖
      calc
        _ ≤ ‖F‖ * ‖ι p * x‖ := F.le_opNorm _
        _ ≤ 1 * (‖ι p‖ * ‖x‖) := by gcongr; exact norm_mul_le _ _
        _ ≤ 1 * ‖x‖ := by
          have hin : ‖ι p‖ ≤ 1 := ((hp.map ι).norm_le)
          exact mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_right hin (norm_nonneg x)).trans_eq (one_mul _)) zero_le_one
    · intro m
      let a := OAI.BoundedHochschild.CentralCorner.compressMap p hp (D.central i) m
      have he : C (ι m) = σ a := (map_mul ι p m).symm
      change (F (C (ι m)) : M) = p * m
      rw [he, hfix]
      rfl
  choose F hF hsupport hfix using hpiece
  let G (s : Finset D.Index) : A →L[ℂ] M := ∑ i ∈ s, F i
  have hG (s : Finset D.Index) : ‖G s‖ ≤ 1 := by
    apply (G s).opNorm_le_bound zero_le_one
    intro x
    simp only [G, ContinuousLinearMap.sum_apply, one_mul]
    exact supported_sum_norm_le D.projection (fun i => F i x) D.isProjection D.orthogonal
      (fun i => (hsupport i x).1) (fun i => (hsupport i x).2) s ‖x‖ (norm_nonneg x)
      (fun i _ => ((F i).le_opNorm x).trans (by
        simpa using (mul_le_mul_of_nonneg_right (hF i) (norm_nonneg x))))
  let U : Ultrafilter (Finset D.Index) := Ultrafilter.of atTop
  have hU : (U : Filter (Finset D.Index)) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨T, hT, hlim⟩ := exists_cluster U G 1 zero_le_one hG
  refine ⟨T, fun m => sub_eq_zero.mp (D.total _ (by rw [hD, zero_mul]) ?_), hT⟩
  intro i
  have he : ∀ᶠ s in U, D.projection i * G s (ι m) = D.projection i * m := by
    apply hU
    filter_upwards [eventually_ge_atTop ({i} : Finset D.Index)] with s hs
    have hi := hs (Finset.mem_singleton_self i)
    simp only [G, ContinuousLinearMap.sum_apply, hfix, Finset.mul_sum, ← mul_assoc]
    exact Finset.sum_eq_single_of_mem i hi (fun j _ hj => by
      rw [D.orthogonal i j (Ne.symm hj), zero_mul]) |>.trans
        (by rw [(D.isProjection i).isIdempotentElem.eq])
  rw [mul_sub]
  apply sub_eq_zero.mpr
  letI := weakStar M
  apply tendsto_weakStar_unique M
    (((weakStar_continuous_mul_left M (D.projection i)).tendsto _).comp (hlim (ι m)))
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with s hs using hs.symm

end

end BoundedProjection
