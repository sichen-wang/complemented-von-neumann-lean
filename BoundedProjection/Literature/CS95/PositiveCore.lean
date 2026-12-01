import BoundedProjection.Literature.CS95.SpatialModel
import OAI.Analysis.BoundedHochschild.MinimalRepresentedAverages
import OAI.Analysis.FactorGeneration.OperatorLimits

/-!
# Positive elements of the multiplier algebra

A weak-operator closed star algebra inside the bicommutant that is mapped into the center, and
positive representatives of row averages inside it.
-/

namespace BoundedProjection.CS95

open OAI.BoundedHochschild.KadisonRingrose
open scoped Topology ComplexOrder InnerProductSpace CStarAlgebra BigOperators

noncomputable section

universe u v w

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

variable {N : Type u} {A : Type v} [CStarAlgebra N] [WStarAlgebra N] [CStarAlgebra A]

structure Core {ι : N →⋆ₐ[ℂ] A} (s : Spatial ι) where
  alg : StarSubalgebra ℂ (s.K →L[ℂ] s.K)
  in_generated : ∀ d ∈ alg, d ∈ generated s.φ
  wot_closed : IsClosed {w : s.K →WOT[ℂ] s.K | w.toCLM ∈ alg}
  central_mem : ∀ z : N, IsCentral N z → s.φ (ι z) ∈ alg
  left_eq : ∀ c ∈ alg, ∀ n : N, (sigmaN N n).comp (s.S.comp c) =
    (s.S.comp c).comp (s.φ (ι n))
  right_eq : ∀ c ∈ alg, ∀ n : N, (s.φ (ι n)).comp (c.comp s.T) =
    (c.comp s.T).comp (sigmaN N n)
  average_pos : ∀ a ∈ generated s.φ, 0 ≤ a →
    ∃ b ∈ alg, 0 ≤ b ∧ ContinuousLinearMapWOT.ofCLM b ∈
      closedRepresentedAveragingOrbit (s.φ.comp ι) (s.φ.comp ι)
        (ContinuousLinearMapWOT.ofCLM a)

open ContinuousLinearMapWOT (ofCLM)
open ContinuousLinearMap (comp_assoc adjoint_comp star_eq_adjoint)

variable {ι : N →⋆ₐ[ℂ] A}

private abbrev beta (s : Spatial ι) := s.φ.comp ι

private def generatedAlg (s : Spatial ι) : StarSubalgebra ℂ (s.K →L[ℂ] s.K) :=
  StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ (Set.range s.φ) :
    Set (s.K →L[ℂ] s.K))

private theorem generatedAlg_carrier (s : Spatial ι) :
    (generatedAlg s : Set (s.K →L[ℂ] s.K)) = generated s.φ := by
  have hr : star (Set.range s.φ) ⊆ Set.range s.φ := by
    intro x hx
    rcases (Set.mem_star.mp hx) with ⟨a, ha⟩
    exact ⟨star a, by rw [map_star, ha, star_star]⟩
  rw [generatedAlg, StarSubalgebra.coe_centralizer_centralizer, Set.union_eq_left.mpr hr]
  rfl

private theorem phi_mem_generatedAlg (s : Spatial ι) (a : A) :
    s.φ a ∈ generatedAlg s := by
  change s.φ a ∈ (generatedAlg s : Set (s.K →L[ℂ] s.K))
  rw [generatedAlg_carrier]
  exact Set.subset_centralizer_centralizer ⟨a, rfl⟩

private theorem generatedAlg_closed (s : Spatial ι) :
    IsClosed {w : s.K →WOT[ℂ] s.K | w.toCLM ∈ generatedAlg s} := by
  let C := Set.centralizer (Set.range s.φ)
  have he : {w : s.K →WOT[ℂ] s.K | w.toCLM ∈ generatedAlg s} =
      ⋂ q : C, {w | ofCLM q.val * w = w * ofCLM q.val} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    change w.toCLM ∈ (generatedAlg s : Set (s.K →L[ℂ] s.K)) ↔ _
    rw [generatedAlg_carrier]
    constructor
    · intro hw q
      exact congrArg ofCLM (hw q.val q.property)
    · intro hw q hq
      exact ContinuousLinearMapWOT.ofCLM_injective (hw ⟨q, hq⟩)
  rw [he]
  exact isClosed_iInter fun q =>
    isClosed_eq (continuous_const_mul _) (continuous_mul_const _)

private def leftSpace (s : Spatial ι) : Submodule ℂ (s.K →L[ℂ] s.K) where
  carrier := {l | l ∈ generatedAlg s ∧ ∀ n : N, (sigmaN N n).comp (s.S.comp l) =
    (s.S.comp l).comp (beta s n)}
  zero_mem' := ⟨(generatedAlg s).zero_mem, by simp⟩
  add_mem' := by
    rintro l l' ⟨hl, eql⟩ ⟨hl', eql'⟩
    refine ⟨(generatedAlg s).add_mem hl hl', fun n => ?_⟩
    simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, eql n, eql' n]
  smul_mem' := by
    rintro t l ⟨hl, eql⟩
    refine ⟨(generatedAlg s).smul_mem hl t, fun n => ?_⟩
    simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, eql n]

private def rightSpace (s : Spatial ι) : Submodule ℂ (s.K →L[ℂ] s.K) where
  carrier := {r | r ∈ generatedAlg s ∧ ∀ n : N, (beta s n).comp (r.comp s.T) =
    (r.comp s.T).comp (sigmaN N n)}
  zero_mem' := ⟨(generatedAlg s).zero_mem, by simp⟩
  add_mem' := by
    rintro r r' ⟨hr, eqr⟩ ⟨hr', eqr'⟩
    refine ⟨(generatedAlg s).add_mem hr hr', fun n => ?_⟩
    simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, eqr n, eqr' n]
  smul_mem' := by
    rintro t r ⟨hr, eqr⟩
    refine ⟨(generatedAlg s).smul_mem hr t, fun n => ?_⟩
    simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, eqr n]

private theorem one_mem_leftSpace (s : Spatial ι) : 1 ∈ leftSpace s :=
  ⟨(generatedAlg s).one_mem, fun n => by
    simpa only [beta, StarAlgHom.comp_apply, ContinuousLinearMap.one_def,
      ContinuousLinearMap.comp_id] using s.left_eq n⟩

private theorem one_mem_rightSpace (s : Spatial ι) : 1 ∈ rightSpace s :=
  ⟨(generatedAlg s).one_mem, fun n => by
    simpa only [beta, StarAlgHom.comp_apply, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp] using s.right_eq n⟩

private theorem leftSpace_closed (s : Spatial ι) :
    IsClosed {w : s.K →WOT[ℂ] s.K | w.toCLM ∈ leftSpace s} := by
  have he : {w : s.K →WOT[ℂ] s.K | w.toCLM ∈ leftSpace s} =
      {w | w.toCLM ∈ generatedAlg s} ∩
      ⋂ n : N, {w | (ofCLM (sigmaN N n)).comp ((ofCLM s.S).comp w) =
        ((ofCLM s.S).comp w).comp (ofCLM (beta s n))} := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact and_congr_right fun _ => forall_congr' fun _ =>
      ContinuousLinearMapWOT.ofCLM_injective.eq_iff.symm
  rw [he]
  refine (generatedAlg_closed s).inter (isClosed_iInter fun n => isClosed_eq ?_ ?_)
  · exact (ContinuousLinearMapWOT.continuous_postcomp _).comp
      (ContinuousLinearMapWOT.continuous_postcomp _)
  · exact (ContinuousLinearMapWOT.continuous_precomp _).comp
      (ContinuousLinearMapWOT.continuous_postcomp _)

private theorem rightSpace_closed (s : Spatial ι) :
    IsClosed {w : s.K →WOT[ℂ] s.K | w.toCLM ∈ rightSpace s} := by
  have he : {w : s.K →WOT[ℂ] s.K | w.toCLM ∈ rightSpace s} =
      {w | w.toCLM ∈ generatedAlg s} ∩
      ⋂ n : N, {w | (ofCLM (beta s n)).comp (w.comp (ofCLM s.T)) =
        (w.comp (ofCLM s.T)).comp (ofCLM (sigmaN N n))} := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact and_congr_right fun _ => forall_congr' fun _ =>
      ContinuousLinearMapWOT.ofCLM_injective.eq_iff.symm
  rw [he]
  refine (generatedAlg_closed s).inter (isClosed_iInter fun n => isClosed_eq ?_ ?_)
  · exact (ContinuousLinearMapWOT.continuous_postcomp _).comp
      (ContinuousLinearMapWOT.continuous_precomp _)
  · exact (ContinuousLinearMapWOT.continuous_precomp _).comp
      (ContinuousLinearMapWOT.continuous_precomp _)

private def PreservesSides (s : Spatial ι) (c : s.K →L[ℂ] s.K) : Prop :=
  (∀ l ∈ leftSpace s, l * c ∈ leftSpace s) ∧
  (∀ r ∈ rightSpace s, c * r ∈ rightSpace s)

private theorem preserves_add (s : Spatial ι) {c d : s.K →L[ℂ] s.K}
    (hc : PreservesSides s c) (hd : PreservesSides s d) : PreservesSides s (c + d) :=
  ⟨fun l hl => mul_add l c d ▸ (leftSpace s).add_mem (hc.1 l hl) (hd.1 l hl),
    fun r hr => add_mul c d r ▸ (rightSpace s).add_mem (hc.2 r hr) (hd.2 r hr)⟩

private theorem preserves_mul (s : Spatial ι) {c d : s.K →L[ℂ] s.K}
    (hc : PreservesSides s c) (hd : PreservesSides s d) : PreservesSides s (c * d) :=
  ⟨fun l hl => mul_assoc l c d ▸ hd.1 (l * c) (hc.1 l hl),
    fun r hr => (mul_assoc c d r).symm ▸ hc.2 (d * r) (hd.2 r hr)⟩

private theorem preserves_smul (s : Spatial ι) (t : ℂ) {c : s.K →L[ℂ] s.K}
    (hc : PreservesSides s c) : PreservesSides s (t • c) :=
  ⟨fun l hl => (Algebra.mul_smul_comm t l c).symm ▸ (leftSpace s).smul_mem t (hc.1 l hl),
    fun r hr => (smul_mul_assoc t c r) ▸ (rightSpace s).smul_mem t (hc.2 r hr)⟩

private def multiplierAlg (s : Spatial ι) : StarSubalgebra ℂ (s.K →L[ℂ] s.K) where
  carrier := {c | c ∈ generatedAlg s ∧ PreservesSides s c ∧ PreservesSides s (star c)}
  one_mem' := by
    have h : PreservesSides s 1 := ⟨by simp, by simp⟩
    exact ⟨(generatedAlg s).one_mem, h, by simpa only [star_one] using h⟩
  zero_mem' := by
    have h : PreservesSides s 0 := ⟨by simp, by simp⟩
    exact ⟨(generatedAlg s).zero_mem, h, by simpa only [star_zero] using h⟩
  add_mem' := by
    rintro c d ⟨hc, hpc, hsc⟩ ⟨hd, hpd, hsd⟩
    exact ⟨(generatedAlg s).add_mem hc hd, preserves_add s hpc hpd,
      by simpa only [star_add] using preserves_add s hsc hsd⟩
  mul_mem' := by
    rintro c d ⟨hc, hpc, hsc⟩ ⟨hd, hpd, hsd⟩
    exact ⟨(generatedAlg s).mul_mem hc hd, preserves_mul s hpc hpd,
      by simpa only [star_mul] using preserves_mul s hsd hsc⟩
  algebraMap_mem' := by
    intro t
    have h : PreservesSides s (1 : s.K →L[ℂ] s.K) := ⟨by simp, by simp⟩
    exact ⟨(generatedAlg s).algebraMap_mem t,
      by simpa only [Algebra.algebraMap_eq_smul_one] using preserves_smul s t h,
      by simpa only [Algebra.algebraMap_eq_smul_one, star_smul, star_one] using
        preserves_smul s (star t) h⟩
  star_mem' := by
    rintro c ⟨hc, hpc, hsc⟩
    exact ⟨star_mem hc, hsc, by simpa only [star_star] using hpc⟩

private theorem multiplierAlg_closed (s : Spatial ι) :
    IsClosed {w : s.K →WOT[ℂ] s.K | w.toCLM ∈ multiplierAlg s} := by
  let P : Set (s.K →WOT[ℂ] s.K) := {w | PreservesSides s w.toCLM}
  have he : P =
      (⋂ l : leftSpace s, {w | (ofCLM l.val * w).toCLM ∈ leftSpace s}) ∩
      (⋂ r : rightSpace s, {w | (w * ofCLM r.val).toCLM ∈ rightSpace s}) := by
    ext w
    simp only [P, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact and_congr
      ⟨fun h l => h l.val l.property, fun h l hl => h ⟨l, hl⟩⟩
      ⟨fun h r => h r.val r.property, fun h r hr => h ⟨r, hr⟩⟩
  have hc : IsClosed P := by
    rw [he]
    refine IsClosed.inter (isClosed_iInter fun l => ?_) (isClosed_iInter fun r => ?_)
    · exact (leftSpace_closed s).preimage
        (f := fun w => ofCLM l.val * w) (continuous_const_mul _)
    · exact (rightSpace_closed s).preimage
        (f := fun w => w * ofCLM r.val) (continuous_mul_const _)
  exact (generatedAlg_closed s).inter (hc.inter (hc.preimage continuous_star))

private theorem preserves_central (s : Spatial ι) (z : N) (hz : IsCentral N z) :
    PreservesSides s (beta s z) := by
  have hcomm (n : N) : (beta s z).comp (beta s n) = (beta s n).comp (beta s z) := by
    change beta s z * beta s n = beta s n * beta s z
    simpa only [map_mul] using congrArg (beta s) (hz n)
  have hzD := phi_mem_generatedAlg s (ι z)
  constructor
  · rintro l ⟨hl, eql⟩
    refine ⟨(generatedAlg s).mul_mem hl hzD, fun n => ?_⟩
    change (sigmaN N n).comp (s.S.comp (l.comp (beta s z))) =
      (s.S.comp (l.comp (beta s z))).comp (beta s n)
    rw [← comp_assoc s.S l, ← comp_assoc, eql n, comp_assoc, ← hcomm n, ← comp_assoc]
  · rintro r ⟨hr, eqr⟩
    refine ⟨(generatedAlg s).mul_mem hzD hr, fun n => ?_⟩
    change (beta s n).comp (((beta s z).comp r).comp s.T) =
      (((beta s z).comp r).comp s.T).comp (sigmaN N n)
    rw [comp_assoc (beta s z) r, ← comp_assoc, ← hcomm n, comp_assoc, eqr n, comp_assoc]
    simp only [comp_assoc]

private theorem multiplierAlg_central (s : Spatial ι) (z : N) (hz : IsCentral N z) :
    beta s z ∈ multiplierAlg s := by
  have hstar : IsCentral N (star z) := fun n => by
    simpa only [star_mul, star_star] using (congrArg star (hz (star n))).symm
  exact ⟨phi_mem_generatedAlg s (ι z), preserves_central s z hz,
    by simpa only [map_star] using preserves_central s (star z) hstar⟩

private theorem orbit_generated_pos (s : Spatial ι) {a : s.K →L[ℂ] s.K}
    (ha : a ∈ generatedAlg s) (hp : 0 ≤ a) :
    closedRepresentedAveragingOrbit (beta s) (beta s) (ofCLM a) ⊆
      {d | d.toCLM ∈ generatedAlg s ∧ 0 ≤ d.toCLM} := by
  apply closure_minimal _
    ((generatedAlg_closed s).inter (OAI.Generator.weakOperator_nonneg_isClosed (H := s.K)))
  rintro _ ⟨n, m, _, rfl⟩
  change (∑ j, (beta s (m j)).comp (a.comp (beta s (m j)).adjoint)) ∈ generatedAlg s ∧
    0 ≤ ∑ j, (beta s (m j)).comp (a.comp (beta s (m j)).adjoint)
  have hm (j : Fin n) : beta s (m j) ∈ generatedAlg s :=
    phi_mem_generatedAlg s (ι (m j))
  constructor
  · apply sum_mem
    intro j _
    have hj : star (beta s (m j)) ∈ generatedAlg s := star_mem (hm j)
    exact (generatedAlg s).mul_mem (hm j)
      ((generatedAlg s).mul_mem ha hj)
  · apply Finset.sum_nonneg
    intro j _
    simpa only [ContinuousLinearMap.mul_def, comp_assoc, star_eq_adjoint] using
      star_right_conjugate_nonneg hp (beta s (m j))

private theorem precomp_average (s : Spatial ι) (U : HN N →L[ℂ] s.K)
    (hU : ∀ n : N, (beta s n).comp U = U.comp (sigmaN N n))
    {k : ℕ} (m : Fin k → N) (d : s.K →WOT[ℂ] s.K) :
    (weakRepresentedRightAverage (beta s) (beta s) m d).comp (ofCLM U) =
      weakRepresentedRightAverage (beta s) (sigmaN N) m (d.comp (ofCLM U)) := by
  apply ContinuousLinearMapWOT.toCLM_injective
  change (∑ j, (beta s (m j)).comp (d.toCLM.comp (beta s (m j)).adjoint)).comp U =
    ∑ j, (beta s (m j)).comp ((d.toCLM.comp U).comp (sigmaN N (m j)).adjoint)
  rw [ContinuousLinearMap.finsetSum_comp]
  apply Finset.sum_congr rfl
  intro j _
  have hj : (beta s (m j)).adjoint.comp U = U.comp (sigmaN N (m j)).adjoint := by
    simpa only [map_star, star_eq_adjoint] using hU (star (m j))
  simp only [comp_assoc, hj]

private theorem minimal_rightImage (s : Spatial ι) (U : HN N →L[ℂ] s.K)
    (hU : ∀ n : N, (beta s n).comp U = U.comp (sigmaN N n))
    {F : Set (s.K →WOT[ℂ] s.K)} (hFn : F.Nonempty) (hFc : IsCompact F)
    (hFv : Convex ℝ F) (hFi : RepresentedRightAverageInvariant (beta s) (beta s) F)
    (hFm : ∀ G : Set (s.K →WOT[ℂ] s.K), G ⊆ F → G.Nonempty → IsClosed G →
      Convex ℝ G → RepresentedRightAverageInvariant (beta s) (beta s) G → F ⊆ G) :
    IsMinimalRows (beta s) ((fun d : s.K →WOT[ℂ] s.K => d.comp (ofCLM U)) '' F) := by
  let f : (s.K →WOT[ℂ] s.K) →L[ℂ] (HN N →WOT[ℂ] s.K) :=
    ContinuousLinearMapWOT.precompCLM (ofCLM U)
  let fℝ := f.toLinearMap.restrictScalars ℝ
  change IsMinimalRows (beta s) (f '' F)
  have he {k : ℕ} (m : Fin k → N) (d : s.K →WOT[ℂ] s.K) :
      f (weakRepresentedRightAverage (beta s) (beta s) m d) =
        weakRepresentedRightAverage (beta s) (sigmaN N) m (f d) :=
    precomp_average s U hU m d
  refine ⟨hFn.image f, (hFc.image f.continuous).isClosed, hFv.linear_image fℝ, ?_, ?_⟩
  · rintro k m hm _ ⟨d, hd, rfl⟩
    exact ⟨_, hFi k m hm hd, he m d⟩
  · intro G hGF hGn hGc hGv hGi
    let P : Set (s.K →WOT[ℂ] s.K) := F ∩ f ⁻¹' G
    have hPn : P.Nonempty := by
      obtain ⟨W, hW⟩ := hGn
      obtain ⟨d, hd, rfl⟩ := hGF hW
      exact ⟨d, hd, hW⟩
    have hPi : RepresentedRightAverageInvariant (beta s) (beta s) P := by
      rintro k m hm d ⟨hdF, hdG⟩
      refine ⟨hFi k m hm hdF, ?_⟩
      change f (weakRepresentedRightAverage (beta s) (beta s) m d) ∈ G
      rw [he]
      exact hGi k m hm hdG
    have hFP := hFm P Set.inter_subset_left hPn (hFc.isClosed.inter (hGc.preimage f.continuous))
      (hFv.inter (hGv.linear_preimage fℝ)) hPi
    rintro _ ⟨d, hd, rfl⟩
    exact (hFP hd).2

private theorem separated_intertwining (s : Spatial ι)
    {F : Set (HN N →WOT[ℂ] s.K)} (hF : IsMinimalRows (beta s) F)
    {W : HN N →WOT[ℂ] s.K} (hW : W ∈ F) (B : A → (s.K →L[ℂ] HN N))
    (hsep : ∀ ξ : s.K, (∀ x : A, B x ξ = 0) → ξ = 0)
    (hr : ∀ (x : A) (n : N), (B x).comp ((beta s n).comp W.toCLM) ∈ Set.range (sigmaN N)) :
    ∀ n : N, (beta s n).comp W.toCLM = W.toCLM.comp (sigmaN N n) := by
  intro n
  ext ξ
  apply sub_eq_zero.mp
  apply hsep
  intro x
  have h := congrArg (fun V : HN N →L[ℂ] HN N => V ξ)
    (tested_intertwining (beta s) hF hW (B x) (hr x) n)
  simpa only [map_sub, ContinuousLinearMap.comp_apply, sub_eq_zero] using h

private theorem average_pos_mem (s : Spatial ι) {a : s.K →L[ℂ] s.K}
    (ha : a ∈ generated s.φ) (hp : 0 ≤ a) :
    ∃ b ∈ multiplierAlg s, 0 ≤ b ∧
      ofCLM b ∈ closedRepresentedAveragingOrbit (beta s) (beta s) (ofCLM a) := by
  have haD : a ∈ generatedAlg s := by
    change a ∈ (generatedAlg s : Set (s.K →L[ℂ] s.K))
    rw [generatedAlg_carrier]
    exact ha
  obtain ⟨F, hForbit, hFn, hFclosed, hFconv, hFinv, hFmin⟩ :=
    exists_minimal_represented_averages (beta s) (beta s) (ofCLM a)
  have hFcomp : IsCompact F :=
    (closedRepresentedAveragingOrbit_isCompact _ _ _).of_isClosed_subset hFclosed hForbit
  obtain ⟨d, hd⟩ := hFn
  let b := d.toCLM
  obtain ⟨hbD, hbpos⟩ := orbit_generated_pos s haD hp (hForbit hd)
  have hbstar : star b = b := hbpos.isSelfAdjoint.star_eq
  have hbadj : b.adjoint = b := hbstar
  have htest {U : HN N →L[ℂ] s.K}
      (hU : ∀ n : N, (beta s n).comp U = U.comp (sigmaN N n))
      (B : A → (s.K →L[ℂ] HN N))
      (hsep : ∀ ξ : s.K, (∀ x : A, B x ξ = 0) → ξ = 0)
      (hr : ∀ (x : A) (n : N), (B x).comp ((beta s n).comp (b.comp U)) ∈
        Set.range (sigmaN N)) :
      ∀ n : N, (beta s n).comp (b.comp U) = (b.comp U).comp (sigmaN N n) :=
    separated_intertwining s (minimal_rightImage s U hU ⟨d, hd⟩ hFcomp hFconv hFinv hFmin)
      ⟨d, hd, rfl⟩ B hsep hr
  have hD (x : A) (n : N) {r : s.K →L[ℂ] s.K} (hr : r ∈ generatedAlg s) :
      s.φ x * (beta s n * (b * r)) ∈ generated s.φ := by
    rw [← generatedAlg_carrier]
    exact (generatedAlg s).mul_mem (phi_mem_generatedAlg s x)
      ((generatedAlg s).mul_mem (phi_mem_generatedAlg s (ι n))
        ((generatedAlg s).mul_mem hbD hr))
  have hpres : PreservesSides s b := by
    constructor
    · rintro l ⟨hl, eql⟩
      let U := (star l).comp s.S.adjoint
      have hU (n : N) : (beta s n).comp U = U.comp (sigmaN N n) := by
        have h := congrArg (fun V : s.K →L[ℂ] HN N => V.adjoint) (eql (star n))
        simpa only [U, map_star, star_eq_adjoint, adjoint_comp,
          ContinuousLinearMap.adjoint_adjoint, comp_assoc] using h.symm
      have htestL := htest hU (fun x => s.T.adjoint.comp (s.φ x)) s.sep_right (by
        intro x n
        let p := s.φ x * (beta s n * (b * star l))
        have hpD : p ∈ generated s.φ := hD x n (star_mem hl)
        have h := s.range_eq p hpD
        rw [s.hermitian p hpD] at h
        simpa only [U, p, ContinuousLinearMap.mul_def, comp_assoc] using h)
      refine ⟨(generatedAlg s).mul_mem hl hbD, fun n => ?_⟩
      have h := congrArg (fun V : HN N →L[ℂ] s.K => V.adjoint) (htestL (star n))
      simpa only [U, map_star, star_eq_adjoint, adjoint_comp,
        ContinuousLinearMap.adjoint_adjoint, hbadj, comp_assoc,
        ContinuousLinearMap.mul_def] using h.symm
    · rintro r ⟨hr, eqr⟩
      refine ⟨(generatedAlg s).mul_mem hbD hr, ?_⟩
      have htestR := htest eqr (fun x => s.S.comp (s.φ x)) s.sep_left (by
        intro x n
        simpa only [ContinuousLinearMap.mul_def, comp_assoc] using
          s.range_eq _ (hD x n hr))
      simpa only [ContinuousLinearMap.mul_def, comp_assoc] using htestR
  exact ⟨b, ⟨hbD, hpres, hbstar.symm ▸ hpres⟩, hbpos, hForbit hd⟩

theorem exists_core {ι : N →⋆ₐ[ℂ] A} (s : Spatial ι) : Nonempty (Core s) := by
  refine ⟨{ alg := multiplierAlg s
            in_generated := ?_
            wot_closed := multiplierAlg_closed s
            central_mem := multiplierAlg_central s
            left_eq := ?_
            right_eq := ?_
            average_pos := fun _ ha hp => average_pos_mem s ha hp }⟩
  · rintro c ⟨hc, _, _⟩
    rw [← generatedAlg_carrier]
    exact hc
  · rintro c ⟨_, hc, _⟩
    have h : (1 : s.K →L[ℂ] s.K) * c ∈ leftSpace s :=
      hc.1 _ (one_mem_leftSpace s)
    rw [one_mul] at h
    exact h.2
  · rintro c ⟨_, hc, _⟩
    have h : c * (1 : s.K →L[ℂ] s.K) ∈ rightSpace s :=
      hc.2 _ (one_mem_rightSpace s)
    rw [mul_one] at h
    exact h.2

end

end BoundedProjection.CS95
