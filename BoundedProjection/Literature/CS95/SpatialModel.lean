import BoundedProjection.Literature.CS95.RelativeAverages
import OAI.Analysis.BoundedHochschild.CompletelyBoundedFactorization
import OAI.Analysis.BoundedHochschild.NormalFactorCandidates
import OAI.Analysis.BoundedHochschild.NormalGNSMatrices
import OAI.Analysis.Commutator.KaplanskyStarHomNet
import OAI.Analysis.Commutator.ReducingRepresentation
import OAI.Analysis.Commutator.OperatorAmplification
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# A spatial model of a completely bounded left inverse

A Hermitian factorization `S φ(·) T` of a bimodular left inverse, with intertwining factors and
values in the represented algebra on the whole bicommutant of `φ(A)`.
-/

namespace BoundedProjection.CS95

open OAI.BoundedHochschild.KadisonRingrose
open scoped Topology ComplexOrder InnerProductSpace CStarAlgebra BigOperators

noncomputable section

universe u v w

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

variable {N : Type u} {A : Type v} [CStarAlgebra N] [WStarAlgebra N] [CStarAlgebra A]

def generated {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (φ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) : Set (K →L[ℂ] K) :=
  Set.centralizer (Set.centralizer (Set.range φ))

structure Spatial (ι : N →⋆ₐ[ℂ] A) where
  K : Type (max u v)
  [normed : NormedAddCommGroup K]
  [innerSpace : InnerProductSpace ℂ K]
  [complete : CompleteSpace K]
  φ : A →⋆ₐ[ℂ] (K →L[ℂ] K)
  S : K →L[ℂ] HN N
  T : HN N →L[ℂ] K
  unit_eq : S.comp T = 1
  left_eq : ∀ n : N, (sigmaN N n).comp S = S.comp (φ (ι n))
  right_eq : ∀ n : N, (φ (ι n)).comp T = T.comp (sigmaN N n)
  range_eq : ∀ d ∈ generated φ, S.comp (d.comp T) ∈ Set.range (sigmaN N)
  hermitian : ∀ d ∈ generated φ, S.comp (d.comp T) = T.adjoint.comp (d.comp S.adjoint)
  sep_left : ∀ ξ : K, (∀ a : A, S (φ a ξ) = 0) → ξ = 0
  sep_right : ∀ ξ : K, (∀ a : A, T.adjoint (φ a ξ) = 0) → ξ = 0

attribute [instance] Spatial.normed Spatial.innerSpace Spatial.complete

open ContinuousLinearMap

section Reduction

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private def cyclic (φ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (L : H →L[ℂ] K) : Submodule ℂ K :=
  (Submodule.span ℂ {x | ∃ a : A, ∃ y : H, φ a (L y) = x}).topologicalClosure

private instance cyclicComplete (φ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (L : H →L[ℂ] K) :
    CompleteSpace (cyclic φ L) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

omit [CompleteSpace H] in
private theorem cyclic_mem (φ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (L : H →L[ℂ] K)
    (a : A) (y : H) : φ a (L y) ∈ cyclic φ L :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a, y, rfl⟩)

omit [CompleteSpace H] in
private theorem cyclic_mem_factor (φ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (L : H →L[ℂ] K)
    (y : H) : L y ∈ cyclic φ L := by
  simpa using cyclic_mem φ L 1 y

omit [CompleteSpace H] in
private theorem cyclic_invariant (φ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (L : H →L[ℂ] K)
    (a : A) (x : K) (hx : x ∈ cyclic φ L) : φ a x ∈ cyclic φ L := by
  apply closure_minimal _ ((Submodule.isClosed_topologicalClosure _).preimage (φ a).continuous) hx
  change _ ≤ (cyclic φ L).comap (φ a).toLinearMap
  apply Submodule.span_le.mpr
  rintro _ ⟨b, y, rfl⟩
  change φ a (φ b (L y)) ∈ cyclic φ L
  simpa only [map_mul, mul_apply_eq_comp] using cyclic_mem φ L (a * b) y

private abbrev cyclicRep (φ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (L : H →L[ℂ] K) :=
  OAI.Kadison.ReducingRepresentation.restrict φ (cyclic φ L) (cyclic_invariant φ L)

omit [CompleteSpace H] in
private theorem cyclic_proj_apply (φ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (L : H →L[ℂ] K)
    (a : A) (x : K) :
    (cyclic φ L).orthogonalProjectionOnto (φ a x) =
      cyclicRep φ L a ((cyclic φ L).orthogonalProjectionOnto x) := by
  apply Subtype.ext
  have h := OAI.Kadison.projection_commutes_of_invariant (cyclic φ L) (φ a)
    (cyclic_invariant φ L a) (by rw [← map_star]; exact cyclic_invariant φ L (star a))
  exact DFunLike.congr_fun h x

private theorem cyclic_reduce_value (φ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (X L T : H →L[ℂ] K)
    (hX : (∀ y, L y ∈ cyclic φ X) ∨ (∀ y, T y ∈ cyclic φ X)) (a : A) :
    ((cyclic φ X).orthogonalProjectionOnto.comp L).adjoint.comp
      ((cyclicRep φ X a).comp ((cyclic φ X).orthogonalProjectionOnto.comp T)) =
        L.adjoint.comp ((φ a).comp T) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  simp only [comp_apply, adjoint_inner_right, ← cyclic_proj_apply]
  rcases hX with hL | hT
  · have h : (cyclic φ X).orthogonalProjectionOnto (L y) = ⟨L y, hL y⟩ :=
      (cyclic φ X).orthogonalProjectionOnto_mem_subspace_eq_self ⟨L y, hL y⟩
    rw [h]
    exact (cyclic φ X).inner_orthogonalProjectionOnto_eq_of_mem_left
      ⟨L y, hL y⟩ (φ a (T x))
  · have hmem := cyclic_invariant φ X a (T x) (hT x)
    have h : (cyclic φ X).orthogonalProjectionOnto (φ a (T x)) = ⟨_, hmem⟩ :=
      (cyclic φ X).orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hmem⟩
    rw [h]
    exact (cyclic φ X).inner_orthogonalProjectionOnto_eq_of_mem_right
      ⟨_, hmem⟩ (L y)

omit [CompleteSpace H] in
private theorem cyclic_reduce_intertwining (ι : N →⋆ₐ[ℂ] A)
    (φ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (X : H →L[ℂ] K) (T : HN N →L[ℂ] K)
    (hT : ∀ n, (φ (ι n)).comp T = T.comp (sigmaN N n)) (n : N) :
    (cyclicRep φ X (ι n)).comp ((cyclic φ X).orthogonalProjectionOnto.comp T) =
      ((cyclic φ X).orthogonalProjectionOnto.comp T).comp (sigmaN N n) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [comp_apply, ← cyclic_proj_apply]
  exact congrArg (cyclic φ X).orthogonalProjectionOnto (DFunLike.congr_fun (hT n) x)

private theorem cyclic_reduce_separating (φ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (X L : H →L[ℂ] K) (x : cyclic φ X)
    (hx : ∀ a, ((cyclic φ X).orthogonalProjectionOnto.comp L).adjoint
      (cyclicRep φ X a x) = 0) :
    ∀ a, L.adjoint (φ a (x : K)) = 0 := by
  simpa only [adjoint_comp, Submodule.adjoint_orthogonalProjectionOnto, comp_apply,
    OAI.Kadison.ReducingRepresentation.restrict_apply, Submodule.subtypeL_apply] using hx

private theorem cyclic_separating (φ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (L : H →L[ℂ] K)
    (x : cyclic φ L)
    (hx : ∀ a, ((cyclic φ L).orthogonalProjectionOnto.comp L).adjoint
      (cyclicRep φ L a x) = 0) : x = 0 := by
  have h := cyclic_reduce_separating φ L L x hx
  let f := innerSL ℂ (x : K)
  have hker : (x : K) ∈ f.ker := by
    apply closure_minimal _ f.isClosed_ker x.property
    apply Submodule.span_le.mpr
    rintro _ ⟨a, y, rfl⟩
    change inner ℂ (x : K) (φ a (L y)) = 0
    rw [← adjoint_inner_left, ← star_eq_adjoint, ← map_star, ← adjoint_inner_left, h,
      inner_zero_left]
  apply Subtype.ext
  exact inner_self_eq_zero.mp hker

private theorem adjoint_intertwining (ι : N →⋆ₐ[ℂ] A)
    (φ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (L : HN N →L[ℂ] K)
    (hL : ∀ n, (φ (ι n)).comp L = L.comp (sigmaN N n)) (n : N) :
    (sigmaN N n).comp L.adjoint = L.adjoint.comp (φ (ι n)) := by
  simpa only [adjoint_comp, map_star, star_eq_adjoint, adjoint_adjoint] using
    (congrArg adjoint (hL (star n))).symm

end Reduction

section Average

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private theorem exists_right_average (ι : N →⋆ₐ[ℂ] A)
    (φ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (L T : HN N →L[ℂ] K)
    (hr : ∀ a, L.adjoint.comp ((φ a).comp T) ∈ Set.range (sigmaN N))
    (hf : ∀ n : N, L.adjoint.comp ((φ (ι n)).comp T) = sigmaN N n)
    (hs : ∀ x : K, (∀ a : A, L.adjoint (φ a x) = 0) → x = 0) :
    ∃ W : HN N →L[ℂ] K,
      (∀ a, L.adjoint.comp ((φ a).comp W) ∈ Set.range (sigmaN N)) ∧
      (∀ n : N, L.adjoint.comp ((φ (ι n)).comp W) = sigmaN N n) ∧
      (∀ n : N, (φ (ι n)).comp W = W.comp (sigmaN N n)) := by
  classical
  let σ := sigmaN N
  let β := φ.comp ι
  let orbit := representedAveragingOrbit β σ (ContinuousLinearMapWOT.ofCLM T)
  obtain ⟨F, hFsub, hF⟩ :=
    exists_minimal_represented_averages β σ (ContinuousLinearMapWOT.ofCLM T)
  have hFm : IsMinimalRows β F := hF
  obtain ⟨W, hW⟩ := hFm.1
  choose t ht using hr
  have htfix (n : N) : t (ι n) = n :=
    normalGNSRepresentation_injective (predualEquiv N) ((ht (ι n)).trans (hf n))
  have hrow {k : ℕ} (m : Fin k → N) (a : A) :
      L.adjoint.comp ((φ a).comp (representedRightAverage β σ m T)) =
        σ (∑ j, t (a * ι (m j)) * star (m j)) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [comp_apply, representedRightAverage, operatorRowAverage_apply, map_sum, map_mul,
      sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [← star_eq_adjoint, ← map_star]
    have h := DFunLike.congr_fun (ht (a * ι (m j))) (σ (star (m j)) x)
    simpa only [β, σ, StarAlgHom.comp_apply, map_mul, mul_apply_eq_comp, comp_apply] using h.symm
  have hrow_fix {k : ℕ} (m : Fin k → N) (hm : ∑ j, m j * star (m j) = 1) (n : N) :
      L.adjoint.comp ((φ (ι n)).comp (representedRightAverage β σ m T)) = σ n := by
    rw [hrow]
    simp only [← map_mul ι, htfix, mul_assoc, ← Finset.mul_sum, hm, mul_one]
  have hRange (a : A) : L.adjoint.comp ((φ a).comp W.toCLM) ∈ Set.range σ := by
    let R := ‖L.adjoint‖ * (‖φ a‖ * ‖T‖)
    have hc : IsClosed (weakFactorValue φ L a ⁻¹' representationWeakBall σ R) :=
      (normalGNS_representation_ball_closed (predualEquiv N) R).preimage
        (weakFactorValue_continuous φ L a)
    have hsub : orbit ⊆ weakFactorValue φ L a ⁻¹' representationWeakBall σ R := by
      rintro _ ⟨k, m, hm, rfl⟩
      refine ⟨∑ j, t (a * ι (m j)) * star (m j), ?_,
        congrArg ContinuousLinearMapWOT.ofCLM (hrow m a).symm⟩
      rw [← normalGNSRepresentation_norm (predualEquiv N), ← hrow]
      exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
        ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
          (representedRightAverage_norm_le β σ m hm T) (norm_nonneg _))) (norm_nonneg _))
    obtain ⟨n, _, hn⟩ := closure_minimal hsub hc (hFsub hW)
    exact ⟨n, congrArg ContinuousLinearMapWOT.toCLM hn⟩
  have hIntertwines (n : N) : (φ (ι n)).comp W.toCLM = W.toCLM.comp (σ n) := by
    apply ContinuousLinearMap.ext
    intro x
    apply sub_eq_zero.mp
    apply hs
    intro a
    have h := tested_intertwining β hFm hW (L.adjoint.comp (φ a))
      (fun d => by
        have hd := hRange (a * ι d)
        rw [map_mul] at hd
        change L.adjoint.comp (((φ a).comp (φ (ι d))).comp W.toCLM) ∈ Set.range σ at hd
        simpa only [β, StarAlgHom.comp_apply, comp_assoc] using hd) n
    simpa only [β, StarAlgHom.comp_apply, map_sub, comp_apply] using
      sub_eq_zero.mpr (DFunLike.congr_fun h x)
  have hInvariant : RepresentedRightAverageInvariant β σ {W} := by
    intro k m hm U hU
    have hUW := Set.mem_singleton_iff.mp hU
    subst U
    apply Set.mem_singleton_iff.mpr
    apply ContinuousLinearMapWOT.ext
    intro x
    change representedRightAverage β σ m W.toCLM x = W.toCLM x
    simp only [representedRightAverage, operatorRowAverage_apply, ← star_eq_adjoint, ← map_star]
    calc
      _ = ∑ j, W.toCLM (σ (m j * star (m j)) x) := by
        apply Finset.sum_congr rfl
        intro j _
        simpa only [β, StarAlgHom.comp_apply, comp_apply, map_mul, mul_apply_eq_comp] using
          DFunLike.congr_fun (hIntertwines (m j)) (σ (star (m j)) x)
      _ = W.toCLM (σ (∑ j, m j * star (m j)) x) := by simp only [map_sum, sum_apply]
      _ = W.toCLM x := by rw [hm, map_one, one_apply_eq_self]
  have hSingleton : F = {W} := by
    have hsub : {W} ⊆ F := Set.singleton_subset_iff.mpr hW
    exact (hFm.2.2.2.2 _ hsub ⟨W, rfl⟩ isClosed_singleton (convex_singleton W) hInvariant).antisymm
      hsub
  have hOrbit : {W} ⊆ closedRepresentedAveragingOrbit β σ (ContinuousLinearMapWOT.ofCLM T) :=
    hSingleton ▸ hFsub
  have hFix (n : N) : L.adjoint.comp ((φ (ι n)).comp W.toCLM) = σ n := by
    have hc : IsClosed (weakFactorValue φ L (ι n) ⁻¹'
        {ContinuousLinearMapWOT.ofCLM (σ n)}) :=
      isClosed_singleton.preimage (weakFactorValue_continuous φ L (ι n))
    have hsub : orbit ⊆ weakFactorValue φ L (ι n) ⁻¹'
        {ContinuousLinearMapWOT.ofCLM (σ n)} := by
      rintro _ ⟨k, m, hm, rfl⟩
      exact congrArg ContinuousLinearMapWOT.ofCLM (hrow_fix m hm n)
    have he := closure_minimal hsub hc (hOrbit (Set.mem_singleton W))
    exact congrArg ContinuousLinearMapWOT.toCLM (Set.mem_singleton_iff.mp he)
  exact ⟨W.toCLM, hRange, hFix, hIntertwines⟩

end Average

section Symmetrize

open OAI.Kadison.OperatorAmplification

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private def twoColumn (L T : H →L[ℂ] K) : H →L[ℂ] SumSpace (H := K) (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => K)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![L, T])

omit [CompleteSpace H] [CompleteSpace K] in
private theorem twoColumn_apply (L T : H →L[ℂ] K) (x : H) (j : Fin 2) :
    twoColumn L T x j = (![L, T] : Fin 2 → H →L[ℂ] K) j x := by
  simp [twoColumn]

private theorem twoColumn_value (L T V W : H →L[ℂ] K) (d : K →L[ℂ] K) :
    (twoColumn L T).adjoint.comp ((diagonal (H := K) (Fin 2) d).comp (twoColumn V W)) =
      L.adjoint.comp (d.comp V) + T.adjoint.comp (d.comp W) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [add_apply, inner_add_right]
  simp [PiLp.inner_apply, Fin.sum_univ_two, twoColumn_apply, adjoint_inner_right]

private theorem twoColumn_intertwines (ι : N →⋆ₐ[ℂ] A)
    (φ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (L T : HN N →L[ℂ] K)
    (hL : ∀ n, (φ (ι n)).comp L = L.comp (sigmaN N n))
    (hT : ∀ n, (φ (ι n)).comp T = T.comp (sigmaN N n)) (n : N) :
    (diagonal (H := K) (Fin 2) (φ (ι n))).comp (twoColumn L T) =
      (twoColumn L T).comp (sigmaN N n) := by
  ext x j
  fin_cases j
  · simpa [twoColumn_apply] using DFunLike.congr_fun (hL n) x
  · simpa [twoColumn_apply] using DFunLike.congr_fun (hT n) x

private theorem adjoint_sandwich (φ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (L T : H →L[ℂ] K) (a : A) :
    (L.adjoint.comp ((φ (star a)).comp T)).adjoint = T.adjoint.comp ((φ a).comp L) := by
  simp only [adjoint_comp, adjoint_adjoint, comp_assoc, map_star, star_eq_adjoint]

end Symmetrize

section Bicommutant

open Filter OAI.Kadison.Kaplansky

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private def generatedAlgebra (φ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    StarSubalgebra ℂ (K →L[ℂ] K) :=
  StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ (Set.range φ) : Set (K →L[ℂ] K))

private theorem coe_generatedAlgebra (φ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    (generatedAlgebra φ : Set (K →L[ℂ] K)) = generated φ := by
  have h : star (Set.range φ) = Set.range φ := StarMemClass.star_coe_eq φ.range
  rw [generatedAlgebra, StarSubalgebra.coe_centralizer_centralizer, h, Set.union_self, generated]

private theorem bounded_selfAdjoint_approx (φ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (d : K →L[ℂ] K) (hd : d ∈ generatedAlgebra φ) (hs : IsSelfAdjoint d) :
    ∃ f : Finset K × ℕ → A, (∀ j, ‖f j‖ ≤ max ‖d‖ 1) ∧
      ∀ x, Tendsto (fun j => φ (f j) x) atTop (𝓝 (d x)) := by
  classical
  let c := max ‖d‖ 1
  have hc : 0 < c := zero_lt_one.trans_le (le_max_right _ _)
  let b := (c : ℂ)⁻¹ • d
  have hb : b ∈ generated φ := by
    rw [← coe_generatedAlgebra]
    exact (generatedAlgebra φ).smul_mem hd _
  have hbs : IsSelfAdjoint b := by
    change star ((c : ℂ)⁻¹ • d) = _
    rw [star_smul, hs.star_eq]
    simp [b]
  have hbn : ‖b‖ ≤ 1 := by
    change ‖(c : ℂ)⁻¹ • d‖ ≤ 1
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le, ← div_eq_inv_mul]
    exact (div_le_one hc).mpr (le_max_left _ _)
  let f := starHomNet φ b hb hbs hbn
  refine ⟨fun j => (c : ℂ) • f j, ?_, ?_⟩
  · intro j
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    exact (mul_le_mul_of_nonneg_left (starHomNet_spec φ b hb hbs hbn j).1 hc.le).trans_eq
      (mul_one c)
  · intro x
    have hcz : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have he : (c : ℂ) • b x = d x := by simp [b, smul_smul, hcz]
    simpa only [f, map_smul, smul_apply, he] using
      (starHomNet_tendsto φ b hb hbs hbn x).const_smul (c : ℂ)

private theorem bounded_generated_approx (φ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (d : K →L[ℂ] K) (hd : d ∈ generated φ) :
    ∃ (D : ℝ) (f : Finset K × ℕ → A), (∀ j, ‖f j‖ ≤ D) ∧
      ∀ x, Tendsto (fun j => φ (f j) x) atTop (𝓝 (d x)) := by
  classical
  let B := generatedAlgebra φ
  let b : B := ⟨d, by
    change d ∈ (generatedAlgebra φ : Set _)
    rwa [coe_generatedAlgebra]⟩
  let r : selfAdjoint B := realPart b
  let s : selfAdjoint B := imaginaryPart b
  have hr : IsSelfAdjoint ((r : B) : K →L[ℂ] K) := r.property.map B.subtype
  have hs : IsSelfAdjoint ((s : B) : K →L[ℂ] K) := s.property.map B.subtype
  have hd' : ((r : B) : K →L[ℂ] K) + Complex.I • ((s : B) : K →L[ℂ] K) = d :=
    congrArg ((↑) : B → (K →L[ℂ] K)) (realPart_add_I_smul_imaginaryPart b)
  obtain ⟨f, hfn, hf⟩ := bounded_selfAdjoint_approx φ _ (r : B).property hr
  obtain ⟨g, hgn, hg⟩ := bounded_selfAdjoint_approx φ _ (s : B).property hs
  let D : ℝ := max ‖((r : B) : K →L[ℂ] K)‖ 1 + max ‖((s : B) : K →L[ℂ] K)‖ 1
  refine ⟨D, fun j => f j + Complex.I • g j, fun j => ?_, fun x => ?_⟩
  · exact (norm_add_le _ _).trans (add_le_add (hfn j)
      (by simpa only [norm_smul, Complex.norm_I, one_mul] using hgn j))
  · rw [← hd']
    simpa only [map_add, map_smul, add_apply, smul_apply] using
      (hf x).add ((hg x).const_smul Complex.I)

private theorem sandwich_tendsto (φ : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    {f : Finset K × ℕ → A} {d : K →L[ℂ] K}
    (h : ∀ x, Tendsto (fun j => φ (f j) x) atTop (𝓝 (d x)))
    (S : K →L[ℂ] HN N) (T : HN N →L[ℂ] K) :
    Tendsto (fun j => ContinuousLinearMapWOT.ofCLM (S.comp ((φ (f j)).comp T))) atTop
      (𝓝 (ContinuousLinearMapWOT.ofCLM (S.comp (d.comp T)))) := by
  apply ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.mpr
  intro x y
  exact (((innerSL ℂ y).comp S).continuous.tendsto _).comp (h (T x))

private theorem extend_sandwich (φ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (L T : HN N →L[ℂ] K)
    (hr : ∀ a, L.adjoint.comp ((φ a).comp T) ∈ Set.range (sigmaN N))
    (hh : ∀ a, L.adjoint.comp ((φ a).comp T) = T.adjoint.comp ((φ a).comp L))
    (d : K →L[ℂ] K) (hd : d ∈ generated φ) :
    L.adjoint.comp (d.comp T) ∈ Set.range (sigmaN N) ∧
      L.adjoint.comp (d.comp T) = T.adjoint.comp (d.comp L) := by
  classical
  obtain ⟨D, f, hfn, hf⟩ := bounded_generated_approx φ d hd
  have hl := sandwich_tendsto φ hf L.adjoint T
  have ht := sandwich_tendsto φ hf T.adjoint L
  constructor
  · let R := ‖L.adjoint‖ * (D * ‖T‖)
    have hmem (j) : ContinuousLinearMapWOT.ofCLM (L.adjoint.comp ((φ (f j)).comp T)) ∈
        representationWeakBall (sigmaN N) R := by
      obtain ⟨n, hn⟩ := hr (f j)
      refine ⟨n, ?_, congrArg ContinuousLinearMapWOT.ofCLM hn⟩
      rw [← normalGNSRepresentation_norm (predualEquiv N), show
        normalGNSRepresentation (predualEquiv N) n = _ from hn]
      exact (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
        ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
          ((NonUnitalStarAlgHom.norm_apply_le φ (f j)).trans (hfn j)) (norm_nonneg _)))
        (norm_nonneg _))
    have hc := normalGNS_representation_ball_closed (predualEquiv N) R
    obtain ⟨n, _, hn⟩ := hc.mem_of_tendsto hl (Eventually.of_forall hmem)
    exact ⟨n, congrArg ContinuousLinearMapWOT.toCLM hn⟩
  · exact congrArg ContinuousLinearMapWOT.toCLM
      (tendsto_nhds_unique hl (ht.congr fun j => congrArg ContinuousLinearMapWOT.ofCLM
        (hh (f j)).symm))

end Bicommutant

private structure BimoduleFactors (ι : N →⋆ₐ[ℂ] A) where
  K : Type (max u v)
  [normed : NormedAddCommGroup K]
  [innerSpace : InnerProductSpace ℂ K]
  [complete : CompleteSpace K]
  φ : A →⋆ₐ[ℂ] (K →L[ℂ] K)
  L : HN N →L[ℂ] K
  T : HN N →L[ℂ] K
  left_intertwines : ∀ n : N, (φ (ι n)).comp L = L.comp (sigmaN N n)
  right_intertwines : ∀ n : N, (φ (ι n)).comp T = T.comp (sigmaN N n)
  range_eq : ∀ a, L.adjoint.comp ((φ a).comp T) ∈ Set.range (sigmaN N)
  fixes : ∀ n : N, L.adjoint.comp ((φ (ι n)).comp T) = sigmaN N n

attribute [instance] BimoduleFactors.normed BimoduleFactors.innerSpace BimoduleFactors.complete

set_option maxHeartbeats 1000000 in
private theorem exists_bimoduleFactors (ι : N →⋆ₐ[ℂ] A)
    {K : Type (max u v)} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (φ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (L T : HN N →L[ℂ] K)
    (hr : ∀ a, L.adjoint.comp ((φ a).comp T) ∈ Set.range (sigmaN N))
    (hf : ∀ n : N, L.adjoint.comp ((φ (ι n)).comp T) = sigmaN N n) :
    Nonempty (BimoduleFactors ι) := by
  classical
  let φ₁ := cyclicRep φ L
  let L₁ := (cyclic φ L).orthogonalProjectionOnto.comp L
  let T₁ := (cyclic φ L).orthogonalProjectionOnto.comp T
  have hv₁ (a : A) : L₁.adjoint.comp ((φ₁ a).comp T₁) = L.adjoint.comp ((φ a).comp T) :=
    cyclic_reduce_value φ L L T (.inl (cyclic_mem_factor φ L)) a
  obtain ⟨W, hWr, hWf, hWi⟩ := exists_right_average ι φ₁ L₁ T₁
    (fun a => hv₁ a ▸ hr a) (fun n => (hv₁ (ι n)).trans (hf n))
    (cyclic_separating φ L)
  let φ₂ := cyclicRep φ₁ W
  let L₂ := (cyclic φ₁ W).orthogonalProjectionOnto.comp L₁
  let W₂ := (cyclic φ₁ W).orthogonalProjectionOnto.comp W
  have hv₂ (a : A) : L₂.adjoint.comp ((φ₂ a).comp W₂) = L₁.adjoint.comp ((φ₁ a).comp W) :=
    cyclic_reduce_value φ₁ W L₁ W (.inr (cyclic_mem_factor φ₁ W)) a
  have hW₂i := cyclic_reduce_intertwining ι φ₁ W W hWi
  obtain ⟨V, hVr, hVf, hVi⟩ := exists_right_average ι φ₂ W₂ L₂ (fun a => by
    obtain ⟨n, hn⟩ := hWr (star a)
    refine ⟨star n, ?_⟩
    have he := congrArg adjoint (hn.trans (hv₂ (star a)).symm)
    simpa only [map_star, star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_assoc]
      using he) (fun n => by
    have he := congrArg adjoint ((hv₂ (ι (star n))).trans (hWf (star n)))
    simpa only [map_star, star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_assoc] using he)
    (cyclic_separating φ₁ W)
  have hVWr (a : A) : V.adjoint.comp ((φ₂ a).comp W₂) ∈ Set.range (sigmaN N) := by
    obtain ⟨n, hn⟩ := hVr (star a)
    exact ⟨star n, by rw [map_star, star_eq_adjoint, hn, adjoint_sandwich]⟩
  refine ⟨{
    K := cyclic φ₁ W
    φ := φ₂
    L := V
    T := W₂
    left_intertwines := hVi
    right_intertwines := hW₂i
    range_eq := hVWr
    fixes := fun n => ?_ }⟩
  have he := congrArg adjoint (hVf (star n))
  simpa only [map_star, star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_assoc] using he

open OAI.Kadison.OperatorAmplification in
private theorem exists_hermitianFactors {ι : N →⋆ₐ[ℂ] A} (F : BimoduleFactors ι) :
    ∃ G : BimoduleFactors ι, ∀ a,
      G.L.adjoint.comp ((G.φ a).comp G.T) = G.T.adjoint.comp ((G.φ a).comp G.L) := by
  let ψ := (diagonal (H := F.K) (Fin 2)).comp F.φ
  let L := (1 / 2 : ℂ) • twoColumn F.L F.T
  let T := twoColumn F.T F.L
  have hLi (n : N) : (ψ (ι n)).comp L = L.comp (sigmaN N n) := by
    simp only [ψ, L, StarAlgHom.comp_apply, comp_smul, smul_comp,
      twoColumn_intertwines ι F.φ F.L F.T F.left_intertwines F.right_intertwines n]
  have hTi := twoColumn_intertwines ι F.φ F.T F.L F.right_intertwines F.left_intertwines
  have hv (a : A) : L.adjoint.comp ((ψ a).comp T) =
      (1 / 2 : ℂ) • (F.L.adjoint.comp ((F.φ a).comp F.T) +
        F.T.adjoint.comp ((F.φ a).comp F.L)) := by
    have hhalf : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
      simp only [map_div₀, map_one, map_ofNat]
    simp only [ψ, L, T, StarAlgHom.comp_apply, map_smulₛₗ, hhalf, smul_comp, twoColumn_value]
  have hs (a : A) : F.T.adjoint.comp ((F.φ a).comp F.L) ∈ Set.range (sigmaN N) := by
    obtain ⟨q, hq⟩ := F.range_eq (star a)
    exact ⟨star q, by rw [map_star, star_eq_adjoint, hq, adjoint_sandwich]⟩
  have hr (a : A) : L.adjoint.comp ((ψ a).comp T) ∈ Set.range (sigmaN N) := by
    obtain ⟨p, hp⟩ := F.range_eq a
    obtain ⟨q, hq⟩ := hs a
    exact ⟨(1 / 2 : ℂ) • (p + q), by rw [map_smul, map_add, hp, hq, hv]⟩
  have hf (n : N) : L.adjoint.comp ((ψ (ι n)).comp T) = sigmaN N n := by
    have he : F.T.adjoint.comp ((F.φ (ι n)).comp F.L) = sigmaN N n := by
      simpa only [map_star, star_eq_adjoint, adjoint_comp, adjoint_adjoint, comp_assoc] using
        congrArg adjoint (F.fixes (star n))
    rw [hv, F.fixes, he, ← two_smul ℂ, smul_smul]
    norm_num
  refine ⟨{
    K := SumSpace (H := F.K) (Fin 2)
    φ := ψ
    L := L
    T := T
    left_intertwines := hLi
    right_intertwines := hTi
    range_eq := hr
    fixes := hf }, fun a => ?_⟩
  change L.adjoint.comp ((ψ a).comp T) = T.adjoint.comp ((ψ a).comp L)
  rw [hv]
  simp only [ψ, L, T, StarAlgHom.comp_apply, comp_smul, twoColumn_value, add_comm]

set_option maxHeartbeats 1000000 in
private theorem spatial_of_hermitianFactors {ι : N →⋆ₐ[ℂ] A} (F : BimoduleFactors ι)
    (hh : ∀ a, F.L.adjoint.comp ((F.φ a).comp F.T) = F.T.adjoint.comp ((F.φ a).comp F.L)) :
    Nonempty (Spatial ι) := by
  let φ₄ := cyclicRep F.φ F.T
  let L₄ := (cyclic F.φ F.T).orthogonalProjectionOnto.comp F.L
  let T₄ := (cyclic F.φ F.T).orthogonalProjectionOnto.comp F.T
  let φ₅ := cyclicRep φ₄ L₄
  let L₅ := (cyclic φ₄ L₄).orthogonalProjectionOnto.comp L₄
  let T₅ := (cyclic φ₄ L₄).orthogonalProjectionOnto.comp T₄
  have hv₅ (a : A) : L₅.adjoint.comp ((φ₅ a).comp T₅) = F.L.adjoint.comp ((F.φ a).comp F.T) :=
    (cyclic_reduce_value φ₄ L₄ L₄ T₄ (.inl (cyclic_mem_factor φ₄ L₄)) a).trans
      (cyclic_reduce_value F.φ F.T F.L F.T (.inr (cyclic_mem_factor F.φ F.T)) a)
  have hL₅i := cyclic_reduce_intertwining ι φ₄ L₄ L₄
    (cyclic_reduce_intertwining ι F.φ F.T F.L F.left_intertwines)
  have hT₅i := cyclic_reduce_intertwining ι φ₄ L₄ T₄
    (cyclic_reduce_intertwining ι F.φ F.T F.T F.right_intertwines)
  have hh₅ (a : A) : L₅.adjoint.comp ((φ₅ a).comp T₅) =
      T₅.adjoint.comp ((φ₅ a).comp L₅) := by
    calc
      _ = F.L.adjoint.comp ((F.φ a).comp F.T) := hv₅ a
      _ = F.T.adjoint.comp ((F.φ a).comp F.L) := hh a
      _ = _ := by simpa only [adjoint_sandwich] using (congrArg adjoint (hv₅ (star a))).symm
  have hD := extend_sandwich φ₅ L₅ T₅ (fun a => hv₅ a ▸ F.range_eq a) hh₅
  refine ⟨{ K := cyclic φ₄ L₄
            φ := φ₅
            S := L₅.adjoint
            T := T₅
            unit_eq := ?_
            left_eq := adjoint_intertwining ι φ₅ L₅ hL₅i
            right_eq := hT₅i
            range_eq := fun d hd => (hD d hd).1
            hermitian := fun d hd => by simpa only [adjoint_adjoint] using (hD d hd).2
            sep_left := cyclic_separating φ₄ L₄
            sep_right := ?_ }⟩
  · simpa only [map_one, one_def, comp_id, id_comp] using
      (hv₅ (ι 1)).trans (F.fixes 1)
  · intro x hx
    apply Subtype.ext
    exact cyclic_separating F.φ F.T (x : cyclic F.φ F.T)
      (cyclic_reduce_separating φ₄ L₄ T₄ x hx)

theorem exists_spatial [Nontrivial N] (ι : N →⋆ₐ[ℂ] A)
    (P : A →L[ℂ] N) (hP : ∀ n, P (ι n) = n) (C : ℝ) (hC : CBBound P C) :
    Nonempty (Spatial ι) := by
  let : Nontrivial A := (show Function.LeftInverse P ι from hP).injective.nontrivial
  let : Nontrivial (HN N) := normalGNS_nontrivial (predualEquiv N)
  let Q := (sigmaN N).toLinearMap.comp P.toLinearMap
  have hQ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) A) : ‖M.map Q‖ ≤ (C + 1) * ‖M‖ := by
    have he : M.map Q = (M.map P).map (sigmaN N) := by
      apply CStarMatrix.ext
      intro i j
      rfl
    rw [he, normalGNS_matrix_norm]
    exact (hC.2 k M).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  obtain ⟨F⟩ := factorization_of_complete_bound Q (by linarith [hC.1]) hQ
  obtain ⟨B⟩ := exists_bimoduleFactors ι F.representation F.leftMap F.rightMap
    (fun a => ⟨P a, F.factorization a⟩)
    (fun n => (F.factorization (ι n)).symm.trans (congrArg (sigmaN N) (hP n)))
  obtain ⟨G, hG⟩ := exists_hermitianFactors B
  exact spatial_of_hermitianFactors G hG

end

end BoundedProjection.CS95
