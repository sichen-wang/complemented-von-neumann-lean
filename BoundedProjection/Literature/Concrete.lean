import BoundedProjection.Basic.SelfNorming
import OAI.Analysis.BoundedHochschild.SpectralProjections
import OAI.Analysis.Commutator.ArvesonExtension
import OAI.Analysis.FreeGroupFactor.NormalExtension
import OAI.Analysis.KadisonKastler.TomiyamaDenseProjections
import OAI.Analysis.KadisonSimilarity.Representation.ConcretePredualDuality

/-!
# Concrete von Neumann algebras

Preduals of concrete von Neumann algebras, Tomiyama's theorem, injectivity from a contractive
projection, and the commutant of the right regular representation.
-/

open scoped Topology ENNReal NNReal BigOperators CStarAlgebra ComplexOrder
open Filter

namespace BoundedProjection

universe u v w

noncomputable section

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

/-- A von Neumann algebra on a Hilbert space is a W*-algebra (its predual consists of the
σ-weakly continuous functionals) [Bla06, III.2.4]. -/
theorem vonNeumannAlgebra_wstar {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : WStarAlgebra M := by
  exact ⟨⟨OAI.KadisonSimilarity.ConcretePredual M, inferInstance, inferInstance, inferInstance,
    ⟨OAI.KadisonSimilarity.concretePredualEquiv M⟩⟩⟩

/-- Tomiyama: a projection of norm one onto a C*-subalgebra is positive and bimodular
[Tom57; Bla06, II.6.10.2]. -/
theorem tomiyama {B : Type v} {M : Type u} [CStarAlgebra B] [CStarAlgebra M]
    [WStarAlgebra M] (ι : M →⋆ₐ[ℂ] B)
    (E : B →L[ℂ] M) (hE : ∀ m, E (ι m) = m) (h1 : ‖E‖ ≤ 1) :
    (∀ (a b : M) (x : B), E (ι a * x * ι b) = a * E x * b) ∧ ∀ x : B, 0 ≤ x → 0 ≤ E x := by
  have hcontract (x : B) : ‖E x‖ ≤ ‖x‖ := by
    simpa only [one_mul] using E.le_of_opNorm_le h1 x
  obtain ⟨hleft, hright⟩ := OAI.KadisonKastler.tomiyama_map_mul_of_dense_projections
    (OAI.HochschildSakai.projection_span_dense (predualEquiv M)) ι E hcontract hE
  have hunit : E 1 = 1 := by simpa only [map_one] using hE 1
  exact ⟨fun a b x => (hright (ι a * x) b).trans (by rw [hleft]),
    OAI.KadisonKastler.unital_contraction_nonneg E hcontract hunit⟩

private theorem retraction_matrix_norm {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (E : (H →L[ℂ] H) →L[ℂ] M) (h1 : ‖E‖ ≤ 1)
    (hmod : ∀ (a b : M) (x : H →L[ℂ] H),
      E ((a : H →L[ℂ] H) * x * (b : H →L[ℂ] H)) = a * E x * b)
    {k : ℕ} (X : CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)) : ‖X.map E‖ ≤ ‖X‖ := by
  let j : M →⋆ₐ[ℂ] (H →L[ℂ] H) := M.toStarSubalgebra.subtype
  have jnorm (a : M) : ‖j a‖ = ‖a‖ := rfl
  apply norm_le_of_rowCol _ ‖X‖
  intro r s hr hs
  have hr' : Real.sqrt ‖∑ i, j (r i) * star (j (r i))‖ ≤ 1 := by
    simp only [← map_star j, ← map_mul j, ← map_sum j, jnorm]
    exact (Real.sqrt_le_sqrt hr).trans_eq Real.sqrt_one
  have hs' : Real.sqrt ‖∑ i, star (j (s i)) * j (s i)‖ ≤ 1 := by
    simp only [← map_star j, ← map_mul j, ← map_sum j, jnorm]
    exact (Real.sqrt_le_sqrt hs).trans_eq Real.sqrt_one
  calc
    _ = ‖E (∑ i, ∑ l, j (r i) * X i l * j (s l))‖ := by
      simp only [CStarMatrix.map_apply, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => (hmod _ _ _).symm
    _ ≤ ‖∑ i, ∑ l, j (r i) * X i l * j (s l)‖ := by
      simpa only [one_mul] using E.le_of_opNorm_le h1 _
    _ ≤ Real.sqrt ‖∑ i, j (r i) * star (j (r i))‖ * ‖X‖ *
        Real.sqrt ‖∑ l, star (j (s l)) * j (s l)‖ := norm_rowCol_le X _ _
    _ ≤ 1 * ‖X‖ * 1 := by gcongr
    _ = _ := by simp

private def cpComp {A B C : Type*} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]
    [PartialOrder A] [PartialOrder B] [PartialOrder C]
    [StarOrderedRing A] [StarOrderedRing B] [StarOrderedRing C]
    (g : B →CP C) (f : A →CP B) : A →CP C where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_cstarMatrix_nonneg' _ X hX :=
    g.map_cstarMatrix_nonneg (X.map f) (f.map_cstarMatrix_nonneg X hX)

private theorem cp_extends_to_hilbert {B C H : Type*} [CStarAlgebra B] [CStarAlgebra C]
    [PartialOrder B] [PartialOrder C] [StarOrderedRing B] [StarOrderedRing C]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (j : B →⋆ₐ[ℂ] C) (hj : Function.Injective j)
    (φ : B →CP (H →L[ℂ] H)) : ∃ Φ : C →CP (H →L[ℂ] H), ∀ b, Φ (j b) = φ b := by
  classical
  let e := LinearEquiv.ofInjective (LinearMap.ofClass j) hj
  let S := LinearMap.range (LinearMap.ofClass j)
  let f : S →ₗ[ℂ] (H →L[ℂ] H) := φ.toLinearMap.comp e.symm.toLinearMap
  have hunit : (1 : C) ∈ S := ⟨1, map_one j⟩
  have hstar (c : C) (hc : c ∈ S) : star c ∈ S := by
    obtain ⟨b, hb⟩ := hc
    exact ⟨star b, (map_star j b).trans (congrArg star hb)⟩
  have hpos : OAI.Kadison.OperatorSystem.IsCompletelyPositive S f := by
    intro n _ X hX
    let Y : CStarMatrix n n B := .ofMatrix fun i l => e.symm ⟨X.val i l, X.property i l⟩
    let J := CStarMatrix.mapₙₐ (n := n) j.toNonUnitalStarAlgHom
    have hJ : Function.Injective J := CStarMatrix.map_injective hj
    have hY : J Y = X.val := by
      ext i l
      exact congrArg Subtype.val (e.apply_symm_apply ⟨X.val i l, X.property i l⟩)
    have hYpos : 0 ≤ Y := (NonUnitalStarAlgHom.map_le_map_iff J hJ).mp <| by
      rw [map_zero, hY]
      exact hX
    exact φ.map_cstarMatrix_nonneg Y hYpos
  obtain ⟨Φ, hΦ⟩ := OAI.Kadison.OperatorSystem.exists_extension S hunit hstar f hpos
  refine ⟨Φ, fun b => ?_⟩
  exact (hΦ (e b)).trans (congrArg φ (e.symm_apply_apply b))

/-- A von Neumann algebra `M ⊂ B(H)` with a projection of norm one from `B(H)` onto `M` is
injective; injectivity does not depend on the representation [HT67, Theorem 2.7; Bla06, IV.2.1.4].
-/
theorem injective_of_contractive_projection {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (E : (H →L[ℂ] H) →L[ℂ] M) (hE : ∀ m : M, E m = m) (h1 : ‖E‖ ≤ 1) :
    IsInjectiveCStar.{u, v, w} M := by
  letI := vonNeumannAlgebra_wstar M
  letI : PartialOrder M := CStarAlgebra.spectralOrder M
  letI : PartialOrder (H →L[ℂ] H) := ContinuousLinearMap.instLoewnerPartialOrder
  let jM : M →⋆ₐ[ℂ] (H →L[ℂ] H) := M.toStarSubalgebra.subtype
  have hmod := (tomiyama jM E hE h1).1
  have hunit : E 1 = 1 := by
    rw [← map_one jM]
    exact hE 1
  let Ecp : (H →L[ℂ] H) →CP M :=
    { E.toLinearMap with
      map_cstarMatrix_nonneg' := fun k X hX => by
        let L := CStarMatrix.mapₗ (m := Fin k) (n := Fin k) E.toLinearMap
        have hL (Y) : ‖L Y‖ ≤ ‖Y‖ := retraction_matrix_norm M E h1 hmod Y
        let P := L.mkContinuous 1 fun Y => by simpa only [one_mul] using hL Y
        have hP : P 1 = 1 := by
          apply CStarMatrix.ext
          intro i l
          change E ((1 : CStarMatrix (Fin k) (Fin k) (H →L[ℂ] H)) i l) = _
          by_cases h : i = l <;> simp [CStarMatrix.one_apply, h, hunit]
        exact OAI.KadisonKastler.unital_contraction_nonneg P hL hP X hX }
  intro B C _ _ j hj φ
  let inclusion : M →CP (H →L[ℂ] H) :=
    CompletelyPositiveMapClass.toCompletelyPositiveLinearMap jM
  obtain ⟨Φ, hΦ⟩ := cp_extends_to_hilbert j hj (cpComp inclusion φ)
  exact ⟨cpComp Ecp Φ, fun b => (congrArg E (hΦ b)).trans (hE (φ b))⟩

/-- Commutation theorem for the regular representations: ρ(G)' ⊆ λ(G)''
[KR, *Fundamentals of the Theory of Operator Algebras II*, Theorem 6.7.2]. -/
theorem commutant_rightRegular_subset (G : Type u) [Group G] :
    Set.centralizer (Set.range (rightReg G)) ⊆ (groupVNA G : Set (L2G G →L[ℂ] L2G G)) := by
  have hleft : leftReg G = OAI.FreeGroupFactorMain.leftRegular := by
    funext g
    ext ξ h
    rw [leftReg_apply, OAI.FreeGroupFactorMain.leftRegular_apply]
  have hright (g : G) : rightReg G g = OAI.FreeGroupFactorMain.rightRegular g := by
    ext ξ h
    rw [rightReg_apply, OAI.FreeGroupFactorMain.rightRegular_apply]
  intro T hT
  change T ∈ StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (Set.range (leftReg G)) : Set _)
  rw [hleft, ← OAI.FreeGroupFactorMain.leftTranslations_eq_range]
  apply (OAI.FreeGroupFactorMain.mem_groupVN_iff_commute_right T).mpr
  intro g
  rw [← hright]
  exact Set.mem_centralizer_iff.mp hT _ ⟨g, rfl⟩

end

end BoundedProjection
