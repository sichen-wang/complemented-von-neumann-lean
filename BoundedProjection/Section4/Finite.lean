import BoundedProjection.Section3.Prop32
import BoundedProjection.Section2.Corner
import BoundedProjection.Basic.Cluster
import BoundedProjection.Section4.Assembly
import BoundedProjection.Literature.Decomposition
import BoundedProjection.Literature.Traces
import BoundedProjection.Literature.TypeI
import BoundedProjection.Literature.CBProjection

/-!
# Finite algebras

The case of a finite von Neumann algebra (§4.1): type II₁ and type I algebras with separable
predual, algebras with a faithful normal tracial state, and finite algebras in general.
-/

open scoped Topology ENNReal NNReal BigOperators CStarAlgebra ComplexOrder
open Filter

namespace BoundedProjection

universe u v w

noncomputable section

/-- Theorem 1.1 for algebras of type II₁ with separable predual, by Proposition 3.2 and
Theorem 3.3. -/
theorem complementation_typeII₁ (M : Type u) [CStarAlgebra M] [WStarAlgebra M] (hII : IsTypeII₁ M)
    (hsep : HasSeparablePredual M) : Complementation.{u, v} M := by
  apply complementation_of_unital
  intro A _ ι P hP
  obtain ⟨E, hE, _, hcb⟩ := proposition_3_2 hII hsep ι P hP
  exact contractive_of_cbProjection ι E hE ‖P‖ hcb

/-- Theorem 1.1 for finite algebras of type I, which are injective. -/
theorem complementation_finite_typeI (M : Type u) [CStarAlgebra M] [WStarAlgebra M]
    (hfin : IsFiniteW M) (hI : IsTypeI M) : Complementation.{u, v} M := by
  apply complementation_of_unital
  intro A _ ι P hP
  exact contractive_of_finite_typeI hfin hI ι (Function.LeftInverse.injective hP)

/-- Theorem 1.1 for finite algebras with separable predual, from the type I and type II₁
summands. -/
theorem complementation_finite_separable (M : Type u) [CStarAlgebra M] [WStarAlgebra M]
    (hfin : IsFiniteW M) (hsep : HasSeparablePredual M) : Complementation.{u, v} M := by
  obtain ⟨N₁, N₂, hfin₁, hI, hII, hsep₂, ⟨e⟩⟩ := typeI_typeII₁_decomposition M hfin hsep
  exact Complementation.of_equiv e
    (Complementation.prod (complementation_finite_typeI N₁ hfin₁ hI)
      (complementation_typeII₁ N₂ hII hsep₂))

private theorem isFiniteW_of_faithfulNormalTrace {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
    (τ : FaithfulNormalTrace M) : IsFiniteW M := by
  intro v hv
  let e := v * star v
  have he : IsStarProjection e := by
    refine isStarProjection_iff'.mpr ⟨?_, by simp [e]⟩
    change (v * star v) * (v * star v) = v * star v
    rw [mul_assoc v, ← mul_assoc (star v), hv, one_mul]
  have hproj : star (1 - e) * (1 - e) = 1 - e := by
    rw [he.one_sub.isSelfAdjoint.star_eq, he.one_sub.isIdempotentElem.eq]
  have htrace : τ.toCLM e = 1 := by
    change τ.toCLM (v * star v) = 1
    rw [τ.trace, hv, τ.map_one]
  have hzero : 1 - e = 0 := τ.faithful _ (by
    rw [hproj, map_sub, τ.map_one, htrace, sub_self])
  exact (sub_eq_zero.mp hzero).symm

/-- Theorem 1.1 for algebras with a faithful normal tracial state, by approximation with
subalgebras with separable predual. -/
theorem complementation_of_trace (M : Type u) [CStarAlgebra M] [WStarAlgebra M]
    (τ : FaithfulNormalTrace M) : Complementation.{u, v} M := by
  classical
  intro A _ ι P hP
  have hfin : IsFiniteW M := isFiniteW_of_faithfulNormalTrace τ
  have happrox (F : Finset M) :
      ∃ Φ : A →L[ℂ] M, ‖Φ‖ ≤ 1 ∧ ∀ m ∈ F, Φ (ι m) = m := by
    obtain ⟨N, κ, R, hsep, hκ, hF⟩ := tracial_approximation M τ F
    have hN : IsFiniteW N := by
      intro n hn
      apply (Function.LeftInverse.injective hκ : Function.Injective κ)
      rw [map_mul, map_star, map_one]
      exact hfin (κ n) (by rw [← map_star, ← map_mul, hn, map_one])
    let j := ι.comp κ.toNonUnitalStarAlgHom
    obtain ⟨E, hE, hnorm⟩ := complementation_finite_separable N hN hsep A j (R.comp P) (by
      intro n
      change R (P (ι (κ n))) = n
      rw [hP, hκ])
    let κL := κ.toAlgHom.toLinearMap.mkContinuous 1 fun n => by
      change ‖κ n‖ ≤ 1 * ‖n‖
      simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le κ n
    refine ⟨κL.comp E, ?_, ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      change ‖κ (E x)‖ ≤ 1 * ‖x‖
      exact (NonUnitalStarAlgHom.norm_apply_le κ (E x)).trans (E.le_of_opNorm_le hnorm x)
    · intro m hm
      obtain ⟨n, rfl⟩ := hF m hm
      exact congrArg κ (hE n)
  choose Φ hnorm hΦ using happrox
  let U : Ultrafilter (Finset M) := Ultrafilter.of atTop
  obtain ⟨E, hE, hlim⟩ := exists_cluster U Φ 1 zero_le_one hnorm
  refine ⟨E, fun m => ?_, hE⟩
  have hfix : (fun F => Φ F (ι m)) =ᶠ[(U : Filter (Finset M))] fun _ => m :=
    (Eventually.filter_mono (Ultrafilter.of_le atTop) (eventually_finset_mem_atTop m)).mono
      fun F hm => hΦ F m hm
  let : TopologicalSpace M := weakStar M
  let : T2Space M := t2_weakStar M
  exact tendsto_nhds_unique_of_eventuallyEq (hlim (ι m)) tendsto_const_nhds hfix

/-- Theorem 1.1 for finite algebras, from central summands with faithful normal tracial states. -/
theorem complementation_finite (M : Type u) [CStarAlgebra M] [WStarAlgebra M] (hfin : IsFiniteW M) :
    Complementation.{u, v} M := by
  obtain ⟨I, N, hN, htrace, he⟩ := traced_decomposition M hfin
  let : ∀ i, Nontrivial (N i) := hN
  obtain ⟨e⟩ := he
  apply Complementation.of_equiv e
  apply Complementation.lp
  intro i
  obtain ⟨τ⟩ := htrace i
  exact complementation_of_trace (N i) τ

end

end BoundedProjection
