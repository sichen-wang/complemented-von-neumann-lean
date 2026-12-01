import BoundedProjection.Basic.Defs
import OAI.Analysis.BoundedHochschild.NormalStatePartitions
import OAI.Analysis.BoundedHochschild.PublishedInputs

/-!
# Products over central partitions

A W*-algebra is the bounded product of its corners over a total family of orthogonal central
projections.
-/

open scoped ENNReal
open Filter Topology
open OAI.BoundedHochschild OAI.BoundedHochschild.KadisonRingrose OAI.HochschildCorners
open OAI.BoundedHochschild.CentralCorner (compressMap compressMap_mul compressMap_norm)

namespace BoundedProjection

universe u

noncomputable section

variable {M X : Type u} [CStarAlgebra M] [PartialOrder M] [StarOrderedRing M]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] {P : M → Prop}

theorem central_partition_product (e : StrongDual ℂ X ≃ₗᵢ⋆[ℂ] M)
    (D : MaximalCentralPartition M P) (hD : D.complement = 0)
    [∀ i, Nontrivial (Corner (D.projection i) (D.isProjection i))] :
    Nonempty (M ≃⋆ₐ[ℂ] lp (fun i => Corner (D.projection i) (D.isProjection i)) ∞) := by
  classical
  let p := D.projection
  let C (i : D.Index) : Type u := Corner (p i) (D.isProjection i)
  let c (i : D.Index) := compressMap (p i) (D.isProjection i) (D.central i)
  have hc₁ (i : D.Index) : c i 1 = 1 := Subtype.ext (mul_one (p i))
  let pack (a : M) : lp C ∞ :=
    ⟨fun i => c i a, memℓp_infty ⟨‖a‖, Set.forall_mem_range.mpr fun i =>
      compressMap_norm (p i) (D.isProjection i) (D.central i) a⟩⟩
  let κ : M →⋆ₐ[ℂ] lp C ∞ :=
    { toFun := pack
      map_one' := lp.ext (funext hc₁)
      map_zero' := lp.ext (funext fun i => map_zero (c i))
      map_add' := fun a b => lp.ext (funext fun i => map_add (c i) a b)
      map_mul' := fun a b => lp.ext (funext fun i =>
        compressMap_mul (p i) (D.isProjection i) (D.central i) a b)
      commutes' := fun r => by
        simp only [Algebra.algebraMap_eq_smul_one]
        apply lp.ext
        funext i
        change c i (r • (1 : M)) = r • (1 : C i)
        rw [map_smul, hc₁]
      map_star' := fun a => by
        apply lp.ext
        funext i
        apply Subtype.ext
        change p i * star a = star (p i * a)
        rw [star_mul, (D.isProjection i).isSelfAdjoint.star_eq, D.central i (star a)] }
  refine ⟨StarAlgEquiv.ofBijective κ ⟨?_, ?_⟩⟩
  · intro a b hab
    apply sub_eq_zero.mp
    refine D.total (a - b) (by rw [hD, zero_mul]) fun i => ?_
    have hi : p i * a = p i * b :=
      congrArg (fun y : lp C ∞ => (y i : M)) hab
    rw [mul_sub, hi, sub_self]
  · intro a
    let t (i : D.Index) : M := (a i : M)
    let s (F : Finset D.Index) : M := ∑ i ∈ F, t i
    let U : Ultrafilter (Finset D.Index) := Ultrafilter.of atTop
    have hU : (U : Filter (Finset D.Index)) ≤ atTop := Ultrafilter.of_le atTop
    have hst (F : Finset D.Index) : ‖s F‖ ≤ ‖a‖ :=
      supported_sum_norm_le p t D.isProjection D.orthogonal
        (fun i => (a i).property.1) (fun i => (a i).property.2) F ‖a‖ (norm_nonneg a)
        (fun i _ => lp.norm_apply_le_norm ENNReal.top_ne_zero a i)
    obtain ⟨x, _, hx⟩ := exists_predual_ultralimit e U s ‖a‖ hst
    refine ⟨x, lp.ext (funext fun i => Subtype.ext ?_)⟩
    change p i * x = t i
    have heq : (fun F => p i * s F) =ᶠ[U] fun _ => t i := by
      apply hU
      filter_upwards [eventually_ge_atTop ({i} : Finset D.Index)] with F hF
      have hi : i ∈ F := hF (Finset.mem_singleton_self i)
      simp only [s, Finset.mul_sum]
      rw [Finset.sum_eq_single i]
      · exact (a i).property.1
      · intro j _ hji
        calc
          p i * t j = p i * (p j * t j) := by rw [(a j).property.1]
          _ = 0 := by rw [← mul_assoc, D.orthogonal i j hji.symm, zero_mul]
      · exact fun h => (h hi).elim
    apply predual_tendsto_unique e (OAI.HochschildSakai.predual_tendsto_mul_left e (p i) hx)
    intro z
    exact tendsto_const_nhds.congr' (heq.mono fun _ h =>
      congrArg (fun b : M => e.symm b z) h.symm)

end

end BoundedProjection
