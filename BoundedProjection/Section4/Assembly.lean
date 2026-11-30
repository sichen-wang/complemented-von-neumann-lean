module

public import BoundedProjection.Axioms

/-!
# Assembly over central summands

Complementation is invariant under *-isomorphisms and passes to binary and ℓ∞ products.
-/

open scoped Topology ENNReal NNReal BigOperators CStarAlgebra ComplexOrder
open Filter

@[expose] public section

namespace BoundedProjection

universe u v w

noncomputable section

/-- `Complementation` passes to *-isomorphic algebras. -/
theorem Complementation.of_equiv {M N : Type u} [CStarAlgebra M] [CStarAlgebra N]
    (e : M ≃⋆ₐ[ℂ] N) (h : Complementation.{u, v} N) : Complementation.{u, v} M := by
  intro A _ ι P hP
  let j := ι.comp e.symm.toNonUnitalStarAlgHom
  let eL := e.toStarAlgHom.toAlgHom.toLinearMap.mkContinuous 1 fun m => by
    change ‖e m‖ ≤ 1 * ‖m‖
    simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le e m
  let eInvL := e.symm.toStarAlgHom.toAlgHom.toLinearMap.mkContinuous 1 fun n => by
    change ‖e.symm n‖ ≤ 1 * ‖n‖
    simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le e.symm n
  let P' := eL.comp P
  obtain ⟨E, hE, hnorm⟩ := h A j P' fun n => by
    change e (P (ι (e.symm n))) = n
    rw [hP, e.apply_symm_apply]
  refine ⟨eInvL.comp E, fun m => ?_, ?_⟩
  · have hj : j (e m) = ι m := congrArg ι (e.symm_apply_apply m)
    change e.symm (E (ι m)) = m
    rw [← hj, hE, e.symm_apply_apply]
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    change ‖e.symm (E x)‖ ≤ 1 * ‖x‖
    exact (NonUnitalStarAlgHom.norm_apply_le e.symm (E x)).trans (E.le_of_opNorm_le hnorm x)

private def compressedCoordinate {R : Type u} {A : Type v}
    [CStarAlgebra R] [NonUnitalCStarAlgebra A]
    (j : R →⋆ₙₐ[ℂ] A) (E : A →L[ℂ] R) : A →L[ℂ] R :=
  E.comp (ContinuousLinearMap.mulLeftRight ℂ A (j 1) (j 1))

private theorem compressedCoordinate_norm_le {R : Type u} {A : Type v}
    [CStarAlgebra R] [NonUnitalCStarAlgebra A]
    (j : R →⋆ₙₐ[ℂ] A) (E : A →L[ℂ] R) (hE : ‖E‖ ≤ 1) (x : A) :
    ‖compressedCoordinate j E x‖ ≤ ‖x‖ := by
  have hp : IsStarProjection (j 1) := (IsStarProjection.one R).map j
  have hp_le : ‖j 1‖ ≤ 1 := IsStarProjection.norm_le _ hp
  let S := ContinuousLinearMap.mulLeftRight ℂ A (j 1) (j 1)
  have hcompression : ‖S‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℂ A _ _).trans
      (by simpa using mul_le_mul hp_le hp_le (norm_nonneg _) zero_le_one)
  calc
    ‖compressedCoordinate j E x‖ ≤ ‖S x‖ := by
      change ‖E (S x)‖ ≤ ‖S x‖
      simpa only [one_mul] using E.le_of_opNorm_le hE (S x)
    _ ≤ ‖x‖ := by simpa only [one_mul] using S.le_of_opNorm_le hcompression x

/-- `Complementation` passes to the direct sum of two algebras, by compressing to each summand. -/
theorem Complementation.prod {M₁ M₂ : Type u} [CStarAlgebra M₁] [CStarAlgebra M₂]
    (h₁ : Complementation.{u, v} M₁) (h₂ : Complementation.{u, v} M₂) :
    Complementation.{u, v} (M₁ × M₂) := by
  intro A _ ι P hP
  let j₁ := ι.comp (NonUnitalStarAlgHom.inl ℂ M₁ M₂)
  let j₂ := ι.comp (NonUnitalStarAlgHom.inr ℂ M₁ M₂)
  let P₁ := (ContinuousLinearMap.fst ℂ M₁ M₂).comp P
  let P₂ := (ContinuousLinearMap.snd ℂ M₁ M₂).comp P
  obtain ⟨E₁, hE₁, hnorm₁⟩ := h₁ A j₁ P₁ fun m => by
    change (P (ι (m, 0))).1 = m
    rw [hP]
  obtain ⟨E₂, hE₂, hnorm₂⟩ := h₂ A j₂ P₂ fun m => by
    change (P (ι (0, m))).2 = m
    rw [hP]
  refine ⟨(compressedCoordinate j₁ E₁).prod (compressedCoordinate j₂ E₂), ?_, ?_⟩
  · rintro ⟨m₁, m₂⟩
    apply Prod.ext
    · change E₁ (ι (1, 0) * ι (m₁, m₂) * ι (1, 0)) = m₁
      rw [← map_mul, ← map_mul]
      simpa only [Prod.mk_mul_mk, one_mul, mul_one, zero_mul, mul_zero] using
        (show E₁ (ι (m₁, 0)) = m₁ from hE₁ m₁)
    · change E₂ (ι (0, 1) * ι (m₁, m₂) * ι (0, 1)) = m₂
      rw [← map_mul, ← map_mul]
      simpa only [Prod.mk_mul_mk, one_mul, mul_one, zero_mul, mul_zero] using
        (show E₂ (ι (0, m₂)) = m₂ from hE₂ m₂)
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    exact max_le (compressedCoordinate_norm_le j₁ E₁ hnorm₁ x)
      (compressedCoordinate_norm_le j₂ E₂ hnorm₂ x)

private def lpSingleStarAlgHom {ι : Type u} {N : ι → Type u} [∀ i, CStarAlgebra (N i)]
    [∀ i, Nontrivial (N i)] [DecidableEq ι] (i : ι) : N i →⋆ₙₐ[ℂ] lp N ∞ where
  toFun := lp.single ∞ i
  map_zero' := lp.single_zero ∞ i
  map_add' := lp.single_add ∞ i
  map_smul' := lp.single_smul ∞ i
  map_mul' a b := lp.ext (funext fun j => by
    change lp.single ∞ i (a * b) j = lp.single ∞ i a j * lp.single ∞ i b j
    by_cases hij : j = i
    · subst j; simp only [lp.single_apply_self]
    · simp only [lp.single_apply_ne _ _ _ hij, zero_mul])
  map_star' a := lp.ext (funext fun j => by
    change lp.single ∞ i (star a) j = star (lp.single ∞ i a j)
    by_cases hij : j = i
    · subst j; simp only [lp.single_apply_self]
    · simp only [lp.single_apply_ne _ _ _ hij, star_zero])

/-- `Complementation` passes to ℓ∞-products, by compressing to each coordinate. -/
theorem Complementation.lp {ι : Type u} {N : ι → Type u} [∀ i, CStarAlgebra (N i)]
    [∀ i, Nontrivial (N i)] (h : ∀ i, Complementation.{u, v} (N i)) :
    Complementation.{u, v} (lp N ∞) := by
  classical
  intro A _ j P hP
  let jᵢ (i : ι) := j.comp (lpSingleStarAlgHom (N := N) i)
  let Pᵢ (i : ι) := (lp.evalCLM ℂ N ∞ i).comp P
  have hPᵢ (i : ι) (m : N i) : Pᵢ i (jᵢ i m) = m := by
    change P (j (lp.single ∞ i m)) i = m
    rw [hP, lp.single_apply_self]
  choose E hE hnorm using fun i => h i A (jᵢ i) (Pᵢ i) (hPᵢ i)
  let C (i : ι) := compressedCoordinate (jᵢ i) (E i)
  have hC (x : A) (i : ι) : ‖C i x‖ ≤ ‖x‖ :=
    compressedCoordinate_norm_le (jᵢ i) (E i) (hnorm i) x
  let F (x : A) : _root_.lp N ∞ :=
    ⟨fun i => C i x, memℓp_infty ⟨‖x‖, by rintro _ ⟨i, rfl⟩; exact hC x i⟩⟩
  let L : A →ₗ[ℂ] _root_.lp N ∞ :=
    { toFun := F
      map_add' := fun x y => lp.ext (funext fun i => (C i).map_add x y)
      map_smul' := fun c x => lp.ext (funext fun i => (C i).map_smul c x) }
  let Q : A →L[ℂ] _root_.lp N ∞ := L.mkContinuous 1 fun x => by
    rw [one_mul]
    exact lp.norm_le_of_forall_le (norm_nonneg x) (hC x)
  refine ⟨Q, fun m => lp.ext (funext fun i => ?_), ?_⟩
  · have hsingle : lp.single ∞ i (1 : N i) * m * lp.single ∞ i 1 =
        lp.single ∞ i (m i) := by
      apply lp.ext
      funext k
      change lp.single ∞ i (1 : N i) k * m k * lp.single ∞ i (1 : N i) k =
        lp.single ∞ i (m i) k
      by_cases hk : k = i
      · subst k; simp only [lp.single_apply_self, one_mul, mul_one]
      · simp only [lp.single_apply_ne _ _ _ hk, zero_mul]
    change E i (j (lp.single ∞ i 1) * j m * j (lp.single ∞ i 1)) = m i
    rw [← map_mul, ← map_mul, hsingle]
    exact hE i (m i)
  · exact L.mkContinuous_norm_le zero_le_one _

end

end BoundedProjection
