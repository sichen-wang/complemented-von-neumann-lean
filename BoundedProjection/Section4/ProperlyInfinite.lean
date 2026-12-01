import BoundedProjection.Basic.Cluster
import BoundedProjection.Basic.SelfNorming
import BoundedProjection.Section2.Corner
import BoundedProjection.Literature.Decomposition
import BoundedProjection.Literature.CBProjection
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Data.Matrix.Block

/-!
# Properly infinite algebras

The case of a properly infinite von Neumann algebra (§4.2): isometries in `M`, the average over
signed permutation matrices and a cluster point give a completely bounded projection.
-/

open scoped Topology ENNReal NNReal BigOperators CStarAlgebra ComplexOrder
open Filter

namespace BoundedProjection

universe u v w

noncomputable section

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

private theorem exists_cuntz_family (M : Type u) [CStarAlgebra M] [WStarAlgebra M]
    (h : IsProperlyInfinite M) (n : ℕ) :
    ∃ v : Fin (n + 1) → M,
      (∀ i j, star (v i) * v j = if i = j then 1 else 0) ∧
      ∑ i, v i * star (v i) = 1 := by
  classical
  obtain ⟨a, b, ha, hb, hab⟩ := exists_cuntz_pair M h
  have hab₀ : star a * b = 0 := by
    have he := congrArg (fun z : M => star a * z * b) hab
    have hadd : star a * b + star a * b = star a * b := by
      simpa only [mul_add, add_mul, mul_assoc, ← mul_assoc (star a) a, ha, one_mul,
        hb, mul_one] using he
    exact add_right_cancel (hadd.trans (zero_add _).symm)
  have hba₀ : star b * a = 0 := by
    simpa only [star_mul, star_star, star_zero] using congrArg star hab₀
  induction n with
  | zero =>
    change ∃ v : Fin 1 → M,
      (∀ i j, star (v i) * v j = if i = j then 1 else 0) ∧ ∑ i, v i * star (v i) = 1
    exact ⟨fun _ => 1, fun i j => by simp [Subsingleton.elim i j], by simp⟩
  | succ n ih =>
    obtain ⟨v, horth, hsum⟩ := ih
    let w : Fin (n + 1 + 1) → M := Fin.cases a (fun i => b * v i)
    refine ⟨w, ?_, ?_⟩
    · intro i j
      refine Fin.cases (fun j => ?_) (fun i j => ?_) i j
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa [w] using ha
        · simp [w, ← mul_assoc, hab₀, (Fin.succ_ne_zero j).symm]
      · refine Fin.cases ?_ (fun j => ?_) j
        · simp [w, star_mul, mul_assoc, hba₀]
        · simpa [w, star_mul, mul_assoc, ← mul_assoc (star b) b, hb] using horth i j
    · rw [Fin.sum_univ_succ]
      simp only [w, Fin.cases_zero, Fin.cases_succ, star_mul]
      have hterm (i) : b * v i * (star (v i) * star b) =
          b * (v i * star (v i)) * star b := by simp only [mul_assoc]
      simp only [hterm, ← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one]
      exact hab

section Matrices

variable {A : Type v} [CStarAlgebra A] {M : Type u} [CStarAlgebra M] {n : ℕ}

private def pack (v : Fin n → A) (X : CStarMatrix (Fin n) (Fin n) A) : A :=
  ∑ i, ∑ j, v i * X i j * star (v j)

private def unpack (v : Fin n → A)
    (horth : ∀ i j, star (v i) * v j = if i = j then 1 else 0)
    (hsum : ∑ i, v i * star (v i) = 1) :
    A →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) A where
  toFun x := CStarMatrix.ofMatrix (Matrix.of (fun i j => star (v i) * x * v j))
  map_one' := CStarMatrix.ext fun i j => by
    simpa only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, mul_one, CStarMatrix.one_apply]
      using horth i j
  map_zero' := CStarMatrix.ext fun i j => by simp [CStarMatrix.zero_apply]
  map_add' x y := CStarMatrix.ext fun i j => by simp [mul_add, add_mul]
  map_mul' x y := CStarMatrix.ext fun i j => by
    simp only [CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    calc
      _ = star (v i) * x * (∑ k, v k * star (v k)) * y * v j := by simp [hsum, mul_assoc]
      _ = _ := by simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  map_star' x := CStarMatrix.ext fun i j => by
    simp [CStarMatrix.star_apply, star_mul, mul_assoc]
  commutes' c := CStarMatrix.ext fun i j => by
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.algebraMap_apply,
      mul_assoc, Algebra.commutes c (v j), ← mul_assoc (star (v i)) (v j), horth]
    split <;> simp

private theorem unpack_pack (v : Fin n → A)
    (horth : ∀ i j, star (v i) * v j = if i = j then 1 else 0)
    (hsum : ∑ i, v i * star (v i) = 1) (X : CStarMatrix (Fin n) (Fin n) A) :
    unpack v horth hsum (pack v X) = X := by
  classical
  apply CStarMatrix.ext
  intro i j
  change star (v i) * (∑ k, ∑ l, v k * X k l * star (v l)) * v j = X i j
  simp only [Finset.mul_sum, Finset.sum_mul, ← mul_assoc, horth, ite_mul, one_mul, zero_mul]
  simp only [mul_assoc, horth, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq']

private theorem pack_unpack (v : Fin n → A)
    (horth : ∀ i j, star (v i) * v j = if i = j then 1 else 0)
    (hsum : ∑ i, v i * star (v i) = 1) (x : A) :
    pack v (unpack v horth hsum x) = x := by
  change (∑ i, ∑ j, v i * (star (v i) * x * v j) * star (v j)) = x
  calc
    _ = (∑ i, v i * star (v i)) * x * (∑ j, v j * star (v j)) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      simp only [Finset.mul_sum, mul_assoc]
    _ = x := by simp [hsum]

private def matrixEquiv (v : Fin n → A)
    (horth : ∀ i j, star (v i) * v j = if i = j then 1 else 0)
    (hsum : ∑ i, v i * star (v i) = 1) :
    A ≃⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) A :=
  { unpack v horth hsum with
    invFun := pack v
    left_inv := pack_unpack v horth hsum
    right_inv := unpack_pack v horth hsum
    map_smul' := map_smul (unpack v horth hsum) }

private theorem exists_matrixProjection (ι : M →⋆ₐ[ℂ] A) (P : A →L[ℂ] M)
    (hP : ∀ x, P (ι x) = x) (v : Fin n → M)
    (horth : ∀ i j, star (v i) * v j = if i = j then 1 else 0)
    (hsum : ∑ i, v i * star (v i) = 1) :
    ∃ S : CStarMatrix (Fin n) (Fin n) A →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) M,
      (∀ X : CStarMatrix (Fin n) (Fin n) M, S (X.map ι) = X) ∧
      ∀ X, ‖S X‖ ≤ ‖P‖ * ‖X‖ := by
  have horthA (i j) : star (ι (v i)) * ι (v j) = if i = j then 1 else 0 := by
    rw [← map_star, ← map_mul, horth]
    split <;> simp
  have hsumA : ∑ i, ι (v i) * star (ι (v i)) = 1 := by
    simpa only [map_sum, map_mul, map_star, map_one] using congrArg ι hsum
  let eA := matrixEquiv (fun i => ι (v i)) horthA hsumA
  let eM := matrixEquiv v horth hsum
  let S := eM.toAlgEquiv.toLinearEquiv.toLinearMap.comp
    (P.toLinearMap.comp eA.symm.toAlgEquiv.toLinearEquiv.toLinearMap)
  refine ⟨S, ?_, ?_⟩
  · intro X
    change eM (P (pack (fun i => ι (v i)) (X.map ι))) = X
    have hp : pack (fun i => ι (v i)) (X.map ι) = ι (pack v X) := by
      simp only [pack, map_sum, map_mul, map_star, CStarMatrix.map_apply]
    rw [hp, hP]
    exact unpack_pack v horth hsum X
  · intro X
    change ‖eM (P (eA.symm X))‖ ≤ _
    rw [StarAlgEquiv.norm_map, ← StarAlgEquiv.norm_map eA.symm X]
    exact P.le_opNorm _

private def sign (b : Bool) : ℂ := if b then 1 else -1

private theorem sign_star (b : Bool) : star (sign b) = sign b := by
  cases b <;> simp [sign]

private theorem sign_sq (b : Bool) : sign b * sign b = 1 := by
  cases b <;> simp [sign]

private theorem sign_flip (b : Bool) : sign (Equiv.swap false true b) = -sign b := by
  cases b <;> simp [sign]

private def signedPerm (p : Equiv.Perm (Fin n)) (s : Fin n → Bool) :
    CStarMatrix (Fin n) (Fin n) A :=
  CStarMatrix.ofMatrix (Matrix.of fun i j => if p i = j then sign (s i) • (1 : A) else 0)

private theorem signedPerm_star_mul (p : Equiv.Perm (Fin n)) (s : Fin n → Bool) :
    star (signedPerm (A := A) p s) * signedPerm p s = 1 := by
  apply CStarMatrix.ext
  intro i j
  rw [CStarMatrix.mul_apply, CStarMatrix.one_apply]
  simp only [CStarMatrix.star_apply, signedPerm, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, Finset.sum_eq_single (p.symm i)]
    · simp [star_smul, sign_star, smul_smul, sign_sq]
    · intro k _ hk
      have hki : p k ≠ i := fun h => hk (p.injective (h.trans (p.apply_symm_apply i).symm))
      simp [hki]
    · simp
  · rw [ite_eq_right hij]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : p k = i
    · simp [hk, hij]
    · simp [hk]

private theorem norm_signedPerm_le (p : Equiv.Perm (Fin n)) (s : Fin n → Bool) :
    ‖signedPerm (A := A) p s‖ ≤ 1 := by
  have h : ‖(1 : CStarMatrix (Fin n) (Fin n) A)‖ ≤ 1 := by
    cases subsingleton_or_nontrivial (CStarMatrix (Fin n) (Fin n) A)
    · rw [Subsingleton.elim (1 : CStarMatrix (Fin n) (Fin n) A) 0, norm_zero]
      exact zero_le_one
    · rw [CStarRing.norm_one]
  rw [← signedPerm_star_mul p s, CStarRing.norm_star_mul_self] at h
  nlinarith [norm_nonneg (signedPerm (A := A) p s)]

private def signedReindex (p q : Equiv.Perm (Fin n)) (s t : Fin n → Bool)
    (X : CStarMatrix (Fin n) (Fin n) A) : CStarMatrix (Fin n) (Fin n) A :=
  signedPerm p s * X * star (signedPerm q t)

private theorem signedReindex_apply (p q : Equiv.Perm (Fin n)) (s t : Fin n → Bool)
    (X : CStarMatrix (Fin n) (Fin n) A) (i j : Fin n) :
    signedReindex p q s t X i j = (sign (s i) * sign (t j)) • X (p i) (q j) := by
  have hleft (k : Fin n) : (signedPerm (A := A) p s * X) i k = sign (s i) • X (p i) k := by
    simp [CStarMatrix.mul_apply, signedPerm, ite_mul]
  rw [signedReindex, CStarMatrix.mul_apply]
  simp only [CStarMatrix.star_apply]
  rw [Finset.sum_eq_single (q j)]
  · rw [hleft]
    simp [signedPerm, star_smul, sign_star, smul_smul, mul_comm]
  · intro k _ hk
    simp [signedPerm, Ne.symm hk]
  · simp

private theorem norm_signedReindex_le (p q : Equiv.Perm (Fin n)) (s t : Fin n → Bool)
    (X : CStarMatrix (Fin n) (Fin n) A) : ‖signedReindex p q s t X‖ ≤ ‖X‖ := by
  have hp := norm_signedPerm_le (A := A) p s
  have hq := norm_signedPerm_le (A := A) q t
  calc
    _ ≤ ‖signedPerm p s * X‖ * ‖star (signedPerm q t)‖ := norm_mul_le _ _
    _ ≤ (‖signedPerm p s‖ * ‖X‖) * ‖signedPerm q t‖ := by
      rw [norm_star]
      exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ ‖X‖ := by
      calc
        _ ≤ (1 * ‖X‖) * 1 := by gcongr
        _ = _ := by simp

private def finiteMean {I V : Type*} [Fintype I] [AddCommMonoid V] [Module ℂ V]
    (f : I → V) : V :=
  (Fintype.card I : ℂ)⁻¹ • ∑ i, f i

private theorem map_finiteMean {I V W : Type*} [Fintype I] [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (L : V →ₗ[ℂ] W) (f : I → V) :
    L (finiteMean f) = finiteMean (fun i => L (f i)) := by
  simp [finiteMean, map_sum]

private theorem finiteMean_const {I V : Type*} [Fintype I] [Nonempty I]
    [AddCommMonoid V] [Module ℂ V] (x : V) : finiteMean (fun _ : I => x) = x := by
  have hc : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [finiteMean, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ hc, one_smul]

private theorem norm_finiteMean_le {I V : Type*} [Fintype I] [Nonempty I]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (f : I → V) (C : ℝ)
    (h : ∀ i, ‖f i‖ ≤ C) : ‖finiteMean f‖ ≤ C := by
  have hc : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [finiteMean, norm_smul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (Fintype.card I : ℝ)⁻¹ * ∑ i, ‖f i‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (Fintype.card I : ℝ)⁻¹ * ∑ _ : I, C :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)
    _ = C := by simp [nsmul_eq_mul, hc]

private theorem finiteMean_reindex {I V : Type*} [Fintype I] [AddCommMonoid V] [Module ℂ V]
    (e : Equiv.Perm I) (f : I → V) : finiteMean (fun i => f (e i)) = finiteMean f := by
  unfold finiteMean
  rw [Equiv.sum_comp e f]

private theorem finiteMean_smul {I V : Type*} [Fintype I] [AddCommMonoid V] [Module ℂ V]
    (c : ℂ) (f : I → V) : finiteMean (fun i => c • f i) = c • finiteMean f := by
  rw [finiteMean, ← Finset.smul_sum, smul_comm, ← finiteMean]

/-- Averaging over independent sign changes leaves only the terms with equal indices. -/
private theorem finiteMean_sign (i k : Fin n) (x : M) :
    finiteMean (fun s : Fin n → Bool => (sign (s i) * sign (s k)) • x) =
      if i = k then x else 0 := by
  classical
  by_cases h : i = k
  · subst k
    simp [sign_sq, finiteMean_const]
  · let flip : Equiv.Perm (Fin n → Bool) :=
      Equiv.piCongrRight (fun j => if j = i then Equiv.swap false true else Equiv.refl Bool)
    let f (s : Fin n → Bool) := (sign (s i) * sign (s k)) • x
    have hf (s) : f (flip s) = -f s := by
      simp [f, flip, Equiv.piCongrRight, Ne.symm h, sign_flip, neg_smul]
    have hs : (∑ s, f s) = -(∑ s, f s) := by
      calc
        _ = ∑ s, f (flip s) := (Equiv.sum_comp flip f).symm
        _ = _ := by simp only [hf, Finset.sum_neg_distrib]
    have hz : (∑ s, f s) = 0 := by
      apply (smul_right_injective M (show (2 : ℂ) ≠ 0 by norm_num))
      change (2 : ℂ) • (∑ s, f s) = (2 : ℂ) • 0
      rw [two_smul, smul_zero]
      exact eq_neg_iff_add_eq_zero.mp hs
    change finiteMean f = _
    rw [finiteMean, hz, smul_zero, ite_eq_right h]

private def matrixSingle (i j : Fin n) : A →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) A where
  toFun x := CStarMatrix.ofMatrix (Matrix.single i j x)
  map_add' x y := CStarMatrix.ext fun k l => by
    change (if i = k ∧ j = l then x + y else 0) =
      (if i = k ∧ j = l then x else 0) + (if i = k ∧ j = l then y else 0)
    split <;> simp
  map_smul' c x := CStarMatrix.ext fun k l => by
    change (if i = k ∧ j = l then c • x else 0) = c • (if i = k ∧ j = l then x else 0)
    split <;> simp

private def matrixEntry (i j : Fin n) : CStarMatrix (Fin n) (Fin n) A →ₗ[ℂ] A where
  toFun X := X i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem matrixEntry_apply (i j : Fin n) (X : CStarMatrix (Fin n) (Fin n) A) :
    matrixEntry i j X = X i j := rfl

private theorem matrixSingle_apply (i j k l : Fin n) (x : A) :
    matrixSingle i j x k l = if i = k ∧ j = l then x else 0 := rfl

private theorem sum_matrixSingle (X : CStarMatrix (Fin n) (Fin n) A) :
    (∑ k, ∑ l, matrixSingle k l (X k l)) = X := by
  exact Matrix.sum_sum_single X

private def signedReindexₗ (p q : Equiv.Perm (Fin n)) (s t : Fin n → Bool) :
    CStarMatrix (Fin n) (Fin n) A →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) A where
  toFun := signedReindex p q s t
  map_add' X Y := by simp [signedReindex, mul_add, add_mul]
  map_smul' c X := by simp [signedReindex]

private theorem signedReindexₗ_apply (p q : Equiv.Perm (Fin n)) (s t : Fin n → Bool)
    (X : CStarMatrix (Fin n) (Fin n) A) (i j : Fin n) :
    signedReindexₗ p q s t X i j = (sign (s i) * sign (t j)) • X (p i) (q j) :=
  signedReindex_apply p q s t X i j

/-- The diagonal sign part of the two-sided signed-permutation average. -/
private def signAverage
    (S : CStarMatrix (Fin n) (Fin n) A →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) M) :
    CStarMatrix (Fin n) (Fin n) A →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) M :=
  finiteMean fun s : Fin n → Bool => finiteMean fun t : Fin n → Bool =>
    (signedReindexₗ (Equiv.refl _) (Equiv.refl _) s t).comp
      (S.comp (signedReindexₗ (Equiv.refl _) (Equiv.refl _) s t))

private theorem signAverage_single
    (S : CStarMatrix (Fin n) (Fin n) A →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) M)
    (i j k l : Fin n) (x : A) :
    signAverage S (matrixSingle k l x) i j =
      if i = k ∧ j = l then S (matrixSingle k l x) i j else 0 := by
  classical
  have hsingle (s t : Fin n → Bool) :
      signedReindexₗ (Equiv.refl _) (Equiv.refl _) s t (matrixSingle k l x) =
        (sign (s k) * sign (t l)) • matrixSingle k l x := by
    apply CStarMatrix.ext
    intro a b
    simp only [signedReindexₗ_apply, Equiv.refl_apply, CStarMatrix.smul_apply, matrixSingle_apply]
    split
    · next h => rw [h.1, h.2]
    · simp
  let y := S (matrixSingle k l x) i j
  change (matrixEntry i j) (LinearMap.applyₗ (matrixSingle k l x) (signAverage S)) = _
  simp_rw [signAverage, map_finiteMean]
  simp only [LinearMap.applyₗ_apply_apply, LinearMap.comp_apply,
    matrixEntry_apply, hsingle, map_smul, signedReindexₗ_apply,
    Equiv.refl_apply, smul_smul]
  have hfactor (s t : Fin n → Bool) :
      ((sign (s k) * sign (t l)) * (sign (s i) * sign (t j))) • y =
        (sign (s i) * sign (s k)) • ((sign (t j) * sign (t l)) • y) := by
    rw [smul_smul]
    congr 1
    ring
  change finiteMean (fun s : Fin n → Bool => finiteMean (fun t : Fin n → Bool =>
    ((sign (s k) * sign (t l)) * (sign (s i) * sign (t j))) • y)) =
    if i = k ∧ j = l then y else 0
  simp_rw [hfactor]
  have hmean (s : Fin n → Bool) : finiteMean
      (fun t : Fin n → Bool => (sign (s i) * sign (s k)) • ((sign (t j) * sign (t l)) • y)) =
      (sign (s i) * sign (s k)) • (if j = l then y else 0) := by
    rw [finiteMean_smul, finiteMean_sign]
  simp_rw [hmean, finiteMean_sign]
  by_cases hi : i = k <;> by_cases hj : j = l <;> simp [hi, hj]

private theorem signAverage_apply
    (S : CStarMatrix (Fin n) (Fin n) A →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) M)
    (X : CStarMatrix (Fin n) (Fin n) A) (i j : Fin n) :
    signAverage S X i j = S (matrixSingle i j (X i j)) i j := by
  classical
  have he := congrArg ((matrixEntry i j).comp (signAverage S)) (sum_matrixSingle X)
  simp only [map_sum, LinearMap.comp_apply, matrixEntry_apply, signAverage_single] at he
  rw [← he]
  simp [ite_and, Finset.sum_ite_irrel]

private theorem norm_signAverage_le
    (S : CStarMatrix (Fin n) (Fin n) A →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) M)
    (C : ℝ) (hC : 0 ≤ C) (hS : ∀ X, ‖S X‖ ≤ C * ‖X‖)
    (X : CStarMatrix (Fin n) (Fin n) A) : ‖signAverage S X‖ ≤ C * ‖X‖ := by
  change ‖LinearMap.applyₗ X (signAverage S)‖ ≤ _
  simp_rw [signAverage, map_finiteMean]
  simp only [LinearMap.applyₗ_apply_apply, LinearMap.comp_apply]
  refine norm_finiteMean_le _ _ fun s => norm_finiteMean_le _ _ fun t => ?_
  exact (norm_signedReindex_le _ _ _ _ _).trans
    ((hS _).trans (mul_le_mul_of_nonneg_left (norm_signedReindex_le _ _ _ _ _) hC))

private theorem finiteMean_perm_index {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (f : Fin n → V) (i o : Fin n) :
    finiteMean (fun p : Equiv.Perm (Fin n) => f (p i)) =
      finiteMean (fun p : Equiv.Perm (Fin n) => f (p o)) := by
  calc
    _ = finiteMean (fun p : Equiv.Perm (Fin n) => f (Equiv.mulRight (Equiv.swap o i) p o)) := by
      congr 1
      funext p
      change f (p i) = f (p (Equiv.swap o i o))
      rw [Equiv.swap_apply_left]
    _ = _ := finiteMean_reindex (Equiv.mulRight (Equiv.swap o i))
      (fun p : Equiv.Perm (Fin n) => f (p o))

private def entryProjection
    (S : CStarMatrix (Fin n) (Fin n) A →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) M)
    (o : Fin n) : A →ₗ[ℂ] M :=
  finiteMean fun p : Equiv.Perm (Fin n) => finiteMean fun q : Equiv.Perm (Fin n) =>
    (matrixEntry (p o) (q o)).comp (S.comp (matrixSingle (p o) (q o)))

private theorem entryProjection_apply
    (S : CStarMatrix (Fin n) (Fin n) A →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) M)
    (o : Fin n) (x : A) :
    entryProjection S o x =
      finiteMean (fun p : Equiv.Perm (Fin n) => finiteMean (fun q : Equiv.Perm (Fin n) =>
        S (matrixSingle (p o) (q o) x) (p o) (q o))) := by
  change LinearMap.applyₗ x (entryProjection S o) = _
  simp_rw [entryProjection, map_finiteMean]
  rfl

private theorem entryProjection_fixes
    (ι : M →⋆ₐ[ℂ] A)
    (S : CStarMatrix (Fin n) (Fin n) A →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) M)
    (hS : ∀ X : CStarMatrix (Fin n) (Fin n) M, S (X.map ι) = X) (o : Fin n) (x : M) :
    entryProjection S o (ι x) = x := by
  have hentry (i j : Fin n) : S (matrixSingle i j (ι x)) i j = x := by
    have he : (matrixSingle i j x).map ι = matrixSingle i j (ι x) := by
      apply CStarMatrix.ext
      intro k l
      simp only [CStarMatrix.map_apply, matrixSingle_apply]
      split <;> simp
    rw [← he, hS]
    simp [matrixSingle_apply]
  simp [entryProjection_apply, hentry, finiteMean_const]

/-- Averaging the sign-averaged map over row and column permutations gives the
entrywise amplification of a single map. -/
private theorem norm_entryProjection_amplification_le
    (S : CStarMatrix (Fin n) (Fin n) A →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) M)
    (C : ℝ) (hC : 0 ≤ C) (hS : ∀ X, ‖S X‖ ≤ C * ‖X‖)
    (o : Fin n) (X : CStarMatrix (Fin n) (Fin n) A) :
    ‖X.map (entryProjection S o)‖ ≤ C * ‖X‖ := by
  let T := finiteMean fun p : Equiv.Perm (Fin n) => finiteMean fun q : Equiv.Perm (Fin n) =>
    signedReindex p q (fun _ => true) (fun _ => true)
      (signAverage S (signedReindex p.symm q.symm (fun _ => true) (fun _ => true) X))
  have hT : T = X.map (entryProjection S o) := by
    apply CStarMatrix.ext
    intro i j
    change matrixEntry i j T = entryProjection S o (X i j)
    simp_rw [T, map_finiteMean]
    simp only [matrixEntry_apply, signedReindex_apply, sign, ite_true,
      mul_one, one_smul, signAverage_apply, Equiv.symm_apply_apply, entryProjection_apply]
    let f (a b : Fin n) := S (matrixSingle a b (X i j)) a b
    change finiteMean (fun p : Equiv.Perm (Fin n) => finiteMean (fun q : Equiv.Perm (Fin n) =>
      f (p i) (q j))) = finiteMean (fun p : Equiv.Perm (Fin n) =>
        finiteMean (fun q : Equiv.Perm (Fin n) => f (p o) (q o)))
    simp_rw [finiteMean_perm_index (f := f _) j o]
    exact finiteMean_perm_index (fun a => finiteMean fun q : Equiv.Perm (Fin n) => f a (q o)) i o
  rw [← hT]
  refine norm_finiteMean_le _ _ fun p => norm_finiteMean_le _ _ fun q => ?_
  exact (norm_signedReindex_le _ _ _ _ _).trans
    ((norm_signAverage_le S C hC hS _).trans
      (mul_le_mul_of_nonneg_left (norm_signedReindex_le _ _ _ _ _) hC))

private def blockCorner (k l : ℕ) :
    CStarMatrix (Fin k) (Fin k) A →⋆ₙₐ[ℂ]
      CStarMatrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) A where
  toFun X := CStarMatrix.ofMatrix (Matrix.fromBlocks X 0 0 0)
  map_zero' := by
    apply CStarMatrix.ext
    rintro (i | i) (j | j) <;> rfl
  map_add' X Y := by
    apply CStarMatrix.ext
    rintro (i | i) (j | j) <;> first | rfl | exact (zero_add (0 : A)).symm
  map_smul' c X := by
    apply CStarMatrix.ext
    rintro (i | i) (j | j) <;> first | rfl | exact (smul_zero c : c • (0 : A) = 0).symm
  map_mul' X Y := by
    let x := CStarMatrix.ofMatrix.symm X
    let y := CStarMatrix.ofMatrix.symm Y
    have hm := Matrix.fromBlocks_multiply
      x (0 : Matrix (Fin k) (Fin l) A) (0 : Matrix (Fin l) (Fin k) A) (0 : Matrix (Fin l) (Fin l) A)
      y (0 : Matrix (Fin k) (Fin l) A) (0 : Matrix (Fin l) (Fin k) A) (0 : Matrix (Fin l) (Fin l) A)
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero] at hm
    exact hm.symm
  map_star' X := by
    apply CStarMatrix.ext
    rintro (i | i) (j | j) <;> first | rfl | exact (star_zero A).symm

private theorem blockCorner_injective (k l : ℕ) :
    Function.Injective (blockCorner (A := A) k l) := by
  intro X Y h
  exact CStarMatrix.ext fun i j =>
    congrArg (fun Z : CStarMatrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) A => Z (.inl i) (.inl j)) h

private theorem map_blockCorner {k l : ℕ} (X : CStarMatrix (Fin k) (Fin k) A)
    (Q : A →L[ℂ] M) : (blockCorner k l X).map Q = blockCorner k l (X.map Q) := by
  apply CStarMatrix.ext
  rintro (i | i) (j | j) <;>
    first | rfl | exact Q.map_zero

/-- The zero-padded top-left corner transfers the estimate to every smaller level. -/
private theorem norm_map_le_of_level (Q : A →L[ℂ] M) (C : ℝ) {k n : ℕ} (hkn : k ≤ n)
    (hQ : ∀ X : CStarMatrix (Fin n) (Fin n) A, ‖X.map Q‖ ≤ C * ‖X‖)
    (X : CStarMatrix (Fin k) (Fin k) A) : ‖X.map Q‖ ≤ C * ‖X‖ := by
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hkn))
  let Z := blockCorner k (n - k) X
  have h := hQ (CStarMatrix.reindexₐ ℂ A e Z)
  change ‖(CStarMatrix.reindexₐ ℂ M e (Z.map Q))‖ ≤
    C * ‖(CStarMatrix.reindexₐ ℂ A e Z)‖ at h
  rw [StarAlgEquiv.norm_map, StarAlgEquiv.norm_map] at h
  change ‖(blockCorner k (n - k) X).map Q‖ ≤ C * ‖blockCorner k (n - k) X‖ at h
  rwa [map_blockCorner, NonUnitalStarAlgHom.norm_map _ (blockCorner_injective (A := M) k (n - k)),
    NonUnitalStarAlgHom.norm_map _ (blockCorner_injective (A := A) k (n - k))] at h

private def diagonalSingle (i : Fin n) : A →⋆ₙₐ[ℂ] CStarMatrix (Fin n) (Fin n) A :=
  { matrixSingle i i with
    map_zero' := (matrixSingle i i).map_zero
    map_mul' := fun x y => CStarMatrix.ext fun k l => by
      change matrixSingle i i (x * y) k l = (matrixSingle i i x * matrixSingle i i y) k l
      rw [CStarMatrix.mul_apply]
      by_cases h : i = k ∧ i = l
      · obtain ⟨rfl, rfl⟩ := h
        simp only [matrixSingle_apply, and_self, and_true, true_and, ite_true]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          simp [Ne.symm hj]
        · simp
      · obtain hk | hl := not_and_or.mp h
        · simp [matrixSingle_apply, hk]
        · simp [matrixSingle_apply, hl]
    map_star' := fun x => CStarMatrix.ext fun k l => by
      change matrixSingle i i (star x) k l = (star (matrixSingle i i x)) k l
      rw [CStarMatrix.star_apply]
      have hs : (i = l ∧ i = k) ↔ (i = k ∧ i = l) := and_comm
      simp only [matrixSingle_apply, hs]
      split <;> simp }

private theorem norm_entryProjection_le
    (S : CStarMatrix (Fin n) (Fin n) A →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) M)
    (C : ℝ) (hC : 0 ≤ C) (hS : ∀ X, ‖S X‖ ≤ C * ‖X‖)
    (o : Fin n) (x : A) : ‖entryProjection S o x‖ ≤ C * ‖x‖ := by
  let X := diagonalSingle o x
  have hx : X o o = x := by change matrixSingle o o x o o = _; simp [matrixSingle_apply]
  have he : ‖entryProjection S o x‖ ≤ ‖X.map (entryProjection S o)‖ := calc
    _ = ‖X.map (entryProjection S o) o o‖ :=
      congrArg (fun a : A => ‖entryProjection S o a‖) hx.symm
    _ ≤ _ := CStarMatrix.norm_entry_le_norm
  exact he.trans ((norm_entryProjection_amplification_le S C hC hS o X).trans
    (mul_le_mul_of_nonneg_left (NonUnitalStarAlgHom.norm_apply_le (diagonalSingle o) x) hC))

private theorem exists_levelProjection [WStarAlgebra M] (h : IsProperlyInfinite M)
    (ι : M →⋆ₐ[ℂ] A) (P : A →L[ℂ] M) (hP : ∀ x, P (ι x) = x) (n : ℕ) :
    ∃ Q : A →L[ℂ] M, (∀ x, Q (ι x) = x) ∧ ‖Q‖ ≤ ‖P‖ ∧
      ∀ k ≤ n + 1, ∀ X : CStarMatrix (Fin k) (Fin k) A, ‖X.map Q‖ ≤ ‖P‖ * ‖X‖ := by
  obtain ⟨v, horth, hsum⟩ := exists_cuntz_family M h n
  obtain ⟨S, hS, hnorm⟩ := exists_matrixProjection ι P hP v horth hsum
  let o : Fin (n + 1) := 0
  have hb := norm_entryProjection_le S ‖P‖ (norm_nonneg _) hnorm o
  let Q := (entryProjection S o).mkContinuous ‖P‖ hb
  refine ⟨Q, entryProjection_fixes ι S hS o,
    (entryProjection S o).mkContinuous_norm_le (norm_nonneg _) hb, ?_⟩
  intro k hk X
  refine norm_map_le_of_level Q ‖P‖ hk ?_ X
  exact norm_entryProjection_amplification_le S ‖P‖ (norm_nonneg _) hnorm o

end Matrices

/-- Theorem 1.1 for properly infinite algebras in unital inclusions (§4.2). -/
theorem unitalComplementation_properlyInfinite (M : Type u) [CStarAlgebra M] [WStarAlgebra M]
    (h : IsProperlyInfinite M) :
    UnitalComplementation.{u, v} M := by
  intro A _ ι P hP
  choose Q hfix hnorm hlevel using exists_levelProjection h ι P hP
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨E, _, hE⟩ := exists_cluster U Q ‖P‖ (norm_nonneg _) hnorm
  have hcb : CBBound E ‖P‖ := by
    apply cbBound_of_cluster U Q E ‖P‖ (norm_nonneg P) hE
    intro k X
    have hk : ∀ᶠ n in U, k ≤ n := (eventually_ge_atTop k).filter_mono (Ultrafilter.of_le _)
    exact hk.mono fun n hn => hlevel n k (hn.trans (Nat.le_succ _)) X
  have hfixE : ∀ x, E (ι x) = x := by
    let _ : TopologicalSpace M := weakStar M
    intro x
    have hx : Tendsto (fun n => Q n (ι x)) U (𝓝 x) := by
      simpa only [hfix] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) U (𝓝 x))
    exact tendsto_weakStar_unique M (hE (ι x)) hx
  exact contractive_of_cbProjection ι E hfixE ‖P‖ hcb

end

end BoundedProjection
