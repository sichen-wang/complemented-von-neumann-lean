import BoundedProjection.Basic.Group
import BoundedProjection.Literature.Bridge
import OAI.Analysis.BoundedHochschild.NormalMultiplication

/-!
# Sakai's theorem

Separate weak* continuity of multiplication, from the preadjoints of left and right
multiplication in the OpenAI library.
-/

open scoped Topology ENNReal NNReal BigOperators CStarAlgebra ComplexOrder
open Filter

namespace BoundedProjection

universe u v w

noncomputable section

attribute [local instance] CStarAlgebra.spectralOrder CStarAlgebra.spectralOrderedRing

/-- Multiplication on the left is weak*-continuous on a W*-algebra (Sakai) [Bla06, III.2.4]. -/
theorem weakStar_continuous_mul_left (M : Type u) [CStarAlgebra M] [WStarAlgebra M] (a : M) :
    Continuous[weakStar M, weakStar M] (fun b : M => a * b) := by
  exact (hasPreadjoint_iff_isNormalMap _).mp
    (OAI.HochschildSakai.mul_hasPreadjoint (predualEquiv M) a)

/-- Multiplication on the right is weak*-continuous on a W*-algebra (Sakai) [Bla06, III.2.4]. -/
theorem weakStar_continuous_mul_right (M : Type u) [CStarAlgebra M] [WStarAlgebra M] (a : M) :
    Continuous[weakStar M, weakStar M] (fun b : M => b * a) := by
  exact (hasPreadjoint_iff_isNormalMap _).mp
    (OAI.HochschildSakai.mul_right_hasPreadjoint (predualEquiv M) a)

end

end BoundedProjection
