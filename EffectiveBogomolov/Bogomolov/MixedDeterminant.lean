import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Analysis.Complex.Basic

/-! Local mixed determinant calculations for the off-diagonal curvature.
The coefficient of X² determines the intersection with one fewer
polarization on each factor. -/
namespace Bogomolov
open Matrix Polynomial
noncomputable section
variable {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [CommRing R]

def pencil (M : Matrix ι ι R) := (1 + (X : R[X]) • M.map C).det

theorem pencil_linear (M : Matrix ι ι R) : (pencil M).coeff 1 = M.trace :=
  Matrix.coeff_det_one_add_X_smul_one M

def offMatrix (B : Matrix ι κ R) (U : Matrix κ ι R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
  Matrix.fromBlocks 0 B U 0

theorem off_pencil (B : Matrix ι κ R) (U : Matrix κ ι R) :
    pencil (offMatrix B U) = Polynomial.expand R 2 (pencil (-(U * B))) := by
  have ha : (1 + (X : R[X]) • (offMatrix B U).map C) =
      Matrix.fromBlocks 1 ((X : R[X]) • B.map C) ((X : R[X]) • U.map C) 1 := by
    ext i j
    cases i <;> cases j <;> simp [offMatrix,Matrix.one_apply]
  have he (M : Matrix κ κ R[X]) :
      Polynomial.expand R 2 M.det =
        (M.map (Polynomial.expand R 2)).det :=
    RingHom.map_det (Polynomial.expand R 2).toRingHom M
  unfold pencil
  rw [ha,det_fromBlocks_one₁₁,Matrix.smul_mul,Matrix.mul_smul,smul_smul,he]
  congr 1
  ext i j
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.map_apply,Matrix.smul_apply,
    smul_eq_mul,map_add,map_mul,expand_X,expand_C]
  rw [← Matrix.map_mul (f := C)]
  simp [Matrix.one_apply,sq,sub_eq_add_neg]

theorem off_quadratic (B : Matrix ι κ R) (U : Matrix κ ι R) :
    (pencil (offMatrix B U)).coeff 2 = -(U * B).trace := by
  rw [off_pencil,show 2 = 1 * 2 from rfl,
    coeff_expand_mul (by decide : 0 < 2), pencil_linear,trace_neg]

/-- Coefficient of the product of two distinct parameters in a determinant. -/
def detCross (M N : Matrix ι ι R) : R :=
  (pencil (M+N)).coeff 2 - (pencil M).coeff 2 - (pencil N).coeff 2

theorem off_cross (B B' : Matrix ι κ R) (U U' : Matrix κ ι R) :
    detCross (offMatrix B U) (offMatrix B' U') =
      - ((U*B').trace + (U'*B).trace) := by
  have he : offMatrix B U + offMatrix B' U' = offMatrix (B+B') (U+U') := by
    simp [offMatrix,fromBlocks_add]
  rw [detCross,he,off_quadratic,off_quadratic,off_quadratic]
  simp only [Matrix.add_mul,Matrix.mul_add,trace_add]
  abel

end
end Bogomolov

