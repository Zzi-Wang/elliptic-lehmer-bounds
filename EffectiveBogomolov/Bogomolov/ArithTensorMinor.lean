import Bogomolov.HilbertRank
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Maximal minors of an external product. Rectangular minors give one
inequality. For the other, use Cramer's rule at two arbitrary pivots,
including the singular ones. -/
open Matrix Module Equiv
open scoped Kronecker
namespace Bogomolov
noncomputable section
variable {I J K L F : Type*} [Field F]

def outerVector (x : I → F) (y : K → F) (z : I × K) := x z.1 * y z.2

def outerFamily (v : J → I → F) (w : L → K → F) (j : J × L) :=
  outerVector (v j.1) (w j.2)

def pivot (v : J → I → F) (a : J → I) : Matrix J J F :=
  Matrix.of (fun i j => v i (a j))

variable [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

theorem pivot_det (v : J → I → F) (a : J → I) : (pivot v a).det = minors v a := by
  rw [← Matrix.det_transpose]; rfl

theorem rectangular_minor (v : J → I → F) (w : L → K → F) (a : J → I) (b : L → K) :
    minors (outerFamily v w) (fun p => (a p.1,b p.2)) =
      (minors v a)^(Fintype.card L) * (minors w b)^(Fintype.card J) := by
  rw [← pivot_det,← pivot_det,← pivot_det,← Matrix.det_kronecker]
  rfl

theorem pivot_adjugate_entry (v : J → I → F) (a : J → I) (i : J) (x : I) :
    (∑ j, (pivot v a).adjugate i j * v j x) =
      minors v (Function.update a i x) := by
  change ((pivot v a).adjugate *ᵥ (fun j => v j x)) i = _
  rw [← Matrix.cramer_eq_adjugate_mulVec,Matrix.cramer_apply,← pivot_det]
  congr 1
  ext j k
  by_cases h : k = i <;> simp [pivot,h]

theorem outer_minor_identity (v : J → I → F) (w : L → K → F)
    (a : J → I) (b : L → K) (p : J × L → I × K) :
    (minors v a)^((Fintype.card J-1)*Fintype.card L) *
      (minors w b)^((Fintype.card L-1)*Fintype.card J) * minors (outerFamily v w) p =
    (Matrix.of fun i j : J × L =>
      minors v (Function.update a i.1 (p j).1) *
      minors w (Function.update b i.2 (p j).2)).det := by
  let A := (pivot v a).adjugate
  let B := (pivot w b).adjugate
  have h : (A ⊗ₖ B) * pivot (outerFamily v w) p =
      Matrix.of (fun i j : J × L =>
        minors v (Function.update a i.1 (p j).1) *
        minors w (Function.update b i.2 (p j).2)) := by
    ext i j
    rw [Matrix.mul_apply,Matrix.of_apply,← pivot_adjugate_entry,← pivot_adjugate_entry,
      Fintype.sum_prod_type,Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    change A i.1 k * B i.2 l * (v k (p j).1 * w l (p j).2) =
      A i.1 k * v k (p j).1 * (B i.2 l * w l (p j).2)
    ring
  rw [← h,Matrix.det_mul,Matrix.det_kronecker]
  simp only [A,B,Matrix.det_adjugate,pivot_det,pow_mul]

omit [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L] in
theorem outerVector_ne {x : I → F} {y : K → F} (hx : x ≠ 0) (hy : y ≠ 0) :
    outerVector x y ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  exact Function.ne_iff.mpr ⟨(i,j),mul_ne_zero hi hj⟩

theorem independent_of_minors {v : J → I → F} (hv : minors v ≠ 0) :
    LinearIndependent F v := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hv
  apply LinearIndependent.of_comp (LinearMap.funLeft F F a)
  let A := (pivot v a)ᵀ
  have he : A.col = LinearMap.funLeft F F a ∘ v := rfl
  have hn : A.det ≠ 0 := by rw [show A = (pivot v a)ᵀ from rfl,Matrix.det_transpose,pivot_det]; exact ha
  rw [← he]
  exact Matrix.linearIndependent_col_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))

theorem outerFamily_independent [Fintype I] [Fintype K] {v : J → I → F} {w : L → K → F}
    (hv : LinearIndependent F v) (hw : LinearIndependent F w) :
    LinearIndependent F (outerFamily v w) := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp (minors_nonzero hv)
  obtain ⟨b,hb⟩ := Function.ne_iff.mp (minors_nonzero hw)
  apply independent_of_minors
  refine Function.ne_iff.mpr ⟨fun p => (a p.1,b p.2), ?_⟩
  rw [rectangular_minor]
  exact mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)

end
end Bogomolov
