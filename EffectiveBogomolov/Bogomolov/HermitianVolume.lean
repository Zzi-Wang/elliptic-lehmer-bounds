import Bogomolov.NewtonDet
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Analysis.InnerProductSpace.Spectrum


/-! On a complex vector space the real determinant of a Hermitian
pencil is the square of its complex determinant. -/
namespace Bogomolov
open Module Polynomial Matrix
noncomputable section

theorem pencil_eval {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (a : R) : (pencil M).eval a = (1 + a • M).det := by
  change (evalRingHom a) (pencil M) = _
  rw [pencil,RingHom.map_det]
  congr 1
  ext i j : 1
  by_cases h : i = j <;> simp [RingHom.mapMatrix_apply,h] <;> exact mul_comm _ _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {T : Module.End ℂ E} (hT : T.IsSymmetric)

def complexVolume : ℝ[X] :=
  ∏ i, (1 + X * C (hT.eigenvalues rfl i))

include hT

theorem complexVolume_zero : (complexVolume hT).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero,complexVolume,eval_prod]
  simp

theorem complexVolume_eval (s : ℝ) :
    (1 + (s : ℂ) • T : Module.End ℂ E).det =
      algebraMap ℝ ℂ ((complexVolume hT).eval s) := by
  rw [← LinearMap.det_toMatrix (hT.eigenvectorBasis rfl).toBasis,map_add,map_smul,
    LinearMap.toMatrix_one,hT.toMatrix_eigenvectorBasis rfl]
  have he (v : Fin (finrank ℂ E) → ℂ) :
      (1 + (s:ℂ) • diagonal v) = diagonal (fun i => 1+(s:ℂ)*v i) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [he,Matrix.det_diagonal,complexVolume,eval_prod,map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eval_add,eval_mul,eval_one,eval_X,eval_C,map_add,map_one,map_mul]
  rfl

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

theorem realVolume_eval (s : ℝ) :
    (1 + s • T.restrictScalars ℝ : Module.End ℝ E).det =
      ((complexVolume hT).eval s)^2 := by
  have he : 1 + s • T.restrictScalars ℝ =
      (1 + (s:ℂ) • T : Module.End ℂ E).restrictScalars ℝ := by
    ext x
    change x + s • T x = x + (s:ℂ) • T x
    exact congrArg (x + ·) (IsScalarTower.algebraMap_smul ℂ s (T x)).symm
  rw [he,LinearMap.det_restrictScalars,complexVolume_eval hT,Algebra.norm_algebraMap,
    Complex.finrank_real_complex]

theorem realVolume_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ E) :
    complexVolume hT ^ 2 = pencil (LinearMap.toMatrix b b (T.restrictScalars ℝ)) := by
  apply Polynomial.funext
  intro s
  rw [eval_pow,pencil_eval,← realVolume_eval hT,← LinearMap.det_toMatrix b,map_add,
    map_smul,LinearMap.toMatrix_one]


theorem realVolume_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ E) :
    (complexVolume hT).coeff 1 = (LinearMap.toMatrix b b (T.restrictScalars ℝ)).trace/2 :=
  pencil_root_first (complexVolume_zero hT) (realVolume_square hT b)

theorem realVolume_cross {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ E) {U : Module.End ℂ E} (hU : U.IsSymmetric) :
    (complexVolume (hT.add hU)).coeff 2 - (complexVolume hT).coeff 2 -
        (complexVolume hU).coeff 2 =
      volumeCross (LinearMap.toMatrix b b (T.restrictScalars ℝ))
        (LinearMap.toMatrix b b (U.restrictScalars ℝ)) := by
  have hh := realVolume_square (hT.add hU) b
  rw [LinearMap.restrictScalars_add,map_add] at hh
  exact (volumeCross_eq_root (complexVolume_zero hT) (complexVolume_zero hU)
    (complexVolume_zero (hT.add hU)) (realVolume_square hT b) (realVolume_square hU b) hh).symm

end
end Bogomolov
