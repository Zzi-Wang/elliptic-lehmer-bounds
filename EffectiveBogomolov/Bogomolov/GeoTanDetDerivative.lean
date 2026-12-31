import Bogomolov.GeoTanAreaIntegral
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
/-! Directional calculus for real determinants. In particular two
matrix curves with the same first jet have the same derivative of
their determinant. -/
namespace Bogomolov
open Set Filter Topology Module Matrix
open scoped ContDiff RealInnerProductSpace
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def geoDetDelta (M : Matrix I I ℝ) (N : I → I → ℝ) :=
  ∑ σ : Equiv.Perm I, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    ∑ i : I, (∏ j ∈ Finset.univ.erase i, M (σ j) j) * N (σ i) i

theorem geo_det_curve {M : ℝ → Matrix I I ℝ} {N : I → I → ℝ}
    (h : ∀ i j, HasDerivAt (fun t => M t i j) (N i j) 0) :
    HasDerivAt (fun t => (M t).det) (geoDetDelta (M 0) N) 0 := by
  simp only [Matrix.det_apply',geoDetDelta]
  apply HasDerivAt.fun_sum
  intro σ _
  exact (HasDerivAt.fun_finsetProd (f := fun i t => M t (σ i) i)
    (f' := fun i => N (σ i) i) (u := Finset.univ) (fun i _ => h _ _)).const_mul _

theorem geo_det_initial (A : Matrix I I ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • A).det) A.trace 0 := by
  let q := (1 + (Polynomial.X : Polynomial ℝ) • A.map Polynomial.C).det.divX.divX
  have he : (fun t : ℝ => (1 + t • A).det) = fun t => 1 + A.trace*t + q.eval t * t^2 :=
    funext fun t => Matrix.det_one_add_smul t A
  rw [he]
  have h := (((hasDerivAt_id' (0:ℝ)).const_mul A.trace).const_add 1).fun_add
    ((q.hasDerivAt 0).fun_mul ((hasDerivAt_id' (0:ℝ)).pow 2))
  exact h.congr_deriv (by norm_num)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem geo_det_direction [FiniteDimensional ℝ W] (A : W →ₗ[ℝ] W) :
    HasDerivAt (fun t : ℝ => LinearMap.det (LinearMap.id + t • A))
      (LinearMap.trace ℝ W A) 0 := by
  let b := finBasis ℝ W
  simp only [← LinearMap.det_toMatrix b,map_add,map_smul,LinearMap.toMatrix_id,
    LinearMap.trace_eq_matrix_trace ℝ b A]
  exact geo_det_initial _

omit [Fintype I] in
theorem geo_product_smooth {x : W} {f : I → W → ℝ} {n : ℕ∞ω}
    (hf : ∀ i, ContDiffAt ℝ n (f i) x) (t : Finset I) :
    ContDiffAt ℝ n (fun z => ∏ i ∈ t, f i z) x := by
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiffAt_const
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i).mul ih

theorem geo_det_smooth {x : W} {M : W → Matrix I I ℝ} {n : ℕ∞ω}
    (h : ∀ i j, ContDiffAt ℝ n (fun y => M y i j) x) :
    ContDiffAt ℝ n (fun y => (M y).det) x := by
  simp only [Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  exact contDiffAt_const.mul
    (geo_product_smooth (f := fun i y => M y (σ i) i) (fun _ => h _ _) _)

end
end Bogomolov