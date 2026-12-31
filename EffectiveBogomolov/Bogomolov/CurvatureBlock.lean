import Bogomolov.MixedDeterminant
import Bogomolov.SpectralBlock
import Bogomolov.MeanProjection

/-! Pullback of real curvature matrices to the two tangent frames.
The formula uses all real coordinates of each complex band. -/
namespace Bogomolov
open MeasureTheory Module Matrix
open scoped RealInnerProductSpace
noncomputable section
variable {E X ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype ι] [Fintype κ]
    (M : TorusSample E X ι κ) (A B : Finset ι)

def TorusSample.rowBlock (x y : X) : Matrix κ κ ℝ :=
  Matrix.of fun k l => ∑ i ∈ A, ⟪M.b i,M.T x k⟫ * ⟪M.b i,M.T y l⟫

theorem TorusSample.rowBlock_transpose (x y : X) :
    (M.rowBlock A x y)ᵀ = M.rowBlock A y x := by
  ext k l
  simp [rowBlock,mul_comm]

theorem TorusSample.rowBlock_trace (x : X) :
    (M.rowBlock A x x).trace = M.partialTrace A x := by
  simp only [Matrix.trace,diag_apply,rowBlock,Matrix.of_apply,partialTrace,entry,projection]
  exact Finset.sum_comm

theorem TorusSample.trace_pair (x y : X) :
    (M.rowBlock A y x * M.rowBlock B x y).trace =
      ∑ i ∈ A, ∑ j ∈ B, M.entry i j x * M.entry i j y := by
  let a (k l : κ) (i j : ι) := (⟪M.b i,M.T y k⟫ * ⟪M.b i,M.T x l⟫) *
    (⟪M.b j,M.T x l⟫ * ⟪M.b j,M.T y k⟫)
  calc
    _ = ∑ k, ∑ l, ∑ i ∈ A, ∑ j ∈ B, a k l i j := by
      simp only [Matrix.trace,diag_apply,Matrix.mul_apply,rowBlock,Matrix.of_apply,
        Finset.sum_mul_sum,a]
    _ = ∑ i ∈ A, ∑ j ∈ B, ∑ l, ∑ k, a k l i j := by
      simp_rw [← Finset.sum_product' A B]
      rw [Finset.sum_comm, Finset.sum_comm_cycle]
    _ = _ := by
      simp only [entry,projection,Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
      unfold a
      ring

variable [DecidableEq κ]

def TorusSample.curvatureBlock (x y : X) :=
  offMatrix (M.rowBlock A x y) (M.rowBlock A y x)

theorem TorusSample.block_cross (x y : X) :
    detCross (M.curvatureBlock A x y) (M.curvatureBlock B x y) =
      -2 * (∑ i ∈ A, ∑ j ∈ B, M.entry i j x * M.entry i j y) := by
  rw [curvatureBlock,curvatureBlock,off_cross,M.trace_pair,M.trace_pair,
    Finset.sum_comm (s := B) (t := A)]
  have he (i j : ι) : M.entry j i = M.entry i j := by
    funext z
    simp [entry,projection,mul_comm]
  have h : (∑ i ∈ A, ∑ j ∈ B, M.entry j i x * M.entry j i y) =
      ∑ i ∈ A, ∑ j ∈ B, M.entry i j x * M.entry i j y :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [he i j]
  rw [h]
  ring


theorem TorusSample.integrate_blocks (f : E → ℝ) :
    (∫ z : X × X, f (M.p z.1) * f (M.p z.2) *
      detCross (M.curvatureBlock A z.1 z.2) (M.curvatureBlock B z.1 z.2) ∂M.ρ.prod M.ρ) =
        -2 * blockIntegral M A B f := by
  unfold blockIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  simp only [M.block_cross]
  ring

def TorusSample.crossRow (x : X) (u : E) : Matrix Unit κ ℝ :=
  Matrix.of fun _ k => ⟪u,M.T x k⟫

def TorusSample.lineBlock (x : X) (u : E) :=
  offMatrix (M.crossRow x u) (M.crossRow x u)ᵀ

theorem TorusSample.line_cross (x : X) (u v : E) :
    detCross (M.lineBlock x u) (M.lineBlock x v) =
      -2 * ∑ k, ⟪u,M.T x k⟫ * ⟪v,M.T x k⟫ := by
  rw [lineBlock,lineBlock,off_cross]
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Matrix.transpose_apply,crossRow,Matrix.of_apply,
    Fintype.sum_unique,mul_comm (inner ℝ v _) (inner ℝ u _)]
  ring

/-- The averaged off-diagonal determinant recovers the bilinear
form of the actual mean projection, including its sign. -/
theorem TorusSample.mean_by_line (u v : E) :
    - (∫ x, detCross (M.lineBlock x u) (M.lineBlock x v) ∂M.ρ) / 2 =
      ⟪u,M.mean v⟫ := by
  simp_rw [M.line_cross]
  rw [integral_const_mul,M.mean_inner]
  ring

theorem TorusSample.mean_identify (L : E →ₗ[ℝ] E)
    (h : ∀ u v, ⟪u,L v⟫ =
      - (∫ x, detCross (M.lineBlock x u) (M.lineBlock x v) ∂M.ρ) / 2) :
    L = M.mean := by
  apply LinearMap.ext
  intro v
  have he := h (L v - M.mean v) v
  rw [M.mean_by_line] at he
  have hh : ⟪L v - M.mean v,L v - M.mean v⟫ = 0 := by rw [inner_sub_right,he,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hh)

end
end Bogomolov
