import Bogomolov.MetricStokes

/-! Local intersections with a vertical metric on a self-product.
The local metric has weight φ and the other two slots carry curvature
matrices. The 2r−2 remaining factors are the fixed volume forms on
the two copies. The mixed volume definition retains precisely the
part with one slot on each side. -/

open MeasureTheory Matrix Real
namespace Bogomolov
noncomputable section

def metricProductWeight {E : Type*} (f g : E → ℝ) (z : E × E) := f z.1 * g z.2

variable {E X ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype ι] [Fintype κ]
    (M : TorusSample E X ι κ) (D r : ℝ) (A B : Finset ι)

def TorusSample.verticalWeight (f g : E → ℝ) (x y : X) :=
  metricProductWeight f g (M.p x,M.p y)

def TorusSample.tangentCross (f g : E → ℝ) (x y : X) : Matrix κ κ ℝ :=
  Matrix.of fun i j => direction (M.T x i) f (M.p x) * direction (M.T y j) g (M.p y)

/-- Real Hessian divided by π, before taking its invariant part under
the complex structure. For the mixed slot against a diagonal class,
only the two diagonal traces enter. -/
def TorusSample.verticalHessian (f g : E → ℝ) (x y : X) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ :=
  (1/π:ℝ) • Matrix.fromBlocks
    (g (M.p y) • M.tangentHessian f x) (M.tangentCross f g x y)
    (M.tangentCross f g x y)ᵀ (f (M.p x) • M.tangentHessian g y)

variable [DecidableEq κ]

def standardSquare (X κ : Type*) [DecidableEq κ] (_ _ : X) :
    Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ :=
  Matrix.fromBlocks 1 0 0 1

def TorusSample.verticalLocal (φ : X → X → ℝ)
    (U V : X → X → Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ) :=
  D^2 / r^2 * ∫ z : X × X, φ z.1 z.2 * mixedSlot (U z.1 z.2) (V z.1 z.2) ∂M.ρ.prod M.ρ

theorem TorusSample.verticalLocal_zero (U V : X → X → Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ) :
    M.verticalLocal D r (fun _ _ => 0) U V = 0 := by
  simp [verticalLocal]

theorem TorusSample.verticalLocal_scale (φ : X → X → ℝ)
    (U V : X → X → Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ) (a : ℝ) :
    M.verticalLocal D r (fun x y => a * φ x y) U V = a * M.verticalLocal D r φ U V := by
  unfold verticalLocal
  simp_rw [mul_assoc a]
  rw [integral_const_mul,mul_left_comm]

theorem TorusSample.verticalLocal_block (f : E → ℝ) :
    M.verticalLocal D r (M.verticalWeight f f) (M.curvatureBlock A) (M.curvatureBlock B) =
      -(D^2/r^2) * blockIntegral M A B f := by
  simp only [verticalLocal,verticalWeight,metricProductWeight,M.mixed_off,mul_neg,
    integral_neg,neg_mul,blockIntegral]

theorem TorusSample.verticalLocal_sided (φ : X → X → ℝ) :
    M.verticalLocal D r φ (M.diagonalBlock A) (M.diagonalBlock B) =
      D^2/(4*r^2) * ∫ z : X × X, φ z.1 z.2 *
        (M.partialTrace A z.1 * M.partialTrace B z.2 +
         M.partialTrace B z.1 * M.partialTrace A z.2) ∂M.ρ.prod M.ρ := by
  unfold verticalLocal
  simp_rw [M.mixed_axis,← mul_div_assoc]
  rw [integral_div]
  ring

theorem TorusSample.verticalLocal_diagonal (f : E → ℝ)
    (hn : (Fintype.card κ:ℝ) = 2*r) (hr : 0 < r) :
    M.verticalLocal D r (M.verticalWeight f f) (standardSquare X κ) (M.diagonalBlock B) =
      D^2/(2*r) * diagonalIntegral M B f := by
  unfold verticalLocal diagonalIntegral verticalWeight metricProductWeight standardSquare
  simp_rw [M.mixed_standard,hn,← mul_div_assoc,mul_left_comm _ (2*r)]
  rw [integral_div,integral_const_mul]
  field_simp
  ring

theorem TorusSample.verticalLocal_centred {f : E → ℝ}
    (hn : (Fintype.card κ:ℝ) = 2*r) (hr : 0 < r) (hf : Trig M.periods f)
    (h₀ : (∫ x, f (M.p x) ∂M.ρ) = 0) :
    M.verticalLocal D r (M.verticalWeight f f) (standardSquare X κ) (M.diagonalBlock B) = 0 := by
  rw [M.verticalLocal_diagonal D r B f hn hr,diagonalIntegral_zero M B hf h₀,mul_zero]

theorem TorusSample.verticalLocal_skew (φ : X → X → ℝ) :
    M.verticalLocal D r φ (M.diagonalBlock A) (M.curvatureBlock B) = 0 := by
  simp [verticalLocal,diagonalBlock,curvatureBlock,mixedSlot_cross]

theorem TorusSample.verticalHessian_axis (f g : E → ℝ) (x y : X) :
    mixedSlot (M.verticalHessian f g x y) (M.diagonalBlock B x y) =
      (g (M.p y) * M.tangentLaplacian f x * M.partialTrace B y +
       M.partialTrace B x * (f (M.p x) * M.tangentLaplacian g y)) / (4*π) := by
  simp only [verticalHessian,diagonalBlock,fromBlocks_smul,mixedSlot_block,M.rowBlock_trace,
    trace_smul,smul_eq_mul,tangentLaplacian,Matrix.mul_zero,Matrix.zero_mul,trace_zero]
  ring

end
end Bogomolov
