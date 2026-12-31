import Bogomolov.MetricFrame
import Bogomolov.MetricExtLinear

/-! Geometric pairing for the self-product in the two open slots.
All coefficients here are mixed volumes of the curvature matrices,
averaged with the normalized weights of the number field. -/

open NumberField MeasureTheory Matrix
namespace Bogomolov
noncomputable section

inductive MetricSlot (ι : Type*) where
  | standard
  | axis (i : ι)
  | off (i : ι)

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ]

theorem metric_volume_symm (A B : Matrix κ κ ℝ) : volumeCross A B = volumeCross B A := by
  unfold volumeCross detCross
  rw [add_comm A B]
  ring

theorem metric_mixed_symm (A B : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ) :
    mixedSlot A B = mixedSlot B A := by
  rw [mixedSlot,mixedSlot,metric_volume_symm A B,metric_volume_symm A.toBlocks₁₁,
    metric_volume_symm A.toBlocks₂₂]

abbrev SquareCurvature (X κ : Type*) := X → X → Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ

variable {E X K : Type*} [Field K] [NumberField K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [Fintype ι]
    (N : TorusSample E X ι κ) (M : InfinitePlace K → TorusSample E X ι κ)
    (q : ι → ℝ) (D r : ℝ)

def TorusSample.slotMatrix : MetricSlot ι → SquareCurvature X κ
  | .standard => standardSquare X κ
  | .axis i => N.diagonalBlock (band q i)
  | .off i => N.curvatureBlock (band q i)

theorem TorusSample.verticalLocal_symm (φ : X → X → ℝ) (U V : SquareCurvature X κ) :
    N.verticalLocal D r φ U V = N.verticalLocal D r φ V U := by
  unfold verticalLocal
  apply congrArg (fun t : ℝ => D^2/r^2 * t)
  exact integral_congr_ae (ae_of_all _ fun z =>
    congrArg (φ z.1 z.2 * ·) (metric_mixed_symm _ _))

theorem archVertical_symm (F : InfinitePlace K → E → ℝ)
    (U V : InfinitePlace K → SquareCurvature X κ) :
    archVertical M D r F U V = archVertical M D r F V U := by
  unfold archVertical
  exact congrArg archMean (funext fun v => (M v).verticalLocal_symm D r _ _ _)

omit [DecidableEq κ] in
theorem TorusSample.diagonal_constant (B : Finset ι) :
    diagonalIntegral N B (fun _ => 1) = 2 * ∫ x, N.partialTrace B x ∂N.ρ := by
  let t := N.partialTrace B
  have h := trace_integrable N B
  have hi : Integrable (fun _ : X => (1:ℝ)) N.ρ := integrable_const _
  unfold diagonalIntegral
  have he (z : X × X) : (1:ℝ)*1*(N.partialTrace B z.1 + N.partialTrace B z.2) =
      t z.1 * 1 + 1 * t z.2 := by simp [t]
  simp_rw [he]
  rw [integral_add (h.mul_prod hi) (hi.mul_prod h),
    integral_prod_mul (N.partialTrace B) (fun _ => 1),
    integral_prod_mul (fun _ => 1) (N.partialTrace B)]
  simp [two_mul]

def squareGeometric (a b : MetricSlot ι) :=
  archVertical M D r (fun _ _ => 1)
    (fun v => (M v).slotMatrix q a) (fun v => (M v).slotMatrix q b)

theorem squareGeometric_symm (a b : MetricSlot ι) :
    squareGeometric M q D r a b = squareGeometric M q D r b a :=
  archVertical_symm M D r _ _ _

theorem squareGeometric_skew (j : ι) :
    squareGeometric M q D r .standard (.off j) = 0 := by
  unfold squareGeometric archVertical
  simp only [TorusSample.verticalLocal,TorusSample.slotMatrix,standardSquare,
    TorusSample.curvatureBlock,mixedSlot_cross,mul_zero,integral_zero,archMean_const]

theorem squareGeometric_mixed (i j : ι) :
    squareGeometric M q D r (.off i) (.axis j) = 0 := by
  rw [squareGeometric_symm]
  exact archVertical_skew M D r (band q j) (band q i) _

theorem squareGeometric_block (i j : ι) :
    squareGeometric M q D r (.off i) (.off j) =
      -(D^2/r^2) * ∑ v, archWeight v * blockIntegral (M v) (band q i) (band q j)
        (fun _ => 1) :=
  archVertical_block M D r _ _ _

theorem squareGeometric_diagonal [DecidableEq ι]
    (hn : (Fintype.card κ:ℝ) = 2*r) (hr : 0 < r)
    (hQ : ∀ v, MeanDiagonal (M v).b (M v).ρ (M v).T q) (j : ι) :
    squareGeometric M q D r .standard (.axis j) = 2*D*bandDegree q D r j := by
  change archVertical M D r (fun _ _ => 1) (fun _ => standardSquare X κ)
    (fun v => (M v).diagonalBlock (band q j)) = _
  rw [archVertical_diagonal M D r _ _ hn hr]
  have h (v : InfinitePlace K) :
      diagonalIntegral (M v) (band q j) (fun _ => 1) = 2 * ((band q j).card * q j) := by
    rw [(M v).diagonal_constant,partialTrace_mean _ _ (hQ v) (fun _ hk => band_eq q hk)]
  simp_rw [h]
  rw [← Finset.sum_mul,archWeight_sum,bandDegree]
  ring

end
end Bogomolov
