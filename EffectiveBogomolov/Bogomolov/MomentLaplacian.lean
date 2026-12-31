import Bogomolov.MomentProjection
import Bogomolov.MetricMixedHessian

/-! The projected Laplacian in the sampled frame has the same
trace as the second derivative on the actual tangent plane. -/
open Set Module MeasureTheory Filter Topology
open scoped RealInnerProductSpace Gradient
namespace Bogomolov
noncomputable section

variable {E X ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype ι] [Fintype κ]
    (M : TorusSample E X ι κ) {f : E → ℝ}

theorem TorusSample.moment_laplace (hf : Trig M.periods f) {x : X}
    (ho : Orthonormal ℝ (M.T x)) :
    M.tangentLaplacian f x =
      geoProjTrace (M.plane x) (fderiv ℝ (∇ f) (M.p x)) := by
  have hh : ContDiff ℝ 2 f := hf.smooth.of_le (by simp)
  rw [M.laplacian_expansion,Finset.sum_comm,geoProjTrace_sum M.b]
  apply Finset.sum_congr rfl
  intro j _
  rw [← M.b.sum_inner_mul_inner]
  apply Finset.sum_congr rfl
  intro i _
  have h₁ : M.entry i j x = ⟪(M.plane x).starProjection (M.b j),M.b i⟫ := by
    rw [M.projection_on_plane ho]
    rw [real_inner_comm]
    simp only [TorusSample.entry,projection,TorusSample.tangentProjection,inner_sum,
      real_inner_smul_right]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h₁,geoGradient_derivative hh]
  exact congrArg (⟪(M.plane x).starProjection (M.b j),M.b i⟫ * ·) (metricHessian_apply hh (M.p x) (M.b i) (M.b j))

end
end Bogomolov
