import Bogomolov.MetricGramDerivative
import Bogomolov.GeoTanTracePair

/-! Traces measured by the first variation, in the ambient space
and on an arbitrary integral cycle. The varying tangent frames need
only be measurable. -/

open Set Module MeasureTheory LinearMap
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E X ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ] [DecidableEq κ]
    (U : Module.End ℝ E)

omit [DecidableEq κ] [FiniteDimensional ℝ E] in
theorem metricGramMatrix_trace (T : κ → E) :
    (metricGramMatrix U T).trace = ∑ k, ‖U (T k)‖^2 := by
  rw [Matrix.trace]
  exact Finset.sum_congr rfl fun k _ => real_inner_self_eq_norm_sq _

theorem metricGramPencil_ambient_deriv (w : OrthonormalBasis κ ℝ E) :
    HasDerivAt (metricGramPencil U w) (geoSquareTrace U / 2) 0 := by
  refine (metricGramPencil_deriv_zero U w).congr_deriv ?_
  rw [metricGramMatrix_trace,geoSquareTrace,trace_eq_sum_inner _ w]
  simp only [mul_apply_eq_comp,adjoint_inner_right,real_inner_self_eq_norm_sq]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] (M : TorusSample E X ι κ)

omit [DecidableEq κ] in
theorem metricGramMatrix_integral :
    (∫ x, (metricGramMatrix U (M.T x)).trace ∂M.ρ) =
      trace ℝ E (M.mean * (adjoint U * U)) := by
  rw [← mul_assoc,trace_mul_comm ℝ _ U,trace_eq_sum_inner _ M.b]
  simp_rw [mul_apply_eq_comp,← adjoint_inner_left U,M.mean_quadratic]
  rw [← integral_finsetSum _ (fun i _ => M.square_integrable (adjoint U (M.b i)))]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [metricGramMatrix_trace,Finset.sum_comm]
  simp only [adjoint_inner_left,M.b.sum_sq_inner_right]

theorem metricGramPencil_sample_deriv :
    HasDerivAt (fun t => ∫ x, metricGramPencil U (M.T x) t ∂M.ρ)
      (trace ℝ E (M.mean * (adjoint U * U)) / 2) 0 := by
  rw [← metricGramMatrix_integral]
  exact metricGramPencil_integral_deriv U M.hT M.ortho

end
end Bogomolov
