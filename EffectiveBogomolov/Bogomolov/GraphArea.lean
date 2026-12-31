import Bogomolov.ChartDensity
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Topology.Instances.Matrix

open MeasureTheory Filter Topology Metric Module Set
open scoped ENNReal RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E W : Type*} [NormedAddCommGroup E] [NormedAddCommGroup W]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

def areaFactor (φ : W → E) (u : W) :=
  Real.sqrt (Matrix.gram ℝ (fun i => fderiv ℝ φ u (stdOrthonormalBasis ℝ W i))).det

theorem areaFactor_continuous {φ : W → E} (hφ : ContDiff ℝ 1 φ) :
    Continuous (areaFactor φ) := by
  have hd := hφ.continuous_fderiv one_ne_zero
  unfold areaFactor
  apply Continuous.sqrt
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [Matrix.gram_apply]
  fun_prop

theorem areaFactor_at_isometry {φ : W → E} (L : W →ₗᵢ[ℝ] E)
    (hd : HasFDerivAt φ L.toContinuousLinearMap 0) :
    areaFactor φ 0 = 1 := by
  let b := stdOrthonormalBasis ℝ W
  have he : Matrix.gram ℝ (fun i => fderiv ℝ φ 0 (b i)) = 1 := by
    ext i j
    rw [Matrix.gram_apply,hd.fderiv,LinearIsometry.coe_toContinuousLinearMap,
      L.inner_map_map, Matrix.one_apply]
    exact (orthonormal_iff_ite.mp b.orthonormal) i j
  unfold areaFactor
  rw [he,Matrix.det_one,Real.sqrt_one]

omit [FiniteDimensional ℝ W] in
theorem graph_distance {φ : W → E} (L : W →ₗᵢ[ℝ] E)
    (ho : ∀ u, ⟪L u, φ u - φ 0 - L u⟫ = 0) (u : W) :
    ‖u‖ ≤ ‖φ u - φ 0‖ := by
  have hh := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (ho u)
  rw [add_sub_cancel, L.norm_map] at hh
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq,sq,hh]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

variable [MeasurableSpace W] [BorelSpace W] [Nontrivial W]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {σ : Measure E} [IsFiniteMeasureOnCompacts σ] {d : ℕ}

/-- A chart identity of measures, using the area element from the Gram
determinant. Only the restriction to a neighbourhood of the point is used. -/
theorem regular_of_graph (dim : finrank ℝ W = 2*d)
    {φ : W → E} (L : W →ₗᵢ[ℝ] E) (hφ : ContDiff ℝ 1 φ)
    (hd : HasFDerivAt φ L.toContinuousLinearMap 0)
    (ho : ∀ u, ⟪L u, φ u - φ 0 - L u⟫ = 0)
    {U : Set E} (hu : U ∈ 𝓝 (φ 0))
    (chart : σ.restrict U =
      ((volume.withDensity (fun u => ENNReal.ofReal (areaFactor φ u))).map φ).restrict U) :
    RegularDensity σ d (φ 0) := by
  refine density_of_chart dim hd hφ.continuous.measurable (graph_distance L ho)
    (areaFactor_continuous hφ).continuousAt (areaFactor_at_isometry L hd) ?_
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)] with r hr
  have hsub : ball (φ 0) r ⊆ U := (ball_subset_ball (show r ≤ ε from le_of_lt hr)).trans he
  have h := congrArg (fun m : Measure E => m (ball (φ 0) r)) chart
  simp only [Measure.restrict_apply measurableSet_ball,inter_eq_self_of_subset_left hsub,
    Measure.map_apply hφ.continuous.measurable measurableSet_ball,
    withDensity_apply _ (hφ.continuous.measurable measurableSet_ball)] at h
  exact h

end
end Bogomolov
