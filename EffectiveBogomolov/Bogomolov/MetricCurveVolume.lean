import Bogomolov.MetricDiskUpper
import Bogomolov.GeoTanSectionMean

/-! Mass and integrability of the linear variation of the curvature on
a periodic curve. The normalization here uses the full geometric mass
of the cycle, as required for a Hilbert determinant. -/

open Set Filter Topology Module MeasureTheory
open scoped RealInnerProductSpace Gradient ENNReal
namespace Bogomolov
noncomputable section

variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    (he : GeoHermitian H.toKummerPresentation e) {S : Set A} (hs : IntegralProper P S)
    {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    (hp : ∀ g ∈ geoPeriods H e, ∀ x, F (g+x) = F x)

def metricCellMeasure (S : Set A) := (geoCycleMeasure H e S).restrict (geoCell H e)

theorem metricCellMeasure_finite (hs : IntegralProper P S) :
    IsFiniteMeasure (metricCellMeasure H e S) := by
  constructor
  rw [metricCellMeasure,Measure.restrict_apply_univ]
  exact lt_top_iff_ne_top.mpr (geoCycle_cell_finite H e hs)

theorem metricCellMeasure_mass (hd : dimension P S = 1) :
    (metricCellMeasure H e S).real univ = geoMass H e S := by
  rw [geoMass,hd,Nat.factorial_one,Nat.cast_one,one_mul,metricCellMeasure,Measure.real_def,
    Measure.restrict_apply_univ,Measure.real_def]

include hs in
theorem metricCellMeasure_regular :
    ∀ᵐ x ∂metricCellMeasure H e S, geoUniform H e x ∈ geoRegular P S :=
  ae_restrict_of_ae ((geoCycle_regular_ae H e hs).mono fun _ h => geoRegularOpen_subset P S h)

include hs in
theorem metricCellMeasure_mem :
    ∀ᵐ x ∂metricCellMeasure H e S, x ∈ geoCell H e ∩ geoPeriodicLift H e S :=
  (ae_restrict_mem (geoCell_measurable H e)).and (ae_restrict_of_ae (geoCycle_mem H e hs.closed))

include hs in
theorem metricCellMeasure_integrable {V : Type*} [NormedAddCommGroup V] {w : E → V}
    (hw : Continuous w) : Integrable w (metricCellMeasure H e S) := by
  have _ := FiniteDimensional.proper_real E
  have _ := geoCycle_finite_compacts H e hs
  exact (hw.continuousOn.integrableOn_compact (geoCell_bounded H e).isCompact_closure).mono_set
    subset_closure

include hs in
theorem metricCellMeasure_bound {V : Type*} [NormedAddCommGroup V] {w : E → V}
    (hw : Continuous w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂metricCellMeasure H e S, ‖w x‖ ≤ C := by
  have _ := FiniteDimensional.proper_real E
  obtain ⟨C,hC⟩ := (geoCell_bounded H e).isCompact_closure.exists_bound_of_continuousOn
    hw.continuousOn
  exact ⟨max C 0,le_max_right _ _,(metricCellMeasure_mem H e hs).mono fun x hx =>
    (hC x (subset_closure hx.1)).trans (le_max_left _ _)⟩

include hs hF in
theorem metricCurve_laplacian_integrable :
    Integrable (geoTangentialDiv H e S (∇ F)) (metricCellMeasure H e S) := by
  have hv := geoGradient_smooth hF
  have hi := metricCellMeasure_integrable H e hs (hv.continuous_fderiv one_ne_zero)
  exact (hi.norm.const_mul (finrank ℝ E : ℝ)).mono'
    (geoTangentialDiv_aemeasurable H e hs hv).restrict
    (ae_of_all _ (geoTangentialDiv_bound H e S (∇ F)))

include hs hF in
theorem metricCurveCurvature_integrable (t : ℝ) :
    Integrable (metricCurveCurvature H e S F t) (metricCellMeasure H e S) := by
  have _ := metricCellMeasure_finite H e hs
  exact (integrable_const (1:ℝ)).add
    (((metricCurve_laplacian_integrable H e hs hF).div_const _).const_mul t)

include he hs hF hp in
theorem metricCurveCurvature_total (t : ℝ) :
    (∫ x, metricCurveCurvature H e S F t x ∂metricCellMeasure H e S) =
      (metricCellMeasure H e S).real univ := by
  have _ := metricCellMeasure_finite H e hs
  have hv : ∀ g : geoPeriods H e, ∀ x, ∇ F (g.val+x) = ∇ F x := by
    intro g x
    exact congrArg (InnerProductSpace.toDual ℝ E).symm
      (geo_fderiv_periodic (hF.differentiable (by simp)) hp g.val g.prop x)
  have hz : (∫ x, geoTangentialDiv H e S (∇ F) x ∂metricCellMeasure H e S) = 0 :=
    geo_period_stokes H e he hs (geoGradient_smooth hF) hv
  rw [show metricCurveCurvature H e S F t =
    fun x => 1 + t * (geoTangentialDiv H e S (∇ F) x/(2*Real.pi)) from rfl,
    integral_add (integrable_const _) (((metricCurve_laplacian_integrable H e hs hF).div_const
      (2*Real.pi)).const_mul t),integral_const,smul_eq_mul,mul_one,integral_const_mul,
    integral_div,hz,zero_div,mul_zero,add_zero]

include hs hF in
theorem metricCurveCurvature_radius :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ →
      ∀ᵐ x ∂metricCellMeasure H e S, 0 < metricCurveCurvature H e S F t x := by
  obtain ⟨C,hC,h⟩ := metricCellMeasure_bound H e hs
    ((geoGradient_smooth hF).continuous_fderiv one_ne_zero)
  let a := (finrank ℝ E:ℝ)*C/(2*Real.pi)
  have ha : 0 ≤ a := by unfold a; positivity
  refine ⟨1/(a+1),by positivity,fun t ht => ?_⟩
  filter_upwards [h] with x hx
  have hb : |geoTangentialDiv H e S (∇ F) x / (2*Real.pi)| ≤ a := by
    rw [abs_div,abs_of_pos (show 0 < (2:ℝ)*Real.pi by positivity),← Real.norm_eq_abs]
    exact div_le_div_of_nonneg_right
      ((geoTangentialDiv_bound H e S (∇ F) x).trans
        (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))) (by positivity)
  have hc : |t * (geoTangentialDiv H e S (∇ F) x / (2*Real.pi))| < 1 := by
    rw [abs_mul]
    apply lt_of_le_of_lt (mul_le_mul ht hb (abs_nonneg _) (by positivity))
    rw [one_div,inv_mul_lt_iff₀ (by positivity)]
    linarith
  unfold metricCurveCurvature
  linarith [(abs_lt.mp hc).1]

end
end Bogomolov
