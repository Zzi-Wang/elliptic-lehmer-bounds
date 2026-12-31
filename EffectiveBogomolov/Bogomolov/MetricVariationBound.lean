import Bogomolov.MetricGaugeTest

/-! Uniform size of the two variations in the weighted curve
inequality. The midpoint curvature is a positive measure of the
original degree. -/

open Set Filter Topology Module MeasureTheory NumberField
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {A E X I F : Type*} [Field F] [Fintype I] [DecidableEq I]
    [AddCommGroup A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P : X → I → F} {τ : F →+* ℂ} (D : MetricCurvePlace P τ A E)

theorem MetricCurvePlace.midpoint (t : ℝ) :
    D.variation t = t * ∫ x, D.test x *
      metricCurveCurvature D.model D.axes D.locus D.test (t/2) x
        ∂metricCellMeasure D.model D.axes D.locus := by
  rw [metricCurveCurvature_test D.model D.axes D.proper D.test D.smooth,
    MetricCurvePlace.variation,metricCurveVariation]
  ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem MetricCurvePlace.hermitian :
    GeoHermitian D.model.toKummerPresentation D.axes := by
  intro u
  rw [← canonicalRotation_apply D.model D.lift D.axes D.inner,LinearIsometryEquiv.norm_map]

theorem MetricCurvePlace.bound {t B : ℝ} (ht : D.nonneg t)
    (hb : ∀ x, |D.test x| ≤ B) :
    |D.variation t| ≤ geoMass D.model D.axes D.locus * (|t| * B) := by
  let μ := metricCellMeasure D.model D.axes D.locus
  let k := metricCurveCurvature D.model D.axes D.locus D.test (t/2)
  have hn : ∀ᵐ x ∂μ, 0 ≤ k x := metricCurveCurvature_segment D.model D.axes D.test ht
    (mem_uIcc.mpr (by rcases le_total 0 t with h|h
                      · exact Or.inl ⟨by linarith,by linarith⟩
                      · exact Or.inr ⟨by linarith,by linarith⟩))
  have hk : Integrable k μ := metricCurveCurvature_integrable D.model D.axes D.proper D.smooth _
  have hi : ∀ᵐ x ∂μ, ‖D.test x * k x‖ ≤ B * k x := by
    filter_upwards [hn] with x hx
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_right (hb x) hx
  have h := norm_integral_le_of_norm_le (hk.const_mul B) hi
  have he : (∫ x, k x ∂μ) = geoMass D.model D.axes D.locus :=
    (metricCurveCurvature_total D.model D.axes D.hermitian D.proper D.smooth D.periodic _).trans
      (metricCellMeasure_mass D.model D.axes D.dim)
  rw [integral_const_mul,he,Real.norm_eq_abs] at h
  rw [D.midpoint,abs_mul]
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg t)).trans_eq (by ring)

section
variable {K Y : Type*} [Field K] [NumberField K] {S : Set Y} {R : Y → I → F}
    (hr : ∀ x, R x ≠ 0) {L : SectionFamily Y F} (hl : sectionFamily R hr = L)
    {υ : InfinitePlace K → F →+* ℂ}
    {A E : InfinitePlace K → Type*}
    [∀ v, AddCommGroup (A v)] [∀ v, NormedAddCommGroup (E v)]
    [∀ v, InnerProductSpace ℝ (E v)] [∀ v, FiniteDimensional ℝ (E v)]
    [∀ v, MeasurableSpace (E v)] [∀ v, BorelSpace (E v)]
    (D : ∀ v, MetricCurvePlace (arith_slice R S) (υ v) (A v) (E v))
    (hm : ∀ v, geoMass (D v).model (D v).axes (D v).locus =
      (projectiveDegree (D v).coords (D v).locus : ℝ))

include hl hm in
theorem metricGaugeSystem_bound {t B : ℝ} (ht : ∀ v, (D v).nonneg t)
    (hb : ∀ v x, |(D v).test x| ≤ B) :
    |archMean (fun v => (D v).variation t)| ≤ (L.degree S:ℝ) * (|t| * B) := by
  refine archMean_bound fun v => ((D v).bound (ht v) (hb v)).trans_eq ?_
  rw [hm,(D v).image.degree_eq,slice_degree,← hl,sectionFamily_degree]

end
end
end Bogomolov
