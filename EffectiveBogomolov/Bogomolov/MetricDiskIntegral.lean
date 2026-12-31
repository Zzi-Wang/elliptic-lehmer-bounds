import Bogomolov.MetricDiskWeight

/-! A sufficiently small unit tangent disc contributes at most one
period of the integral of any nonnegative periodic continuous weight. -/

open Set Filter Topology Metric Module MeasureTheory
namespace Bogomolov
noncomputable section

variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    {S : Set A} (hs : IntegralProper P S) (hd : dimension P S = 1)
    {γ : ℂ → E} {L : ℂ →ₗᵢ[ℝ] E}

include hs hd in
theorem metricDisk_lifted_integral (hγ : AnalyticAt ℝ γ 0)
    (hL : HasStrictFDerivAt γ L.toContinuousLinearMap 0)
    (hm : ∀ᶠ z in 𝓝 0, γ z ∈ geoPeriodicLift H e S) :
    ∃ U ∈ 𝓝 0, ∀ R : ℝ, closedBall (0:ℂ) R ⊆ U →
      ∀ w : E → ℝ, Continuous w → (∀ x, 0 ≤ w x) →
      (∀ g ∈ geoPeriods H e, ∀ x, w (g+x) = w x) →
      (∫ z in closedBall (0:ℂ) R, areaFactor γ z * w (γ z)) ≤
        ∫ x in geoCell H e, w x ∂geoCycleMeasure H e S := by
  obtain ⟨r,hr,hball⟩ := geoUniform_injective_radius H e
  obtain ⟨V,hV,hi⟩ := metricDisk_inj hL
  have hk : Function.Injective (fderiv ℝ γ 0) := by rw [hL.hasFDerivAt.fderiv]; exact L.injective
  have hnear := hγ.fderiv.continuousAt.tendsto.eventually (geo_injective_open hk)
  have ht := hγ.continuousAt.tendsto.eventually (ball_mem_nhds (γ 0) hr)
  have hu := hm.and (hnear.and (hγ.eventually_analyticAt.and ht))
  refine ⟨_,inter_mem hV hu,fun R hR w hw hp hper => ?_⟩
  have hV' := hR.trans inter_subset_left
  have hR' := hR.trans inter_subset_right
  have hsub : γ '' closedBall 0 R ⊆ geoPeriodicLift H e S :=
    mapsTo_iff_image_subset.mp (fun _ hz => (hR' hz).1)
  have hsub' : γ '' closedBall 0 R ⊆ ball (γ 0) r :=
    mapsTo_iff_image_subset.mp (fun _ hz => (hR' hz).2.2.2)
  have hf (z) (hz : z ∈ closedBall (0:ℂ) R) : ContDiffAt ℝ 1 γ z :=
    (hR' hz).2.2.1.contDiffAt
  have hd' (z) (hz : z ∈ closedBall (0:ℂ) R) : Function.Injective (fderiv ℝ γ z) :=
    (hR' hz).2.1
  have hn : finrank ℝ ℂ = 2 * dimension P S := by rw [hd,mul_one,Complex.finrank_real_complex]
  have he := geo_area_integral hn measurableSet_closedBall hf (hi.mono hV') hd'
    hw.measurable.aestronglyMeasurable
  have _ := geoCycle_finite_compacts H e hs
  have _ := FiniteDimensional.proper_real E
  have _ : VAddInvariantMeasure (geoUniform H e).ker E (geoCycleMeasure H e S) := geoCycle_periodic H e S
  have _ : DiscreteTopology (geoUniform H e).ker := geoPeriods_discrete H e
  have _ : Countable (geoUniform H e).ker := geoPeriods_countable H e
  have hper' := geo_period_ball (geoUniform H e) (geoCycle_cell H e S)
    (geoCell_bounded H e) (hball (γ 0)) hw hp hper
  have hwi : IntegrableOn w (ball (γ 0) r) (geoCycleMeasure H e S) :=
    (hw.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hbound := setIntegral_mono_set hwi (ae_of_all _ hp)
    (show γ '' closedBall 0 R ≤ᵐ[geoCycleMeasure H e S] ball (γ 0) r from
      Filter.Eventually.of_forall fun _ => @hsub' _)
  simp only [smul_eq_mul] at he
  rw [← he]
  refine le_trans (le_of_eq ?_) (hbound.trans hper')
  rw [geoCycleMeasure,Measure.restrict_restrict_of_subset hsub]

end
end Bogomolov
