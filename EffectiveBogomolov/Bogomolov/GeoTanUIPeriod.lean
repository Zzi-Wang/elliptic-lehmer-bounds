import Bogomolov.GeoTanUIStationary

/-! A compact window is covered by a fixed finite number of
translates of the half-open period cell. -/
namespace Bogomolov
open Set Filter Module Topology Metric MeasureTheory
open scoped ENNReal Gradient
noncomputable section
variable {E I A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P) (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    {S : Set A} {K : Set E}

theorem geo_period_compact_bound (S : Set A) (hK : IsCompact K) :
    ∃ N : ℝ, 0 < N ∧ ∀ w : E → ℝ, LocallyIntegrable w (geoCycleMeasure D e S) →
      0 ≤ᵐ[geoCycleMeasure D e S] w →
      (∀ z ∈ geoPeriods D e, ∀ x, w (z+x) = w x) →
      (∫ y in K, w y ∂geoCycleMeasure D e S) ≤
        N * ∫ y in geoCell D e, w y ∂geoCycleMeasure D e S := by
  have _ := geoPeriods_discrete D e
  have _ := geoPeriods_countable D e
  have _ := geoCycle_periodic D e S
  have hc : HasCompactSupport (K.indicator (1 : E → ℝ)) :=
    HasCompactSupport.of_support_subset_isCompact hK (fun _ h =>
      Classical.byContradiction fun hn => h (indicator_of_notMem hn _))
  obtain ⟨t,ht⟩ := geo_period_finite (geoPeriods D e) (geoCell_bounded D e) hc
  refine ⟨(t.card:ℝ)+1,by positivity,fun w hw hp hper => ?_⟩
  let f := K.indicator w
  have hi : Integrable f (geoCycleMeasure D e S) :=
    (integrable_indicator_iff hK.measurableSet).mpr (hw.integrableOn_isCompact hK)
  have hz (g : geoPeriods D e) (hg : g ∉ t) :
      ∫ x in geoCell D e, f (g +ᵥ x) ∂geoCycleMeasure D e S = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => indicator_of_notMem ?_ w
    intro hu
    apply ht x hx g hg
    change g.val+x ∈ K at hu
    apply subset_tsupport
    simp [hu]
  have hfi (g : geoPeriods D e) : IntegrableOn (fun x => f (g +ᵥ x)) (geoCell D e)
      (geoCycleMeasure D e S) :=
    ((measurePreserving_vadd g _).integrable_comp_of_integrable hi).integrableOn
  rw [← integral_indicator hK.measurableSet,
    (geoCycle_cell D e S).integral_eq_tsum'' _ hi,tsum_eq_sum hz]
  let H := ∫ x in geoCell D e, w x ∂geoCycleMeasure D e S
  have hH : 0 ≤ H := integral_nonneg_of_ae (ae_restrict_of_ae hp)
  refine (Finset.sum_le_sum (g := fun _ => H) (fun g _ => ?_)).trans ?_
  swap
  · rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hH
  · refine integral_mono_ae (hfi g) (geoCell_integrable D e hw) ?_
    filter_upwards [ae_restrict_of_ae hp] with x hx
    change K.indicator w (g.val+x) ≤ w x
    by_cases h : g.val+x ∈ K
    · rw [indicator_of_mem h,hper _ g.prop]
    · rw [indicator_of_notMem h]
      exact hx

end
end Bogomolov