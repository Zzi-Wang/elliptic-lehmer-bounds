import Bogomolov.GeoTanUIFatou
import Bogomolov.GeoTanPLTarget

/-! A quantitative logarithmic L¹ estimate. Pointwise lower
bounds for a section are needed only outside a set of small area.
The exceptional set may depend on the section. -/
namespace Bogomolov
open Set Filter Module Topology Metric MeasureTheory
open scoped ENNReal Gradient
noncomputable section

theorem geo_smoothing_nonneg {E : Type*} {g : E → ℝ} {x : E} {C t : ℝ}
    (hc : 0 ≤ C) (h₀ : 0 ≤ g x) (hb : g x ≤ Real.exp (2*C)) (ht : 0 ≤ t) :
    0 ≤ C+1 + geoSmoothing g t x := by
  have h := (geoSmoothing_bounds h₀ hb ht).1
  have h₁ : Real.exp (2*C)+1 ≤ Real.exp (2*C+2) := by
    rw [Real.exp_add]
    nlinarith [Real.one_le_exp (by linarith : 0 ≤ 2*C),Real.add_one_le_exp 2]
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_exp] at h₂
  linarith

variable {E I A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P) (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    {S : Set A}

theorem geo_log_l1_bound (he : GeoHermitian D.toKummerPresentation e)
    (hs : IntegralProper P S) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : Set E, MeasurableSet U → (metricCellMeasure D e S).real U ≤ δ →
      ∀ g : E → ℝ, ContDiff ℝ 2 g → (∀ x, 0 ≤ g x) →
      (∀ z ∈ geoPeriods D e, ∀ x, g (z+x) = g x) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ᵐ x ∂geoCycleMeasure D e S, 0 < g x ∧ geoLap D e S (geoLogNorm g) x ≤ M) →
      ∀ C : ℝ, 0 ≤ C → (∀ x, g x ≤ Real.exp (2*C)) →
      (∀ x ∈ geoCell D e, x ∉ U → 0 < g x ∧ geoLogNorm g x ≤ C) →
      Integrable (geoLogNorm g) (metricCellMeasure D e S) ∧
      (∫ x, ‖geoLogNorm g x‖ ∂metricCellMeasure D e S) ≤
        (5*C+3)*(metricCellMeasure D e S).real univ + ε*M := by
  obtain ⟨δ,hδ,hu⟩ := geo_cycle_absorption D e he hs hε
  refine ⟨δ,hδ,fun U hU hm g hg h₀ hgp M hM hl C hC hb hx => ?_⟩
  let μ := metricCellMeasure D e S
  have _ : IsFiniteMeasure μ := metricCellMeasure_finite D e hs
  have hmf : Measurable (geoLogNorm g) := measurable_const.mul (hg.continuous.measurable.log)
  have hi (t) : Integrable (geoSmoothing g t) μ :=
    metricCellMeasure_integrable D e hs (geoSmoothing_smooth hg h₀ t).continuous
  refine geo_fatou_bound hmf.aestronglyMeasurable (by positivity) hi
    (ae_restrict_of_ae (hl.mono fun _ h => geoSmoothing_tendsto h.1)) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  let w := fun x => C+1+geoSmoothing g t x
  have hw : ContDiff ℝ 2 w := contDiff_const.add (geoSmoothing_smooth hg h₀ _)
  have hp (x) : 0 ≤ w x := geo_smoothing_nonneg hC (h₀ x) (hb x) ht
  have hper (z) (hz : z ∈ geoPeriods D e) (y) : w (z+y) = w y := by
    simp [w,geoSmoothing,hgp z hz]
  have hL : ∀ᵐ x ∂geoCycleMeasure D e S, geoLap D e S w x ≤ M :=
    hl.mono fun _ h => geoSmoothing_trace _ hg.contDiffAt h.1 _ _ hM h.2
  rw [metricCellMeasure,measureReal_restrict_apply hU] at hm
  have h₁ := hu _ (hU.inter (geoCell_measurable D e)) inter_subset_right hm w hw hp
    hper M hM hL (2*C+1) (by positivity) (by
      intro x hcell h
      obtain ⟨h₁,h₂⟩ := hx x hcell (fun h' => h ⟨h',hcell⟩)
      unfold w
      linarith [geoSmoothing_le h₁ t])
  have hw' : Integrable w μ := metricCellMeasure_integrable D e hs hw.continuous
  have h₂ : (∫ x, ‖geoSmoothing g t x‖ ∂μ) ≤ (∫ x, w x + (C+1) ∂μ) := by
    refine integral_mono (hi t).norm (hw'.add (integrable_const _)) (fun x => ?_)
    change ‖geoSmoothing g t x‖ ≤ w x + (C+1)
    have := hp x
    unfold w at this ⊢
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  rw [integral_add hw' (integrable_const _),integral_const,smul_eq_mul] at h₂
  have hu' : (geoCycleMeasure D e S).real (geoCell D e) = μ.real univ := by
    rw [Measure.real_def,Measure.real_def,show μ = (geoCycleMeasure D e S).restrict _ from rfl,
      Measure.restrict_apply_univ]
  rw [hu'] at h₁
  change (∫ x, w x ∂μ) ≤ _ at h₁
  change (∫ x, ‖geoSmoothing g t x‖ ∂μ) ≤ (5*C+3) * μ.real univ + ε*M
  linarith only [h₁,h₂]

end
end Bogomolov