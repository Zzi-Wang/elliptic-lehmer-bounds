import Bogomolov.MetricTaylor
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
/-! Polar integration of analytic functions with a radial weight. -/

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal
namespace Bogomolov
noncomputable section

theorem metricPolar_point (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
  rw [Complex.polarCoord_symm_apply,circleMap_zero,Complex.exp_mul_I,Complex.ofReal_cos,
    Complex.ofReal_sin]

theorem metricPolar_continuous :
    Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
  simp_rw [metricPolar_point,circleMap_zero]
  fun_prop

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : ℝ} {f : ℂ → V}

theorem metricPolar_angular (f : ℂ → V) (r : ℝ) :
    (∫ θ in Ioo (-π) π, f (circleMap 0 r θ)) = (2*π) • circleAverage f 0 r := by
  rw [circleAverage_eq_integral_add (-π),smul_inv_smul₀ (by positivity : (2:ℝ)*π ≠ 0)]
  rw [intervalIntegral.integral_comp_add_right (fun θ => f (circleMap 0 r θ)),zero_add,
    show 2*π + -π = π by ring,intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    integral_Ioc_eq_integral_Ioo]

theorem metricPolar_disk (hf : ContinuousOn f (closedBall 0 R)) :
    (∫ z in closedBall (0:ℂ) R, f z) =
      ∫ r in Ioc (0:ℝ) R, (2*π*r) • circleAverage f 0 r := by
  let U := closedBall (0:ℂ) R
  let W := Complex.polarCoord.symm ⁻¹' U
  let g := fun p : ℝ × ℝ => p.1 • f (Complex.polarCoord.symm p)
  have hm : MeasurableSet W := metricPolar_continuous.measurable measurableSet_closedBall
  have he (p : ℝ × ℝ) : p.1 • U.indicator f (Complex.polarCoord.symm p) =
      W.indicator g p := by
    by_cases h : p ∈ W
    · rw [indicator_of_mem h,indicator_of_mem
        (show Complex.polarCoord.symm p ∈ U from h)]
    · rw [indicator_of_notMem h,indicator_of_notMem
        (show Complex.polarCoord.symm p ∉ U from h),smul_zero]
  have he' : polarCoord.target ∩ W = Ioc (0:ℝ) R ×ˢ Ioo (-π) π := by
    ext p
    rw [polarCoord_target]
    change (0 < p.1 ∧ _ ∈ Ioo _ _) ∧ Complex.polarCoord.symm p ∈ closedBall (0:ℂ) R ↔
      (0 < p.1 ∧ p.1 ≤ R) ∧ _
    rw [mem_closedBall,dist_zero_right,Complex.norm_polarCoord_symm]
    constructor
    · exact fun h => ⟨⟨h.1.1,(le_abs_self _).trans h.2⟩,h.1.2⟩
    · exact fun h => ⟨⟨h.1.1,h.2⟩,by rw [abs_of_pos h.1.1]; exact h.1.2⟩
  have hi : IntegrableOn g (Ioc (0:ℝ) R ×ˢ Ioo (-π) π) volume := by
    have hc : ContinuousOn g (Icc (0:ℝ) R ×ˢ Icc (-π) π) := by
      refine continuous_fst.continuousOn.smul (hf.comp metricPolar_continuous.continuousOn ?_)
      intro p hp
      rw [mem_closedBall,dist_zero_right,Complex.norm_polarCoord_symm,abs_of_nonneg hp.1.1]
      exact hp.1.2
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  have ha := Complex.integral_comp_polarCoord_symm (U.indicator f)
  simp_rw [he] at ha
  rw [integral_indicator measurableSet_closedBall,setIntegral_indicator hm,he',
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    setIntegral_prod g hi] at ha
  refine ha.symm.trans ?_
  apply integral_congr_ae
  refine ae_of_all _ fun r => ?_
  dsimp only [g]
  simp_rw [metricPolar_point]
  rw [integral_smul,metricPolar_angular,smul_smul,mul_comm]

variable {g : ℂ → ℂ} {w : ℝ → ℝ}

theorem metricPolar_mean (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) (hw : Continuous w) :
    (∫ z in closedBall (0:ℂ) R, w ‖z‖ • g z) =
      (∫ z in closedBall (0:ℂ) R, w ‖z‖) • g 0 := by
  have hv : Continuous (fun z : ℂ => w ‖z‖) := hw.comp continuous_norm
  rw [← integral_smul_const,metricPolar_disk (f := fun z => w ‖z‖ • g z) (hv.continuousOn.smul hg.continuousOn),
    metricPolar_disk (f := fun z => w ‖z‖ • g 0) (hv.continuousOn.smul continuousOn_const)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hr' : |r| ≤ R := (abs_of_pos hr.1).trans_le hr.2
  have hd : DiffContOnCl ℂ g (ball 0 |r|) := DifferentiableOn.diffContOnCl
    (hg.differentiableOn.mono (closure_ball_subset_closedBall.trans
      (closedBall_subset_closedBall hr')))
  have he (h : ℂ → ℂ) : circleAverage (fun z => w ‖z‖ • h z) 0 r =
      w |r| • circleAverage h 0 r := by
    rw [← circleAverage_fun_smul]
    apply circleAverage_congr_sphere
    intro z hz
    rw [mem_sphere,dist_zero_right] at hz
    dsimp only
    rw [hz]
  rw [he g,he (fun _ => g 0),hd.circleAverage,circleAverage_const]

theorem metricPolar_submean (hg : AnalyticOnNhd ℂ g (closedBall 0 R))
    (hw : Continuous w) (hp : ∀ r, 0 ≤ w r) :
    (∫ z in closedBall (0:ℂ) R, w ‖z‖) * ‖g 0‖^2 ≤
      ∫ z in closedBall (0:ℂ) R, w ‖z‖ * ‖g z‖^2 := by
  let μ := (volume : Measure ℂ).restrict (closedBall 0 R)
  let W := fun z : ℂ => w ‖z‖
  have hv : Continuous W := hw.comp continuous_norm
  have hi : Integrable W μ := hv.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hi' : Integrable (fun z => W z • g z) μ :=
    (hv.continuousOn.smul hg.continuousOn).integrableOn_compact (isCompact_closedBall _ _)
  have hj : Integrable (fun z => W z * ‖g z‖^2) μ :=
    (hv.continuousOn.mul (hg.continuousOn.norm.pow 2)).integrableOn_compact
      (isCompact_closedBall _ _)
  have he : (∫ z, inner ℝ (g 0) (W z • g z) ∂μ) = (∫ z, W z ∂μ) * ‖g 0‖^2 := by
    rw [integral_inner (𝕜 := ℝ) hi']
    unfold W μ
    rw [metricPolar_mean hg hw,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have h := integral_mono ((hi'.const_inner (𝕜 := ℝ) (g 0)).const_mul 2)
    ((hi.mul_const (‖g 0‖^2)).add hj) (by
      intro z
      change 2 * inner ℝ (g 0) (W z • g z) ≤ W z * ‖g 0‖^2 + W z * ‖g z‖^2
      have hh := mul_nonneg (hp ‖z‖) (sq_nonneg ‖g 0 - g z‖)
      rw [norm_sub_sq_real] at hh
      rw [real_inner_smul_right]
      unfold W
      linarith)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,he,integral_add (hi.mul_const (‖g 0‖^2)) hj,integral_mul_const] at h
  rw [two_mul] at h
  exact le_of_add_le_add_left h

theorem metricPolar_gaussian {c : ℝ} (hc : 0 < c) (hR : 0 ≤ R) :
    (∫ z in closedBall (0:ℂ) R, Real.exp (-c * ‖z‖^2)) =
      π / c * (1 - Real.exp (-c * R^2)) := by
  rw [metricPolar_disk (f := fun z => Real.exp (-c * ‖z‖^2)) (by fun_prop)]
  have he (r : ℝ) :
      circleAverage (fun z => Real.exp (-c * ‖z‖^2)) 0 r = Real.exp (-c * r^2) := by
    apply circleAverage_const_on_circle
    intro z hz
    rw [mem_sphere,dist_zero_right] at hz
    simp only [hz,sq_abs]
  simp_rw [he,smul_eq_mul]
  rw [← intervalIntegral.integral_of_le hR]
  let G := fun r : ℝ => π / c * (1 - Real.exp (-c*r^2))
  have hg (x : ℝ) : HasDerivAt G (2*π*x * Real.exp (-c*x^2)) x := by
    refine (((((hasDerivAt_id' x).pow 2).const_mul (-c)).exp.const_sub 1).const_mul
      (π/c)).congr_deriv ?_
    dsimp
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hg x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [G]

end
end Bogomolov
