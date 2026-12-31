import Bogomolov.GeoTanSubsolution
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The weighted monotonicity formula on stationary cycles. A
negative Laplacian error costs an exponential in the squared radius
times the size of the lower-order coefficient. -/
namespace Bogomolov
open Set Filter Module Topology Metric MeasureTheory
open scoped ENNReal Gradient
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {σ : Measure E} [IsFiniteMeasureOnCompacts σ] {d : ℕ} {c s M : ℝ}
    {w : E → ℝ} {T : E → Fin (2*d) → E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem geo_weight_finite (hw : Continuous w) :
    IsFiniteMeasureOnCompacts (σ.withDensity (fun y => ENNReal.ofReal (w y))) := by
  constructor
  intro K hK
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hw.continuousOn
  rw [withDensity_apply _ hK.measurableSet]
  refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal B)
    hK.measurableSet (fun x hx =>
      ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB x hx)))).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

theorem geo_weighted_radial_deriv (z : E) (hc : c < 1) (hs : 0 < s) (hw : Continuous w)
    (hp : ∀ x, 0 ≤ w x) (d : ℕ) :
    Integrable (fun x => w x * radialRate d z c s x) σ ∧
      Integrable (fun x => w x * radial d z c s x) σ ∧
      HasDerivAt (fun a => ∫ x, w x * radial d z c a x ∂σ)
        (∫ x, w x * radialRate d z c s x ∂σ) s := by
  let μ := σ.withDensity (fun x => ENNReal.ofReal (w x))
  have _ : IsFiniteMeasureOnCompacts μ := geo_weight_finite hw
  obtain ⟨hi,hd⟩ := radial_integral_deriv (σ := μ) d z hc hs
  have hb := radial_integrable (σ := μ) d z hc hs
  have he (f : E → ℝ) : ∫ x, f x ∂μ = ∫ x, w x * f x ∂σ := by
    rw [show μ = _ from rfl,integral_withDensity_eq_integral_toReal_smul₀
      hw.measurable.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul]
  have ha {f : E → ℝ} (h : Integrable f μ) : Integrable (fun x => w x * f x) σ := by
    have h' := (integrable_withDensity_iff_integrable_smul₀'
      hw.measurable.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp h
    simpa only [ENNReal.toReal_ofReal (hp _),smul_eq_mul] using h'
  refine ⟨ha hi,ha hb,?_⟩
  simp_rw [he] at hd
  exact hd

theorem Stationary.weighted_rate (h : Stationary σ T) (z : E) (hc : c < 1) (hs : 0 < s)
    (hw : ContDiff ℝ 2 w) (hp : ∀ x, 0 ≤ w x)
    (hM : 0 ≤ M) (hl : ∀ᵐ x ∂σ, -(M * w x) ≤ geoTangentLap T w x) :
    (∫ x, w x * radialRate d z c s x ∂σ) ≤ M / (4*s^2) * ∫ x, w x * radial d z c s x ∂σ := by
  obtain ⟨hi,hj,_⟩ := geo_weighted_radial_deriv (σ := σ) z hc hs hw.continuous hp d
  obtain ⟨hu,hu'⟩ := h.2 _ ((hw.of_le (by norm_num)).smul
    (field_smooth z c s)) (field_compact z hc hs).smul_left
  obtain ⟨hv,hv'⟩ := h.2 _ ((geoRadialPrimitive_smooth z c s).smul
    (geoGradient_smooth hw)) (geoRadialPrimitive_compact z hc hs).smul_right
  have hu₁ := hu.const_mul (s^d / (2*s))
  have hv₁ := hv.const_mul (s^d / (4*s^2))
  have hw₁ := hj.const_mul (M / (4*s^2))
  have hle := integral_mono_ae hi ((hu₁.add hv₁).add hw₁)
    ((h.1.and hl).mono fun x hx => geo_subsolution_rate T z x hc hs hw (hp x) hx.1 hM hx.2)
  rwa [integral_add' (hu₁.add hv₁) hw₁,integral_add' hu₁ hv₁,integral_const_mul,
    integral_const_mul,integral_const_mul,hu',hv',mul_zero,mul_zero,zero_add,zero_add] at hle

end
end Bogomolov