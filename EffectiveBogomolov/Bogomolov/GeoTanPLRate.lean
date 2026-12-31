import Bogomolov.GeoTanPLDifference

/-! Radial first variation with a general nonnegative measure
majorizing the negative tangential Laplacian. -/
namespace Bogomolov
open Set Filter Module Topology Metric MeasureTheory
open scoped ENNReal Gradient
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {σ κ : Measure E} [IsFiniteMeasureOnCompacts σ] {d : ℕ} {c s : ℝ}
    {w k : E → ℝ} {T : E → Fin (2*d) → E}

omit [MeasurableSpace E] [BorelSpace E] in
theorem geo_riesz_point (T : E → Fin (2*d) → E) (z x : E) (hc : c < 1) (hs : 0 < s)
    (hw : ContDiff ℝ 2 w) (hx : 0 ≤ w x) (ho : Orthonormal ℝ (T x))
    (hl : -k x ≤ geoTangentLap T w x) :
    w x * radialRate d z c s x ≤
      s^d / (2*s) * tangentialDiv T (w • radialField z c s) x +
      s^d / (4*s^2) * tangentialDiv T (geoRadialPrimitive z c s • ∇ w) x +
      s^d / (4*s^2) * (k x * geoRadialPrimitive z c s x) := by
  have h := mul_le_mul_of_nonneg_left (rate_le_divergence T z x hc hs ho) hx
  have hp : 0 ≤ geoRadialPrimitive z c s x :=
    (geoPrimitive_bounds hc (mul_nonneg hs.le (sq_nonneg _))).1
  have hh := mul_le_mul_of_nonneg_left hl
    (mul_nonneg (show 0 ≤ s^d/(4*s^2) by positivity) hp)
  refine h.trans ?_
  rw [geo_subsolution_field T z x c s hw]
  field_simp at hh ⊢
  linarith

theorem Stationary.riesz_rate (h : Stationary σ T) (z : E) (hc : c < 1) (hs : 0 < s)
    (hw : ContDiff ℝ 2 w) (hp : ∀ x, 0 ≤ w x)
    (hk : LocallyIntegrable k σ) (hk' : 0 ≤ᵐ[σ] k)
    (hl : ∀ᵐ x ∂σ, -k x ≤ geoTangentLap T w x) :
    (∫ x, radialRate d z c s x ∂geoWeight σ w) ≤
      s^d / (4*s^2) * ∫ x, geoRadialPrimitive z c s x ∂geoWeight σ k := by
  have _ := geoWeight_locally_finite hk hk'
  have hki : Integrable (geoRadialPrimitive z c s) (geoWeight σ k) :=
    (geoRadialPrimitive_smooth _ _ _).continuous.integrable_of_hasCompactSupport
      (geoRadialPrimitive_compact z hc hs)
  obtain ⟨hi,_,_⟩ := geo_weighted_radial_deriv (σ := σ) z hc hs hw.continuous hp d
  obtain ⟨hu,hu'⟩ := h.2 _ ((hw.of_le (by norm_num)).smul
    (field_smooth z c s)) (field_compact z hc hs).smul_left
  obtain ⟨hv,hv'⟩ := h.2 _ ((geoRadialPrimitive_smooth z c s).smul
    (geoGradient_smooth hw)) (geoRadialPrimitive_compact z hc hs).smul_right
  have hu₁ := hu.const_mul (s^d / (2*s))
  have hv₁ := hv.const_mul (s^d / (4*s^2))
  have hw₁ := (geoWeight_integrable hk.aestronglyMeasurable hk' hki).const_mul (s^d / (4*s^2))
  have hle := integral_mono_ae hi ((hu₁.add hv₁).add hw₁)
    ((h.1.and hl).mono fun x hx => geo_riesz_point (k := k) T z x hc hs hw (hp x) hx.1 hx.2)
  rw [geoWeight_integral hw.continuous.aestronglyMeasurable (ae_of_all _ hp),
    geoWeight_integral hk.aestronglyMeasurable hk']
  rwa [integral_add' (hu₁.add hv₁) hw₁,integral_add' hu₁ hv₁,integral_const_mul,
    integral_const_mul,integral_const_mul,hu',hv',mul_zero,mul_zero,zero_add,zero_add] at hle

variable [IsFiniteMeasure κ] {K : Set E}

def geoCenterMass (κ σ : Measure E) (d : ℕ) (c s : ℝ) :=
  ∫ z, ∫ y, radial d z c s y ∂σ ∂κ

theorem geoCenterMass_deriv (hK : IsCompact K) (hκ : ∀ᵐ z ∂κ, z ∈ K)
    (hc : c < 1) (hs : 0 < s) (d : ℕ) :
    Integrable (fun z => ∫ y, radialRate d z c s y ∂σ) κ ∧
    Integrable (fun z => ∫ y, radial d z c s y ∂σ) κ ∧
    HasDerivAt (geoCenterMass κ σ d c)
      (∫ z, ∫ y, radialRate d z c s y ∂σ ∂κ) s := by
  have _ := geoDifference_finite (σ := σ) hK hκ
  obtain ⟨hi,hd⟩ := radial_integral_deriv (σ := geoDifference κ σ) d 0 hc hs
  have h₁ := geoDifference_average hi
  have h₂ (a : ℝ) (ha : 0 < a) :=
    geoDifference_average (radial_integrable (σ := geoDifference κ σ) d 0 hc ha)
  have he (z y : E) : radialRate d 0 c s (y-z) = radialRate d z c s y := by simp [radialRate]
  have hf (z y : E) (a : ℝ) : radial d 0 c a (y-z) = radial d z c a y := by simp [radial]
  simp_rw [he] at h₁
  simp_rw [hf] at h₂
  rw [← h₁.2.1] at hd
  exact ⟨h₁.1,(h₂ _ hs).1,hd.congr_of_eventuallyEq ((eventually_gt_nhds hs).mono fun a ha =>
    (h₂ a ha).2.1)⟩

end
end Bogomolov