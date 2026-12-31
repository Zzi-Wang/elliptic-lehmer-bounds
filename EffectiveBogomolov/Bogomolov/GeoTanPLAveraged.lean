import Bogomolov.GeoTanPLRate

/-! A sharp logarithmic growth estimate for a nonnegative
superpotential averaged in codimension one. -/
namespace Bogomolov
open Set Filter Module Topology Metric MeasureTheory
open scoped ENNReal Gradient
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {σ κ : Measure E} [IsFiniteMeasureOnCompacts σ] [IsFiniteMeasure κ]
    {d : ℕ} {c s B : ℝ} {K : Set E} {w k F : E → ℝ}
    {T : E → Fin (2*(d+1)) → E}

theorem geoPrimitive_average (hK : IsCompact K) (hκ : ∀ᵐ z ∂κ, z ∈ K)
    (hc : c < 1) (hs : 0 < s) :
    Integrable (fun z => ∫ y, geoRadialPrimitive z c s y ∂σ) κ ∧
      (∫ z, ∫ y, geoRadialPrimitive z c s y ∂σ ∂κ) =
        ∫ y, ∫ z, geoRadialPrimitive z c s y ∂κ ∂σ := by
  have _ := geoDifference_finite (σ := σ) hK hκ
  have hi : Integrable (geoRadialPrimitive 0 c s) (geoDifference κ σ) :=
    (geoRadialPrimitive_smooth _ _ _).continuous.integrable_of_hasCompactSupport
      (geoRadialPrimitive_compact _ hc hs)
  have h := geoDifference_average hi
  have he (z y : E) : geoRadialPrimitive 0 c s (y-z) = geoRadialPrimitive z c s y := by
    simp [geoRadialPrimitive]
  simp_rw [he] at h
  exact ⟨h.1,h.2.2⟩

theorem geoPrimitive_bound_mass (hK : IsCompact K) (hκ : ∀ᵐ z ∂κ, z ∈ K)
    (hc : c < 1) (hs : 0 < s)
    (hB : ∀ y : E, ∀ r : ℝ, 0 < r → s*r^2 ≤ 1 → κ.real (ball y r) ≤ B*F y*planeBall d r)
    (hF : Integrable F σ) :
    (∫ z, ∫ y, geoRadialPrimitive z c s y ∂σ ∂κ) ≤
      (B * (Real.pi^d / (d+1).factorial) / s^d) * ∫ y, F y ∂σ := by
  rw [(geoPrimitive_average (σ := σ) hK hκ hc hs).2,← integral_const_mul]
  apply integral_mono_of_nonneg _ (hF.const_mul _)
  · exact ae_of_all _ fun y => (geoPrimitive_moment (κ := κ) y hc hs (hB y)).trans_eq (by ring)
  · exact ae_of_all _ fun _ => integral_nonneg fun _ =>
      (geoPrimitive_bounds hc (mul_nonneg hs.le (sq_nonneg _))).1

theorem Stationary.riesz_deriv (h : Stationary σ T)
    (hK : IsCompact K) (hκ : ∀ᵐ z ∂κ, z ∈ K)
    (hc : c < 1) (hs : 0 < s)
    (hB : ∀ y : E, ∀ r : ℝ, 0 < r → s*r^2 ≤ 1 → κ.real (ball y r) ≤ B*F y*planeBall d r)
    (hw : ContDiff ℝ 2 w) (hp : ∀ x, 0 ≤ w x)
    (hk : LocallyIntegrable k σ) (hk' : 0 ≤ᵐ[σ] k)
    (hl : ∀ᵐ x ∂σ, -k x ≤ geoTangentLap T w x)
    (hF : Continuous F) (hf : HasCompactSupport F) :
    ∃ a, HasDerivAt (geoCenterMass κ (geoWeight σ w) (d+1) c) a s ∧
      a ≤ (B*(Real.pi^d / (d+1).factorial)/4 * (∫ y, k y * F y ∂σ)) / s := by
  have _ : IsFiniteMeasureOnCompacts (geoWeight σ w) := geo_weight_finite hw.continuous
  have _ := geoWeight_locally_finite hk hk'
  have h₁ := geoCenterMass_deriv (σ := geoWeight σ w) hK hκ hc hs (d+1)
  have h₂ := geoPrimitive_average (σ := geoWeight σ k) hK hκ hc hs
  refine ⟨_,h₁.2.2,?_⟩
  have hi := integral_mono h₁.1 (h₂.1.const_mul (s^(d+1)/(4*s^2)))
    (fun z => h.riesz_rate z hc hs hw hp hk hk' hl)
  rw [integral_const_mul] at hi
  have h₃ := geoPrimitive_bound_mass (σ := geoWeight σ k) hK hκ hc hs hB
    (hF.integrable_of_hasCompactSupport hf)
  rw [geoWeight_integral hk.aestronglyMeasurable hk'] at h₃
  refine hi.trans ((mul_le_mul_of_nonneg_left h₃ (by positivity)).trans_eq ?_)
  rw [pow_succ]
  field_simp

end
end Bogomolov