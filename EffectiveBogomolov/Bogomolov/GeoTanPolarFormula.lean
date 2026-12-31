import Bogomolov.GeoTanPolarTrace

/-! A section cuts with the expected coefficient in a smooth
periodic test up to the integral of the logarithmic potential
against the tangential Laplacian. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory
open scoped RealInnerProductSpace Gradient
noncomputable section
variable {E I A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {D : PolarizedModel P} {e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E}
    {S : Set A} {g : E → ℝ} {L : Module.End ℝ E} {q : ℝ}
    {T : Set A} {F : E → ℝ}

theorem geoLeviTrace_integrable (D : PolarizedModel P)
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    (hs : IntegralProper P S) (L : Module.End ℝ E) (hF : Continuous F) :
    Integrable (fun x => geoLeviTrace D e S L x * F x) (metricCellMeasure D e S) :=
  geoCell_integrable D e ((geoLeviTrace_local D e hs L).mul_continuous hF)

theorem GeoSectionData.plelong (h : GeoSectionData D e S g L q)
    (he : GeoHermitian D.toKummerPresentation e)
    (hs : IntegralProper P S) (ht : IntegralProper P T) (hst : T ⊆ S)
    (hd : dimension P S = dimension P T + 1)
    (hT : ∀ x ∈ geoPeriodicLift D e T, g x = 0)
    (hF : ContDiff ℝ 2 F) (hper : ∀ z ∈ geoPeriods D e, ∀ x, F (z+x) = F x)
    (h₀ : ∀ x, 0 ≤ F x) :
    (∫ x, F x ∂metricCellMeasure D e T) ≤
      q*(∫ x, geoLeviTrace D e S L x * F x ∂metricCellMeasure D e S) -
      (∫ x, geoLogNorm g x * geoLap D e S F x ∂metricCellMeasure D e S)/(2*Real.pi) := by
  have h₁ := geo_plelong D e he hs ht hst hd hF hper h₀ h.smooth h.periodic h.nonneg hT
    ((geoLeviTrace_local D e hs L).continuous_mul (continuous_const (y := 2*Real.pi*q)))
    (fun z hz x => by rw [geoLeviTrace_periodic D e S L z hz]) (h.trace_bound he hs)
    (geoLap_mul_integrable D e hs (h.integrable he hs) hF hper)
  simp only [mul_assoc (2*Real.pi*q),integral_const_mul] at h₁
  apply le_of_mul_le_mul_left _ (show 0 < 2*Real.pi by positivity)
  rw [mul_sub,mul_div_cancel₀ _ (by positivity),← mul_assoc]
  exact h₁

theorem GeoSectionData.formula (h : GeoSectionData D e S g L q)
    (he : GeoHermitian D.toKummerPresentation e)
    (hs : IntegralProper P S) (ht : IntegralProper P T) (hst : T ⊆ S)
    (hd : dimension P S = dimension P T + 1)
    (hT : ∀ x ∈ geoPeriodicLift D e T, g x = 0)
    (hM : (metricCellMeasure D e T).real univ =
      q*(∫ x, geoLeviTrace D e S L x ∂metricCellMeasure D e S))
    (hF : ContDiff ℝ 2 F) (hper : ∀ z ∈ geoPeriods D e, ∀ x, F (z+x) = F x) :
    (∫ x, F x ∂metricCellMeasure D e T) =
      q*(∫ x, geoLeviTrace D e S L x * F x ∂metricCellMeasure D e S) -
      (∫ x, geoLogNorm g x * geoLap D e S F x ∂metricCellMeasure D e S)/(2*Real.pi) := by
  have h₁ := geo_plelong_formula D e he hs ht hst hd hF hper h.smooth h.periodic h.nonneg hT
    ((geoLeviTrace_local D e hs L).continuous_mul (continuous_const (y := 2*Real.pi*q)))
    (fun z hz x => by rw [geoLeviTrace_periodic D e S L z hz]) (h.trace_bound he hs)
    (h.integrable he hs) (by rw [integral_const_mul,hM,mul_assoc])
  simp only [mul_assoc (2*Real.pi*q),integral_const_mul] at h₁
  apply mul_left_cancel₀ (show 2*Real.pi ≠ 0 by positivity)
  rw [mul_sub,mul_div_cancel₀ _ (by positivity),← mul_assoc]
  exact h₁

end
end Bogomolov