import Bogomolov.GeoTanUILogarithm

/-! Equality in Poincaré–Lelong from equality of total masses.
Test functions of either sign are allowed. -/
namespace Bogomolov
open Set Filter Module Topology Metric MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace Gradient
noncomputable section
variable {E I A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P) (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    {S : Set A}

omit [MeasurableSpace E] [BorelSpace E] in
theorem geoLap_const_sub (S : Set A) (u : E → ℝ) (B : ℝ) :
    geoLap D e S (fun y => B-u y) = -geoLap D e S u := by
  have he : ∇ (fun y => B-u y) = -∇ u := by
    funext x
    change (toDual ℝ E).symm (fderiv ℝ (fun y => B-u y) x) = -(toDual ℝ E).symm (fderiv ℝ u x)
    rw [fderiv_const_sub,map_neg]
  funext x
  rw [geoLap,he,Pi.neg_apply,geoLap,geoTangentialDiv,geoTangentialDiv,fderiv_neg]
  simp [geoProjTrace,geoTrace]

variable {g R F : E → ℝ}

theorem geo_plelong_formula (he : GeoHermitian D.toKummerPresentation e)
    (hs : IntegralProper P S) {T : Set A} (ht : IntegralProper P T) (hst : T ⊆ S)
    (hd : dimension P S = dimension P T + 1)
    (hF : ContDiff ℝ 2 F) (hper : ∀ g ∈ geoPeriods D e, ∀ x, F (g+x) = F x)
    (hg : ContDiff ℝ 2 g) (hgp : ∀ z ∈ geoPeriods D e, ∀ x, g (z+x) = g x)
    (h₀ : ∀ x, 0 ≤ g x) (hT : ∀ x ∈ geoPeriodicLift D e T, g x = 0)
    (hR : LocallyIntegrable R (geoCycleMeasure D e S))
    (hRp : ∀ z ∈ geoPeriods D e, ∀ x, R (z+x) = R x)
    (hL : ∀ᵐ x ∂geoCycleMeasure D e S,
      0 < g x ∧ 0 ≤ R x ∧ geoLap D e S (geoLogNorm g) x ≤ R x)
    (hi : Integrable (geoLogNorm g) (metricCellMeasure D e S))
    (hM : (∫ x, R x ∂metricCellMeasure D e S) =
      2 * Real.pi * (metricCellMeasure D e T).real univ) :
    2 * Real.pi * (∫ x, F x ∂metricCellMeasure D e T) =
      (∫ x, R x * F x ∂metricCellMeasure D e S) -
      (∫ x, geoLogNorm g x * geoLap D e S F x ∂metricCellMeasure D e S) := by
  have _ : IsFiniteMeasure ((geoCycleMeasure D e T).restrict (geoCell D e)) := metricCellMeasure_finite D e ht
  have hr : Integrable R (metricCellMeasure D e S) := geoCell_integrable D e hR
  have hr' : Integrable (fun x => R x * F x) (metricCellMeasure D e S) :=
    geoCell_integrable D e (hR.mul_continuous hF.continuous)
  have hf := metricCellMeasure_integrable D e ht hF.continuous
  have h := fun {u : E → ℝ} (hu : ContDiff ℝ 2 u)
      (hup : ∀ z ∈ geoPeriods D e, ∀ x, u (z+x) = u x) (h₀' : ∀ y, 0 ≤ u y) =>
    geo_plelong D e he hs ht hst hd hu hup h₀' hg hgp h₀ hT hR hRp hL
      (geoLap_mul_integrable D e hs hi hu hup)
  obtain ⟨B,_,hb⟩ := geo_periodic_bound D e hF.continuous hper
  have h₁ := h (u := fun y => B + F y) (contDiff_const.add hF)
    (fun z hz x => by rw [hper z hz]) (fun y => by linarith [(abs_le.mp (hb y)).1])
  have h₂ := h (u := fun y => B - F y) (contDiff_const.sub hF)
    (fun z hz x => by rw [hper z hz]) (fun y => by linarith [(abs_le.mp (hb y)).2])
  unfold metricCellMeasure at hr hr' hf hM ⊢
  simp only [geoLap_const_add,mul_add] at h₁
  simp only [geoLap_const_sub,mul_sub,Pi.neg_apply,mul_neg,integral_neg] at h₂
  rw [integral_add (integrable_const _) hf,integral_add (hr.mul_const _) hr',
    integral_const,smul_eq_mul,integral_mul_const] at h₁
  rw [integral_sub (integrable_const _) hf,integral_sub (hr.mul_const _) hr',
    integral_const,smul_eq_mul,integral_mul_const] at h₂
  linarith only [h₁,h₂,congrArg (fun x => x*B) hM]

end
end Bogomolov