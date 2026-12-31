import Bogomolov.GeoTanPolarMetric

/-! The ambient Hermitian curvature restricts to the half-trace
on every smooth complex tangent plane. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory
open scoped RealInnerProductSpace Gradient
noncomputable section
variable {E I A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {D : PolarizedModel P} {e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E}
    {S : Set A} {g : E → ℝ} {L : Module.End ℝ E} {q : ℝ}

theorem GeoSectionData.lap (h : GeoSectionData D e S g L q)
    (he : GeoHermitian D.toKummerPresentation e) (hs : IntegralProper P S) :
    ∀ᵐ x ∂geoCycleMeasure D e S,
      geoLap D e S (geoLogNorm g) x = 2 * Real.pi * q * geoLeviTrace D e S L x := by
  obtain ⟨O⟩ := geo_orientation D e (geoRotation D e he) (fun _ => rfl) hs
  filter_upwards [h.generic,O.basis] with x hx hO
  have hu : ContDiffAt ℝ 2 (geoLogNorm g) x :=
    contDiffAt_const.mul (h.smooth.contDiffAt.log hx.ne')
  rw [geoLap,geoTangentialDiv,geoLeviTrace,geoProjTrace_orthonormal hO.1 hO.2,
    geoProjTrace_orthonormal hO.1 hO.2,Fintype.sum_sum_type,Fintype.sum_sum_type,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [geoGradient_at hu]
  let v := O.T x i
  change geoSecond (geoLogNorm g) x v + geoSecond (geoLogNorm g) x (O.J v) =
    2*Real.pi*q*((⟪v,L v⟫ + ⟪O.J v,L (O.J v)⟫)/2)
  rw [O.complex,h.levi x hx,h.curvature.hermitian]
  ring

theorem GeoSectionData.lap_upper (h : GeoSectionData D e S g L q)
    (he : GeoHermitian D.toKummerPresentation e) (hs : IntegralProper P S) :
    ∀ᵐ x ∂geoCycleMeasure D e S, 0 < g x ∧
      geoLap D e S (geoLogNorm g) x ≤ 2 * Real.pi * q * geoLeviBound L := by
  filter_upwards [h.generic,h.lap he hs] with x hx heq
  have hq := h.scale
  exact ⟨hx,heq.trans_le (mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (geoLeviTrace_bound D e S L x)) (by positivity))⟩

theorem GeoSectionData.integrable (h : GeoSectionData D e S g L q)
    (he : GeoHermitian D.toKummerPresentation e) (hs : IntegralProper P S) :
    Integrable (geoLogNorm g) (metricCellMeasure D e S) := by
  have hq := h.scale
  have hL := geoLeviBound_nonneg L
  exact geo_log_integrable D e he hs h.smooth h.nonneg h.periodic
    (show 0 ≤ 2*Real.pi*q*geoLeviBound L by positivity) (h.lap_upper he hs)

theorem GeoSectionData.trace_bound (h : GeoSectionData D e S g L q)
    (he : GeoHermitian D.toKummerPresentation e) (hs : IntegralProper P S) :
    ∀ᵐ x ∂geoCycleMeasure D e S, 0 < g x ∧
      0 ≤ 2*Real.pi*q*geoLeviTrace D e S L x ∧
      geoLap D e S (geoLogNorm g) x ≤ 2*Real.pi*q*geoLeviTrace D e S L x := by
  have hq := h.scale
  filter_upwards [h.generic,h.lap he hs] with x hx hl
  exact ⟨hx,mul_nonneg (by positivity) (geoLeviTrace_nonneg D e S h.curvature.nonneg _),hl.le⟩

end
end Bogomolov