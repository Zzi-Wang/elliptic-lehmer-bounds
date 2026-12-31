import Bogomolov.GeoTanRankError

/-! A first variation inequality in the chosen complex direction.
Only the original metric needs the equality of total masses. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory
open scoped RealInnerProductSpace Gradient
noncomputable section
variable {E I A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P) (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    {S : Set A} {g : E → ℝ} {L : Module.End ℝ E} {q : ℝ}
    (he : GeoHermitian D.toKummerPresentation e) (u : E) (t : ℝ) (ht : 0 < 1+t*‖u‖^2)
    {F : E → ℝ}
open InnerProductSpace

include he ht in
theorem geoRank_one_side (hf : ContDiff ℝ 2 F)
    (hp : ∀ z ∈ geoPeriods D e, ∀ x, F (z+x) = F x) (h₀ : ∀ x, 0 ≤ F x) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ S T : Set A, IntegralProper P S → IntegralProper P T → T ⊆ S →
      dimension P S = dimension P T + 1 →
      ∀ (g : E → ℝ) (L : Module.End ℝ E) (q : ℝ), GeoSectionData D e S g L q →
      (∀ x ∈ geoPeriodicLift D e T, g x = 0) →
      (metricCellMeasure D e T).real univ =
        q*(∫ x, geoLeviTrace D e S L x ∂metricCellMeasure D e S) →
      geoRankCoefficient u t *
        (geoCutMoment D e T (fun x => F x • rankOne ℝ u u) -
        q * geoMixedMoment D e S L (fun x => F x • rankOne ℝ u u)) ≤
        C * ∫ x, ‖geoLogNorm g x‖ ∂metricCellMeasure D e S := by
  let R := geoRankAxis D e he u t ht
  let e' := e.trans R.toLinearEquiv
  have he' : GeoHermitian D.toKummerPresentation e' := geoRankAxis_hermitian D e he u t ht
  have hf' : ContDiff ℝ 2 (F ∘ R.symm) := hf.comp R.symm.contDiff
  have hp' := geo_change_periodic R hp
  obtain ⟨B,hB,hb⟩ := geo_log_error_bound D e hf hp
  obtain ⟨C,hC,hc⟩ := geo_log_error_bound D e' hf' hp'
  refine ⟨B+C*geoRankBound u t,by unfold geoRankBound; positivity,?_⟩
  intro S T hs ht' hst hd g L q h hT hM
  have hT' (y : E) (hy : y ∈ geoPeriodicLift D e' T) : (g ∘ R.symm) y = 0 := by
    obtain ⟨x,rfl⟩ := R.surjective y
    rw [Function.comp_apply,R.symm_apply_apply]
    change geoUniform D (e.trans R.toLinearEquiv) (R x) ∈ T at hy
    rw [geo_change_uniform] at hy
    exact hT _ hy
  have h₁ := h.formula he hs ht' hst hd hT hM hf hp
  have h₂ := (h.change R).plelong he' hs ht' hst hd hT' hf' hp' (fun _ => h₀ _)
  have h₃ := geoRankAxis_moment D e he u t ht ht' hf.continuous hp
  have h₄ := geoRankAxis_mixed D e he u t ht hs hf.continuous hp h.curvature
  have h₅ := (abs_le.mp (hb S g (h.integrable he hs))).2
  have h₆ := (abs_le.mp (hc S (g ∘ R.symm) ((h.change R).integrable he' hs))).1
  have h₇ := mul_le_mul_of_nonneg_left (geoRankAxis_l1 D e he u t ht hs h) hC
  unfold geoLogError at h₅ h₆
  unfold e' R at h₆
  unfold R at h₂
  dsimp only at h₃ h₄ h₇
  rw [h₃,h₄] at h₂
  linarith only [h₁,h₂,h₅,h₆,h₇]

end
end Bogomolov