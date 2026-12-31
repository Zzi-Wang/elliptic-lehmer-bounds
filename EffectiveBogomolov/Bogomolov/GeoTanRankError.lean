import Bogomolov.GeoTanRankMoment

/-! The correction in the logarithmic formula is controlled by
the L¹ norm of the potential, uniformly in the subvariety. -/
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

def geoLogError (S : Set A) (g F : E → ℝ) :=
  (∫ x, geoLogNorm g x * geoLap D e S F x ∂metricCellMeasure D e S)/(2*Real.pi)

theorem geo_log_error_bound (hf : ContDiff ℝ 2 F)
    (hp : ∀ z ∈ geoPeriods D e, ∀ x, F (z+x) = F x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : Set A, ∀ g : E → ℝ,
      Integrable (geoLogNorm g) (metricCellMeasure D e S) →
      |geoLogError D e S g F| ≤ C * ∫ x, ‖geoLogNorm g x‖ ∂metricCellMeasure D e S := by
  obtain ⟨B,hB,hb⟩ := geo_periodic_bound D e ((geoGradient_smooth hf).continuous_fderiv one_ne_zero)
    (geo_fderiv_periodic ((geoGradient_smooth hf).differentiable one_ne_zero)
      (geo_gradient_periodic hf hp))
  let M := (finrank ℝ E:ℝ)*B
  have hm (S : Set A) (x) : ‖geoLap D e S F x‖ ≤ M :=
    (geoTangentialDiv_bound D e S _ x).trans (mul_le_mul_of_nonneg_left
      (hb _) (Nat.cast_nonneg _))
  refine ⟨M/(2*Real.pi),by unfold M; positivity,fun S g hi => ?_⟩
  rw [geoLogError,abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi),div_mul_eq_mul_div,
    ← Real.norm_eq_abs]
  refine div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans ?_) (by positivity)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (hi.norm.const_mul _) (ae_of_all _ fun x => ?_)
  dsimp only
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hm _ _) (norm_nonneg _)

theorem geoRankAxis_l1 (hs : IntegralProper P S) (h : GeoSectionData D e S g L q) :
    let R := geoRankAxis D e he u t ht
    (∫ y, ‖geoLogNorm (g ∘ R.symm) y‖ ∂metricCellMeasure D (e.trans R.toLinearEquiv) S) ≤
      geoRankBound u t * ∫ x, ‖geoLogNorm g x‖ ∂metricCellMeasure D e S := by
  intro R
  let H := fun y => ‖geoLogNorm (g ∘ R.symm) y‖
  have hper (z) (hz : z ∈ geoPeriods D (e.trans R.toLinearEquiv)) (x) : H (z+x) = H x := by
    unfold H geoLogNorm
    rw [geo_change_periodic R h.periodic _ hz]
  rw [geo_change_integral D e R hs hper,← integral_const_mul]
  have hi := geo_change_integrable D e R hs hper
    (((h.change R).integrable (geoRankAxis_hermitian D e he u t ht) hs).norm)
  refine integral_mono hi ((h.integrable he hs).norm.const_mul _) ?_
  intro x
  have h₁ : H (R x) = ‖geoLogNorm g x‖ := by simp [H,geoLogNorm]
  change metricAreaScale R _ * H (R x) ≤ _
  rw [h₁]
  exact mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (geoRankAxis_bound D e he u t ht S x)) (norm_nonneg _)

end
end Bogomolov