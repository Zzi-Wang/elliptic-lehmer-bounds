import Bogomolov.GeoTanRankAxis

/-! A rank-one test of the mixed and ordinary moments is the
coefficient of an exact linear identity in the metric parameter. -/
namespace Bogomolov
open Set MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

theorem geo_integral_affine {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g h : X → ℝ} {c : ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (he : ∀ x, g x = f x + c*h x) :
    (∫ x, g x ∂μ) = (∫ x, f x ∂μ) + c*(∫ x, h x ∂μ) := by
  have hh : Integrable (fun x => c*h x) μ :=
    (hg.sub hf).congr (ae_of_all _ fun x => by simp [he])
  rw [show g = _ from funext he,integral_add hf hh,integral_const_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem geoCutWeight_smul (Q G : E →L[ℝ] E) (a : ℝ) :
    geoCutWeight Q (a • G) = a * geoCutWeight Q G := by
  rw [geoCutWeight,geoCutWeight,ContinuousLinearMap.toLinearMap_smul,mul_smul_comm,map_smul,smul_eq_mul]

theorem geoMixedWeight_smul (L : Module.End ℝ E) (Q G : E →L[ℝ] E) (a : ℝ) :
    geoMixedWeight L Q (a • G) = a * geoMixedWeight L Q G := by
  rw [geoMixedWeight,geoMixedWeight,ContinuousLinearMap.toLinearMap_smul,
    mul_smul_comm,mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

end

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

theorem geoRankAxis_moment (hs : IntegralProper P S) (hf : Continuous F)
    (hp : ∀ z ∈ geoPeriods D e, ∀ x, F (z+x) = F x) :
    let R := geoRankAxis D e he u t ht
    (∫ y, (F ∘ R.symm) y ∂metricCellMeasure D (e.trans R.toLinearEquiv) S) =
      (∫ x, F x ∂metricCellMeasure D e S) + geoRankCoefficient u t *
        geoCutMoment D e S (fun x => F x • rankOne ℝ u u) := by
  intro R
  have hi := geo_change_integrable D e R hs (geo_change_periodic R hp)
    (metricCellMeasure_integrable D _ hs (hf.comp R.symm.continuous))
  rw [geo_change_integral D e R hs (geo_change_periodic R hp),geoCutMoment]
  refine geo_integral_affine (metricCellMeasure_integrable D e hs hf) hi ?_
  intro x
  rw [Function.comp_apply,R.symm_apply_apply,geoRankAxis_area,← geoCutWeight_projection,
    geoCutWeight_smul,geoCutWeight_rank]
  ring

theorem geoRankAxis_mixed (hs : IntegralProper P S) (hf : Continuous F)
    (hp : ∀ z ∈ geoPeriods D e, ∀ x, F (z+x) = F x)
    (hL : GeoLeviOperator (geoImag D.toKummerPresentation e) L) :
    let R := geoRankAxis D e he u t ht
    (∫ y, geoLeviTrace D (e.trans R.toLinearEquiv) S (geoLeviChange R L) y * (F ∘ R.symm) y
      ∂metricCellMeasure D (e.trans R.toLinearEquiv) S) =
      (∫ x, geoLeviTrace D e S L x * F x ∂metricCellMeasure D e S) + geoRankCoefficient u t *
        geoMixedMoment D e S L (fun x => F x • rankOne ℝ u u) := by
  intro R
  let e' := e.trans R.toLinearEquiv
  let G := fun y => geoLeviTrace D e' S (geoLeviChange R L) y * (F ∘ R.symm) y
  have hper (z) (hz : z ∈ geoPeriods D e') (x) : G (z+x) = G x := by
    unfold G
    rw [geoLeviTrace_periodic _ _ _ _ z hz,geo_change_periodic R hp _ hz]
  have hi := geo_change_integrable D e R hs hper
    (geoLeviTrace_integrable D _ hs _ (hf.comp R.symm.continuous))
  rw [geo_change_integral D e R hs hper,geoMixedMoment]
  refine geo_integral_affine (geoLeviTrace_integrable D e hs _ hf) hi ?_
  intro x
  have h := geoRankAxis_trace D e he u t ht S x hL
  unfold G e'
  rw [Function.comp_apply,R.symm_apply_apply,← mul_assoc,h,geoMixedWeight_smul]
  ring

end
end Bogomolov