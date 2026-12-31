import Bogomolov.MetricCurveVolume
import Bogomolov.ProductProjection

/-! Test moments for codimension-one cuts. Traces are real traces.
The area measure uses degree divided by the dimension factorial. -/
namespace Bogomolov
open Set Module LinearMap MeasureTheory
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def geoCutWeight (Q G : E →L[ℝ] E) := trace ℝ E (Q.toLinearMap * G.toLinearMap)

def geoMixedWeight (L : Module.End ℝ E) (Q G : E →L[ℝ] E) :=
  trace ℝ E (Q.toLinearMap * L) / 2 * trace ℝ E (Q.toLinearMap * G.toLinearMap) -
    trace ℝ E (Q.toLinearMap * L * Q.toLinearMap * G.toLinearMap)

theorem geoCutWeight_projection (W : Submodule ℝ E) (G : E →L[ℝ] E) :
    geoCutWeight W.starProjection G = geoProjTrace W G := rfl

theorem geoMixedWeight_one (W : Submodule ℝ E) (G : E →L[ℝ] E) :
    geoMixedWeight 1 W.starProjection G =
      ((finrank ℝ W:ℝ)/2 - 1)*geoProjTrace W G := by
  have h₁ : W.starProjection.toLinearMap * W.starProjection.toLinearMap =
      W.starProjection.toLinearMap := by
    ext x
    exact W.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem x)
  have h₂ : trace ℝ E W.starProjection.toLinearMap = (finrank ℝ W:ℝ) := by
    change trace ℝ E (W.subtype.comp W.orthogonalProjectionOnto.toLinearMap) = _
    rw [LinearMap.trace_comp_comm']
    have he : W.orthogonalProjectionOnto.toLinearMap.comp W.subtype = LinearMap.id := by
      ext x; simp
    rw [he,LinearMap.trace_id]
  rw [geoMixedWeight,mul_one,h₁,h₂,sub_mul,one_mul]
  rfl

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    [MeasurableSpace E] [BorelSpace E] (D : PolarizedModel P)
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)

def geoCutMoment (S : Set A) (G : E → E →L[ℝ] E) :=
  ∫ x, geoProjTrace (geoLiftPlane D e S x) (G x) ∂metricCellMeasure D e S

def geoMixedMoment (S : Set A) (L : Module.End ℝ E) (G : E → E →L[ℝ] E) :=
  ∫ x, geoMixedWeight L (geoLiftPlane D e S x).starProjection (G x) ∂metricCellMeasure D e S

def GeoCutApprox (S T : Set A) (L : Module.End ℝ E) (G : E → E →L[ℝ] E) (q ε : ℝ) : Prop :=
  |geoCutMoment D e T G / q - geoMixedMoment D e S L G| ≤
    ε * (metricCellMeasure D e S).real univ

theorem geoMixedMoment_one {S : Set A} (hs : IntegralProper P S) (G : E → E →L[ℝ] E) :
    geoMixedMoment D e S 1 G = ((dimension P S : ℝ)-1)*geoCutMoment D e S G := by
  rw [geoMixedMoment,geoCutMoment,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [metricCellMeasure_regular D e hs] with x hx
  rw [geoMixedWeight_one,geoLiftPlane,geoPlane_rank _ _ hx]
  push_cast
  ring

end
end Bogomolov