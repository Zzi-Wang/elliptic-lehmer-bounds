import Bogomolov.GeoTanRankTrace

/-! A change of metric in one complex line of the covering vector
space. Its area and curvature formulas hold on every lift plane. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory
open scoped RealInnerProductSpace Gradient
noncomputable section
variable {E I A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P) (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    {S : Set A} {g : E → ℝ} {L : Module.End ℝ E} {q : ℝ}
    (he : GeoHermitian D.toKummerPresentation e) (u : E) (t : ℝ) (ht : 0 < 1+t*‖u‖^2)
open InnerProductSpace

omit [FiniteDimensional ℝ E] [Fintype I] [DecidableEq I] in
theorem geoRotation_square (x : E) : geoRotation D e he (geoRotation D e he x) = -x :=
  geoImag_square _ _ _

def geoRankAxis := geoRankChange (geoRotation_square D e he) u t ht

omit [Fintype I] [DecidableEq I] in
theorem geoRankAxis_hermitian :
    GeoHermitian D.toKummerPresentation (e.trans (geoRankAxis D e he u t ht).toLinearEquiv) := by
  intro v
  let J := geoRotation D e he
  have he' : e (Complex.I • v) = J (e v) := by
    change _ = geoImag _ _ _
    rw [geoImag_apply,e.symm_apply_apply]
  change ‖geoRankUpdate u (J u) t (e (Complex.I • v))‖ = ‖geoRankUpdate u (J u) t (e v)‖
  rw [he',geoRankUpdate_complex (geoRotation_square D e he)]
  exact J.norm_map _

theorem geoRankAxis_area (S : Set A) (x : E) :
    metricAreaScale (geoRankAxis D e he u t ht) (geoLiftPlane D e S x) =
      1 + geoRankCoefficient u t * ‖(geoLiftPlane D e S x).starProjection u‖^2 :=
  geoRankChange_area _ (geoRotation_square D e he)
    (fun _ h => geoImag_preserves _ _ h) ht

theorem geoRankAxis_trace (S : Set A) (x : E)
    (hL : GeoLeviOperator (geoImag D.toKummerPresentation e) L) :
    let R := geoRankAxis D e he u t ht
    metricAreaScale R (geoLiftPlane D e S x) *
      geoLeviTrace D (e.trans R.toLinearEquiv) S (geoLeviChange R L) (R x) =
      geoLeviTrace D e S L x + geoRankCoefficient u t *
        geoMixedWeight L (geoLiftPlane D e S x).starProjection (rankOne ℝ u u) := by
  intro R
  rw [geoLeviTrace,geo_change_plane]
  exact geoRankChange_trace _ (geoRotation_square D e he)
    (fun _ h => geoImag_preserves _ _ h) ht hL.hermitian

def geoRankBound (u : E) (t : ℝ) := 1+|geoRankCoefficient u t| * ‖u‖^2

theorem geoRankAxis_bound (S : Set A) (x : E) :
    |metricAreaScale (geoRankAxis D e he u t ht) (geoLiftPlane D e S x)| ≤ geoRankBound u t := by
  have h := geoJacobian_nonneg
    ((geoRankAxis D e he u t ht).toContinuousLinearMap.comp (geoLiftPlane D e S x).subtypeL)
  change 0 ≤ metricAreaScale (geoRankAxis D e he u t ht) (geoLiftPlane D e S x) at h
  rw [abs_of_nonneg h,geoRankAxis_area]
  exact add_le_add le_rfl (mul_le_mul (le_abs_self _)
    (pow_le_pow_left₀ (norm_nonneg _) ((geoLiftPlane D e S x).norm_starProjection_apply_le u) _)
    (sq_nonneg _) (abs_nonneg _))

end
end Bogomolov