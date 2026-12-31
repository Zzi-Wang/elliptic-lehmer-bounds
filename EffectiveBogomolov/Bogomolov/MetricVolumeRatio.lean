import Bogomolov.MetricMassRatio

/-! The real determinant of the relative polarization operator is the
square of the ratio of the ambient degrees. -/

open Set Filter Topology Matrix MeasureTheory Module
open scoped RealInnerProductSpace ENNReal
namespace Bogomolov
noncomputable section

variable {I J A A' E F κ : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    [Fintype J] [DecidableEq J] [AddCommGroup A']
    {P : A → I → ℂ} {P' : A' → J → ℂ} (H : PolarizedModel P) (H' : PolarizedModel P')
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    (e' : geoLie H'.toKummerPresentation ≃ₗ[ℝ] F)
    (L : E ≃L[ℝ] F)
    (hL : ∀ x, L x ∈ geoPeriods H' e' ↔ x ∈ geoPeriods H e)

include hL in
theorem metricChange_volume :
    volume.real (geoCell H' e') = geoJacobian L.toContinuousLinearMap * volume.real (geoCell H e) := by
  have : Countable (geoPeriods H' e') := geoPeriods_countable H' e'
  have hd := L.toLinearEquiv.finrank_eq
  have he : volume (L '' geoCell H e) =
      ENNReal.ofReal (geoJacobian L.toContinuousLinearMap) * volume (geoCell H e) := by
    rw [← geoArea_volume (W := F) hd.symm]
    exact geoArea_linear rfl (L := L.toContinuousLinearMap) L.injective _
  rw [Measure.real_def,Measure.real_def,
    (geoCell_fundamental H' e' volume).measure_eq (metricChange_domain H H' e e' L hL volume),
    he,ENNReal.toReal_mul,ENNReal.toReal_ofReal (geoJacobian_nonneg _)]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    [FiniteDimensional ℝ F] in
theorem metricChange_gram_det (G : Module.End ℝ E) (hG : ∀ x y, ⟪x,G y⟫ = ⟪L x,L y⟫) :
    LinearMap.det G = (geoJacobian L.toContinuousLinearMap)^2 := by
  rw [← geo_gram_det,geoGramMatrix]
  exact (geo_gram_operator_det L.toLinearEquiv.toLinearMap G hG (stdOrthonormalBasis ℝ E)).symm

include hL in
theorem metricChange_determinant (G : Module.End ℝ E) (hG : ∀ x y, ⟪x,G y⟫ = ⟪L x,L y⟫) :
    LinearMap.det G = (geoMass H' e' univ / geoMass H e univ)^2 := by
  have hd : ambientDim P = ambientDim P' := by
    have h := L.toLinearEquiv.finrank_eq
    rw [geoUniform_dimension H e,geoUniform_dimension H' e'] at h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
  have hs : geoMass H' e' univ = geoJacobian L.toContinuousLinearMap * geoMass H e univ := by
    rw [geoMass_univ,geoMass_univ,metricChange_volume H H' e e' L hL,hd]
    ring
  rw [metricChange_gram_det L G hG,hs,mul_div_cancel_right₀ _ (geoMass_univ_pos H e).ne']

end
end Bogomolov
