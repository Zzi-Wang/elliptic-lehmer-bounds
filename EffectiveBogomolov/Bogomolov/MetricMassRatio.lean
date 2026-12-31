import Bogomolov.MetricCycleImage

/-! Mass comparison between two projective presentations related by a
linear map of universal covers. The change in degree is the average
of the volume factor on the moving tangent planes. -/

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
    {S : Set A} {S' : Set A'} (hs : IntegralProper P S)
    (hS : ∀ x, geoUniform H' e' (L x) ∈ S' ↔ geoUniform H e x ∈ S)
    (hd : dimension P' S' = dimension P S)

include hL in
omit [FiniteDimensional ℝ F] [MeasurableSpace E] [BorelSpace E] in
theorem metricChange_domain (μ : Measure F) :
    IsAddFundamentalDomain (geoPeriods H' e') (L '' geoCell H e) μ := by
  let b := geoPeriodBasis H e
  have he : geoPeriods H' e' =
      (Submodule.span ℤ (range (b.map L.toLinearEquiv))).toAddSubgroup := by
    rw [← ZSpan.map]
    ext y
    refine ⟨fun hy => ?_,?_⟩
    · have h' := (hL (L.symm y)).mp (by rwa [L.apply_symm_apply])
      rw [geoPeriodBasis_span] at h'
      exact ⟨_,h',L.apply_symm_apply _⟩
    · rintro ⟨x,hx,rfl⟩
      apply (hL x).mpr
      rw [geoPeriodBasis_span]
      exact hx
  change IsAddFundamentalDomain _ (L.toLinearEquiv '' ZSpan.fundamentalDomain b) μ
  rw [ZSpan.map_fundamentalDomain]
  exact geo_period_domain he μ

include hL hS hd in
theorem metricChange_cell :
    geoCycleMeasure H' e' S' (geoCell H' e') =
      geoArea F (2*dimension P S) (L '' (geoCell H e ∩ geoPeriodicLift H e S)) := by
  have : Countable (geoPeriods H' e') := geoPeriods_countable H' e'
  have _ := geoCycle_periodic H' e' S'
  have hm : MeasurableSet (L '' geoCell H e) :=
    L.toHomeomorph.measurableEmbedding.measurableSet_image' (geoCell_measurable H e)
  have he : geoPeriodicLift H e S = L ⁻¹' geoPeriodicLift H' e' S' :=
    Set.ext fun x => (hS x).symm
  rw [(geoCycle_cell H' e' S').measure_eq (metricChange_domain H H' e e' L hL _),
    geoCycleMeasure,Measure.restrict_apply hm,hd,he,Set.image_inter_preimage]

variable [Fintype κ] [DecidableEq κ] {T : E → κ → E}
    (hm : ∀ k, Measurable (fun x => T x k))
    (ho : ∀ᵐ x ∂geoProb H e S, Orthonormal ℝ (T x))
    (hT : ∀ᵐ x ∂geoProb H e S, Submodule.span ℝ (range (T x)) = geoLiftPlane H e S x)

include hL hs hS hd hm ho hT in
theorem metricChange_mass :
    geoMass H' e' S' = geoMass H e S *
      ∫ y, metricPlaneFactor L.toContinuousLinearMap (T y) ∂geoProb H e S := by
  have h := metricChange_cell H H' e e' L hL hS hd
  rw [geoMass,geoMass,hd,Measure.real_def,h,mul_assoc]
  exact congrArg (fun x : ℝ => ((dimension P S).factorial:ℝ) * x)
    (metricCycleImage_real H e hs L hm ho hT)

include hL hS hd in
theorem metricChange_sample_mass (he : GeoHermitian H.toKummerPresentation e)
    {g d : ℕ} (hg : ambientDim P = g) (hd' : dimension P S = d) :
    let M := geoSampleAt H e he hs hg hd'
    geoMass H' e' S' = geoMass H e S *
      ∫ y, metricPlaneFactor L.toContinuousLinearMap (M.T y) ∂M.ρ := by
  let M := geoSampleAt H e he hs hg hd'
  have hp : M.ρ = geoProb H e S := geoSampleAt_probability H e he hs hg hd'
  have ho := M.ortho
  have ht := geoSampleAt_plane H e he hs hg hd'
  dsimp only
  rw [geoSampleAt_probability] at ht ⊢
  rw [hp] at ho
  exact metricChange_mass H H' e e' L hL hs hS hd M.hT ho ht

end
end Bogomolov
