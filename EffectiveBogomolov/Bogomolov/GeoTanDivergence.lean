import Bogomolov.GeoTanFlux
import Mathlib.MeasureTheory.Function.L2Space

/-! Coordinate divergence for complex submanifolds, followed by the
compactly supported Euclidean divergence theorem. -/
namespace Bogomolov
open Set Module Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section
variable {W E : Type*} [NormedAddCommGroup W] [NormedAddCommGroup E]
    [InnerProductSpace ℝ W] [InnerProductSpace ℝ E] [FiniteDimensional ℝ W]
    [FiniteDimensional ℝ E] {φ : W → E} {V : E → E} {x : W}

theorem geo_flux_identity (hφ : AnalyticAt ℝ φ x) (hi : Function.Injective (fderiv ℝ φ x))
    (hV : ContDiffAt ℝ 1 V (φ x)) (J : W →ₗ[ℝ] W)
    (hs : ∀ v, J (J v) = -v)
    (hm : ∀ v w, ⟪fderiv ℝ φ x (J v),fderiv ℝ φ x (J w)⟫ =
      ⟪fderiv ℝ φ x v,fderiv ℝ φ x w⟫)
    (hh : ∀ v w, fderiv ℝ (fderiv ℝ φ) x (J v) (J w) = -fderiv ℝ (fderiv ℝ φ) x v w) :
    geoDiv (geoFlux φ V) x =
      areaFactor φ x * geoProjTrace (LinearMap.range (fderiv ℝ φ x).toLinearMap)
        (fderiv ℝ V (φ x)) := by
  have hz : LinearMap.trace ℝ W (geoShape φ V x) = 0 := by
    apply geo_shape_trace hi J hs hm
    intro v w
    rw [geoShape_inner hφ hi hV,geoShape_inner hφ hi hV,hh,inner_neg_right]
  have he : geoDiv (geoPullField φ V) x -
      geoTrace ((geoPseudo (fderiv ℝ φ x)).comp ((fderiv ℝ V (φ x)).comp (fderiv ℝ φ x))) +
      geoTrace ((geoPseudo (fderiv ℝ φ x)).comp
        (fderiv ℝ (fderiv ℝ φ) x (geoPullField φ V x))) = 0 := by
    rw [geoShape,map_add,map_sub] at hz
    exact hz
  unfold geoFlux
  rw [geo_div_smul ((geo_area_smooth hφ hi).differentiableAt one_ne_zero)
    ((geoPullField_smooth hφ hi hV).differentiableAt one_ne_zero),geo_area_derivative hφ hi,
    geoProjTrace_range hi,← mul_add]
  exact congrArg (areaFactor φ x * ·) (by linarith)

variable [MeasurableSpace W] [BorelSpace W]

theorem geo_fderiv_integrable {F : W → W} (hf : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) (v : W) :
    Integrable (fun x => fderiv ℝ F x v) := by
  have h : Continuous (fun x => fderiv ℝ F x v) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact h.integrable_of_hasCompactSupport ((hc.fderiv ℝ).comp_left
    (g := fun L : W →L[ℝ] W => L v) rfl)

theorem geo_fderiv_integral {F : W → W} (hf : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) (v : W) :
    ∫ x, fderiv ℝ F x v = 0 := by
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := volume) (f := fun _ : W => (1:ℝ)) (g := F) (v := v)
    (by simp) (by simpa only [one_smul] using geo_fderiv_integrable hf hc v)
    (by simpa only [one_smul] using
      hf.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable one_ne_zero x)
  simpa using h

theorem geo_div_integral {F : W → W} (hf : ContDiff ℝ 1 F)
    (hc : HasCompactSupport F) :
    ∫ x, geoDiv F x = 0 := by
  let b := stdOrthonormalBasis ℝ W
  have he (x : W) : geoDiv F x = ∑ i, ⟪b i,fderiv ℝ F x (b i)⟫ :=
    LinearMap.trace_eq_sum_inner (fderiv ℝ F x).toLinearMap b
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ =>
    (geo_fderiv_integrable hf hc (b i)).const_inner (𝕜 := ℝ) _)]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_inner (geo_fderiv_integrable hf hc _),geo_fderiv_integral hf hc,inner_zero_right]

end
end Bogomolov