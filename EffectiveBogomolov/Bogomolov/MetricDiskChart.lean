import Bogomolov.MetricDiskChain
import Bogomolov.GeoTanRealEnd

/-! Isometric complex disc parameters at regular points of curves. -/

open Set Filter Topology Module Metric
open scoped RealInnerProductSpace Gradient
namespace Bogomolov
noncomputable section

variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    (he : GeoHermitian H.toKummerPresentation e) {S : Set A} {x : E}

omit [DecidableEq I] [FiniteDimensional ℝ E] in
include he in
theorem metric_hermitian_line {v : geoLie H.toKummerPresentation} (hv : ‖e v‖ = 1) (z : ℂ) :
    ‖e (z • v)‖ = ‖z‖ := by
  have hJ (u w : geoLie H.toKummerPresentation) :
      ⟪e (Complex.I • u),e (Complex.I • w)⟫ = ⟪e u,e w⟫ := by
    simpa only [geoImag_apply,e.symm_apply_apply] using geoImag_inner H.toKummerPresentation e he
      (e u) (e w)
  have ho : ⟪e v,e (Complex.I • v)⟫ = 0 := by
    have h := hJ v (Complex.I • v)
    rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,inner_neg_right,
      real_inner_comm (e v)] at h
    linarith
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hz : z • v = z.re • v + z.im • (Complex.I • v) := geo_complex_smul z v
  rw [hz,map_add,map_smul,map_smul,norm_add_sq_real,norm_smul,norm_smul,
    real_inner_smul_left,real_inner_smul_right,ho,he,hv,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_one,mul_one,sq_abs,sq_abs,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

include he in
theorem metricCurve_disc (hs : IntegralProper P S) (hd : dimension P S = 1)
    (hx : geoUniform H e x ∈ geoRegular P S) :
    ∃ (g : ℂ → geoLie H.toKummerPresentation) (L : ℂ →ₗᵢ[ℝ] E),
      g 0 = e.symm x ∧ AnalyticAt ℂ g 0 ∧
      HasStrictFDerivAt (e ∘ g) L.toContinuousLinearMap 0 ∧
      (∀ᶠ z in 𝓝 (0:ℂ), e (g z) ∈ geoPeriodicLift H e S) := by
  let C := geoRegularChart H hs hx
  let V := geoPlane H.toKummerPresentation e S (geoUniform H e x)
  have hv : finrank ℝ V = 2 := by rw [geoPlane_rank _ e hx,hd,mul_one]
  let a := stdOrthonormalBasis ℝ V ⟨0,by omega⟩
  let u := geoPlaneCoord H.toKummerPresentation e S (geoUniform H e x) a
  let v := C.inclusion H u
  have hv' : ‖e v‖ = 1 := by
    change ‖e (e.symm a.val)‖ = 1
    rw [e.apply_symm_apply]
    exact (stdOrthonormalBasis ℝ V).norm_eq_one _
  let p : ℂ →L[ℂ] geoTangent H.toKummerPresentation S (geoUniform H e x) :=
    ContinuousLinearMap.toSpanSingleton ℂ u
  let g := fun z => e.symm x + C.inLie H (p z)
  have h₀ : g 0 = e.symm x := by simp only [g,map_zero,C.inLie_zero,add_zero]
  have hg : AnalyticAt ℂ g 0 :=
    analyticAt_const.fun_add ((C.inLie_analytic H).comp_of_eq (p.analyticAt 0) (map_zero _))
  have hi : HasStrictFDerivAt (C.inLie H) (C.inclusion H) (p 0) := by
    rw [map_zero]; exact C.inLie_derivative H
  let T := e.toContinuousLinearEquiv.toContinuousLinearMap
  let W := T.comp (((C.inclusion H).comp p).restrictScalars ℝ)
  have hh : HasStrictFDerivAt (e ∘ g) W 0 :=
    T.hasStrictFDerivAt.comp 0 (((hi.comp 0 p.hasStrictFDerivAt).const_add _).restrictScalars ℝ)
  let L : ℂ →ₗᵢ[ℝ] E := { W.toLinearMap with
    norm_map' := fun z => by
      change ‖e (C.inclusion H (z • u))‖ = ‖z‖
      rw [map_smul]
      exact metric_hermitian_line H e he hv' z }
  refine ⟨g,L,h₀,hg,hh,?_⟩
  have ht : Tendsto p (𝓝 0) (𝓝 0) := by simpa using (p.continuous.continuousAt (x := 0)).tendsto
  filter_upwards [ht.eventually (C.inLie_lift_mem H hs.closed (a := e.symm x) rfl)] with z hz
  rw [geoPeriodicLift,mem_preimage,geoUniform_apply,e.symm_apply_apply]
  exact hz

end
end Bogomolov
