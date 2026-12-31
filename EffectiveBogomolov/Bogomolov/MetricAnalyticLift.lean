import Bogomolov.GeoTanLog

/-! An additive map holomorphic at the origin has a unique complex
linear lift through the exponential. Differentiating the local logarithm
and multiplying small arguments by integers gives the global identity. -/

open Set Filter Topology Module
namespace Bogomolov
noncomputable section

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem metricDerivative_limit {f : W → E} {L : W →L[ℝ] E}
    (hf : HasFDerivAt f L 0) (h₀ : f 0 = 0) (x : W) :
    Tendsto (fun n : ℕ => n • f ((n:ℝ)⁻¹ • x)) atTop (𝓝 (L x)) := by
  have hx : HasDerivAt (fun s : ℝ => s • x) x 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const x
  have hf' : HasFDerivAt f L ((0:ℝ) • x) := by rw [zero_smul]; exact hf
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  have h := (hf'.comp_hasDerivAt 0 hx).tendsto_slope_zero_right.comp ht
  simpa only [Function.comp_def,zero_add,zero_smul,h₀,sub_zero,inv_inv,
    Nat.cast_smul_eq_nsmul] using h

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P)
    [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] (f : W →+ A)

omit [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] in
theorem metricLog_analytic (hf : GeoHolomorphic P f 0) :
    AnalyticAt ℂ (geoLog H ∘ f) 0 := by
  have hu : P (f 0) (H.entry 0) ≠ 0 := by rw [map_zero]; exact H.entry_ne _
  have h : AnalyticAt ℂ (geoVec H ∘ f) 0 := (geoAmbientChart H 0).vector_holomorphic hf hu
  exact (geoLogChart_analytic H).comp_of_eq h (by rw [map_zero,geoVec_zero])

def metricAnalyticLift : W →L[ℂ] geoLie H.toKummerPresentation := fderiv ℂ (geoLog H ∘ f) 0

theorem metricAnalyticLift_exp (hf : GeoHolomorphic P f 0) (x : W) :
    geoExp H (metricAnalyticLift H f x) = f x := by
  let _ := geoTopology H.toKummerPresentation
  have _ := geo_hausdorff H
  have h₀ : (geoLog H ∘ f) 0 = 0 := by rw [Function.comp_apply,map_zero,geoLog_zero]
  have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • x) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).smul_const x)
  have hc : Tendsto f (𝓝 0) (𝓝 0) := by
    simpa using (hf.continuousAt H.toKummerPresentation).tendsto
  have h := metricDerivative_limit
    ((metricLog_analytic H f hf).differentiableAt.hasFDerivAt.restrictScalars ℝ) h₀ x
  apply tendsto_nhds_unique_of_eventuallyEq
    ((geoExp_continuous H).continuousAt.tendsto.comp h) tendsto_const_nhds
  filter_upwards [(hc.comp hi).eventually (geoExp_log H),eventually_gt_atTop 0] with n hn hpos
  change geoExp H (n • geoLog H (f ((n:ℝ)⁻¹ • x))) = f x
  simp only [Function.comp_apply] at hn
  rw [map_nsmul,hn,← map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,
    smul_inv_smul₀ (by positivity)]

omit [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] in
theorem metricAnalyticLift_unique (L : W →L[ℂ] geoLie H.toKummerPresentation)
    (hL : ∀ x, geoExp H (L x) = f x) : metricAnalyticLift H f = L := by
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa using (L.continuous.continuousAt (x := 0)).tendsto
  have he : (geoLog H ∘ f) =ᶠ[𝓝 0] L := by
    filter_upwards [ht.eventually (geoLog_exp H)] with x hx
    rwa [Function.comp_apply,← hL]
  rw [metricAnalyticLift,he.fderiv_eq,L.fderiv]

end
end Bogomolov
