import Bogomolov.GeoTanLog

/-! Global complex-linear lifting for holomorphic additive maps.
The derivative of a local logarithm recovers the map at every point
by taking slopes along the sequence of inverse positive integers. -/
namespace Bogomolov
open Set Filter Module Topology
noncomputable section
variable {I A V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : V →+ A)

def geoExpLift : V →ₗ[ℂ] geoLie D.toKummerPresentation :=
  (fderiv ℂ (geoLog D ∘ f) 0).toLinearMap

theorem geoExpLift_eq {T : V →ₗ[ℂ] geoLie D.toKummerPresentation}
    [FiniteDimensional ℂ V] (hT : ∀ x, geoExp D (T x) = f x) :
    geoExpLift D f = T := by
  have ht : Tendsto T (𝓝 0) (𝓝 0) := by
    simpa using (T.continuous_of_finiteDimensional.continuousAt (x := 0)).tendsto
  have h : geoLog D ∘ f =ᶠ[𝓝 0] T := by
    filter_upwards [ht.eventually (geoLog_exp D)] with y hy
    rw [Function.comp_apply,← hT]
    exact hy
  have hf : HasFDerivAt T T.toContinuousLinearMap 0 := T.toContinuousLinearMap.hasFDerivAt
  rw [geoExpLift,(hf.congr_of_eventuallyEq h).fderiv]
  rfl

include D in
theorem geoExpLift_analytic (hf : GeoHolomorphic P f 0) :
    AnalyticAt ℂ (geoLog D ∘ f) 0 := by
  have ha : AnalyticAt ℂ (geoVec D ∘ f) 0 :=
    (geoAmbientChart D 0).vector_holomorphic hf (by rw [map_zero]; exact D.entry_ne _)
  exact (geoLogChart_analytic D).comp_of_eq ha (by rw [map_zero,geoVec_zero])

theorem geoExpLift_spec (hf : GeoHolomorphic P f 0) (x : V) :
    geoExp D (geoExpLift D f x) = f x := by
  let _ := geoTopology D.toKummerPresentation
  have _ := geo_hausdorff D
  let g := fun t : ℂ => t • x
  let F := geoLog D ∘ f
  have h0 : F 0 = 0 := by simp [F,geoLog_zero]
  have hg : HasDerivAt g x 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℂ)).smul_const x
  have hd : HasDerivAt (F ∘ g) (geoExpLift D f x) 0 :=
    (geoExpLift_analytic D f hf).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg
      (zero_smul ℂ x).symm
  have ht : Tendsto (fun n : ℕ => (n:ℂ)⁻¹) atTop (𝓝[≠] (0:ℂ)) :=
    tendsto_inv₀_cobounded'.comp tendsto_natCast_atTop_cobounded
  have hlim : Tendsto (fun n : ℕ => n • F ((n:ℂ)⁻¹ • x)) atTop (𝓝 (geoExpLift D f x)) := by
    simpa only [Function.comp_def,g,zero_add,zero_smul,h0,sub_zero,inv_inv,
      Nat.cast_smul_eq_nsmul] using hd.tendsto_slope_zero.comp ht
  have hc : Tendsto f (𝓝 0) (𝓝 0) := by
    simpa using (hf.continuousAt D.toKummerPresentation).tendsto
  have hs := ((tendsto_nhdsWithin_iff.mp ht).1.smul_const x)
  rw [zero_smul] at hs
  refine tendsto_nhds_unique_of_eventuallyEq
    (((geoExp_continuous D).continuousAt.tendsto).comp hlim) tendsto_const_nhds ?_
  filter_upwards [(hc.comp hs).eventually (geoExp_log D),eventually_gt_atTop 0] with n hn hpos
  change geoExp D (n • geoLog D (f ((n:ℂ)⁻¹ • x))) = f x
  simp only [Function.comp_apply] at hn
  rw [map_nsmul,hn,← map_nsmul,← Nat.cast_smul_eq_nsmul ℂ,smul_inv_smul₀
    (Nat.cast_ne_zero.mpr hpos.ne')]

end
end Bogomolov