import Bogomolov.MetricJointGreen

/-! Pulling the joint curvature back to the original complex Lie
algebra. Each factor contributes its own pulled-back Levi form. -/

open Set Filter Topology Module
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {I J A Y ι : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommGroup A] [AddCommGroup Y] [Fintype ι] [DecidableEq ι] {m n d : ℕ}
    {P : A → I → ℂ} {R : Y → J → ℂ} (H : PolarizedModel P) (G : PolarizedModel R)
    (u : ι → Y →+ A)
    (T : ι → geoLie G.toKummerPresentation →L[ℂ] geoLie H.toKummerPresentation)
    (hT : ∀ i z, geoExp H (T i z) = u i (geoExp G z))

include H in
omit [Fintype ι] [DecidableEq ι] [DecidableEq I] in
theorem metricJoint_analytic {i : ι} (h : RegularSeries R (P ∘ u i) d) :
    MetricAnalyticAtZero G P (u i) := by
  obtain ⟨p,c,hp,hc,he⟩ := metricSeries_chart h 0
  have h₀ : formsEval p (R 0) = c 0 • P (u i 0) := funext (he 0)
  exact metricAlgebraic_analytic G _ ⟨d,p,hp,by rw [h₀]; exact smul_ne_zero hc (H.nonzero _),
    fun x => ⟨c x,funext (he x)⟩⟩

def metricJointFrame (z : geoLie G.toKummerPresentation) :=
  metricTensorPoint (fun i => metricOriginFrame H (T i z))

omit [DecidableEq J] in
theorem metricJointFrame_analytic : AnalyticAt ℂ (metricJointFrame H G T) 0 := by
  have h (i : ι) (j : I) :
      AnalyticAt ℂ (fun z => metricOriginFrame H (T i z) j) 0 :=
    geo_analytic_coord ((metricOriginFrame_spec H).1.comp_of_eq
      ((T i).analyticAt 0) (map_zero _)) j
  apply analyticAt_pi_iff.mpr
  intro w
  exact Finset.analyticAt_fun_prod _ (fun i _ => h i (w i))

include hT in
omit [DecidableEq ι] in
theorem metricJointFrame_scale :
    ∀ᶠ z in 𝓝 0, ∃ c : ι → ℂ, (∀ i, c i ≠ 0) ∧
      ∀ i, metricOriginFrame H (T i z) = c i • P (u i (geoExp G z)) := by
  have ha (i) : ∀ᶠ z in 𝓝 0, ∃ d : ℂ, d ≠ 0 ∧
      metricOriginFrame H (T i z) = d • P (u i (geoExp G z)) := by
    have ht : Tendsto (T i) (𝓝 0) (𝓝 0) := by
      simpa using ((T i).continuous.continuousAt (x := 0)).tendsto
    filter_upwards [ht.eventually (metricOriginFrame_spec H).2] with z hz
    rw [← hT]
    exact hz
  filter_upwards [eventually_all.mpr ha] with z hz
  choose c hc he using hz
  exact ⟨c,hc,he⟩

variable (B : PolarizedModel (metricJoint P u))
    (L : geoLie G.toKummerPresentation ≃L[ℂ] geoLie B.toKummerPresentation)
    (hL : ∀ z, geoExp B (L z) = geoExp G z)

include hT hL in
theorem metricJointFrame_spec :
    metricFrame (metricJoint P u) (geoExp B) (metricJointFrame H G T ∘ L.symm) 0 := by
  refine ⟨(metricJointFrame_analytic H G T).comp_of_eq (L.symm.analyticAt 0) (map_zero _),?_⟩
  have ht : Tendsto L.symm (𝓝 0) (𝓝 0) := by simpa using (L.symm.continuous.continuousAt (x := 0)).tendsto
  filter_upwards [ht.eventually (metricJointFrame_scale H G u T hT)] with z hz
  obtain ⟨c,hc,he⟩ := hz
  refine ⟨∏ i, c i,Finset.prod_ne_zero_iff.mpr (fun _ _ => hc _),?_⟩
  rw [Function.comp_apply,metricJointFrame]
  simp_rw [he]
  rw [metricTensorPoint_smul,← hL,L.apply_symm_apply]
  rfl

variable (Q : QuarticLift I ℂ m) (D : QuarticLift (ι → I) ℂ n)
    (hQ : Q.represents P) (hD : D.represents (metricJoint P u))
    (hd : ∀ y, D.step (metricJoint P u y) = metricTensorPoint (fun i => Q.step (P (u i y))))

include hT hQ hD hd in
theorem metricJointFrame_levi (x y : geoLie G.toKummerPresentation) :
    leviPair (D.green complexValue ∘ metricJointFrame H G T) 0 x y =
      ∑ i, canonicalLevi H Q (T i x) (T i y) := by
  let U := T
  let f := Q.green complexValue ∘ metricOriginFrame H
  let c : ℝ := 0
  have hc := metricJoint_green_scale Q hQ D hD hd complexValue
  have he : ∀ᶠ z in 𝓝 0, D.green complexValue (metricJointFrame H G T z) =
      (∑ i, f (U i z)) + c := by
    filter_upwards [metricJointFrame_scale H G u T hT] with z hz
    obtain ⟨s,hs,hz⟩ := hz
    change D.green complexValue (metricJointFrame H G T z) =
      (∑ i, Q.green complexValue (metricOriginFrame H (T i z))) + c
    simp_rw [metricJointFrame,hz]
    exact (hc _ _ hs).trans (add_zero _).symm
  have hf : ContDiffAt ℝ 2 f 0 :=
    ((metricOriginFrame_spec H).green_smooth H Q hQ (metricOriginFrame_spec H)).of_le (by simp)
  have hU (i) : ContDiffAt ℝ 2 f (U i 0) := by rw [map_zero]; exact hf
  have h' (i) : ContDiffAt ℝ 2 (f ∘ U i) 0 :=
    (hU i).comp 0 ((U i).restrictScalars ℝ).contDiff.contDiffAt
  rw [metricLevi_sum Finset.univ h' (h := D.green complexValue ∘ metricJointFrame H G T) he]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [leviPair_linear (U i) (hU i),map_zero]
  exact canonicalLevi_frame H Q hQ (metricOriginFrame_spec H) _ _

include hT hL hQ hD hd in
theorem metricJoint_levi (x y : geoLie G.toKummerPresentation) :
    canonicalLevi B D (L x) (L y) =
      ∑ i, canonicalLevi H Q (T i x) (T i y) := by
  let q := metricJointFrame H G T ∘ L.symm
  have hq := metricJointFrame_spec H G u T hT B L hL
  let t := L.toContinuousLinearMap
  have hf : ContDiffAt ℝ 2 (D.green complexValue ∘ q) (t 0) := by
    rw [map_zero]
    exact (hq.green_smooth B D hD (metricOriginFrame_spec B)).of_le (by simp)
  have he : (D.green complexValue ∘ q) ∘ t = D.green complexValue ∘ metricJointFrame H G T := by
    funext z
    change D.green complexValue (metricJointFrame H G T (L.symm (L z))) = _
    rw [L.symm_apply_apply]
    rfl
  have h := leviPair_linear t hf x y
  rw [he,map_zero,metricJointFrame_levi H G u T hT Q D hQ hD hd] at h
  exact (canonicalLevi_frame B D hD hq (L x) (L y)).symm.trans h.symm

end
end Bogomolov
