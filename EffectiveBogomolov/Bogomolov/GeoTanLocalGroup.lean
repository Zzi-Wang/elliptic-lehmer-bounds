import Bogomolov.GeoTanConnected
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue
/-! A local group chart and its invariant vector fields. The charts
used here are produced by the projective construction, without an
assumed exponential map or an assumed uniformization. -/
namespace Bogomolov
open Filter Set Topology Module
open scoped ContDiff
noncomputable section

structure GeoAddChart (A E : Type*) [AddCommGroup A] [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  c : A → E
  p : E → A
  c0 : c 0 = 0
  p0 : p 0 = 0
  cc : ContinuousAt c 0
  cp : ContinuousAt p 0
  left : ∀ᶠ a in 𝓝 0, p (c a) = a
  right : ∀ᶠ x in 𝓝 0, c (p x) = x
  plus : AnalyticAt ℝ (fun z : E × E => c (p z.1 + p z.2)) 0
  minus : AnalyticAt ℝ (fun z : E × E => c (p z.1 - p z.2)) 0

theorem geo_holomorphic_two {I A E : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {P : A → I → ℂ}
    {p : E → A} (hp : GeoHolomorphic P p 0) :
    GeoHolomorphic P (fun z : E × E => p z.1) 0 ∧
    GeoHolomorphic P (fun z : E × E => p z.2) 0 := by
  exact ⟨GeoHolomorphic.comp (h := Prod.fst) (b := ((0:E),(0:E))) hp analyticAt_fst,
    GeoHolomorphic.comp (h := Prod.snd) (b := ((0:E),(0:E))) hp analyticAt_snd⟩

def geoAddChartOf {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P) (C : GeoChart D.toKummerPresentation univ 0) :
    let _ := geoTopology D.toKummerPresentation
    GeoAddChart A (geoTangent D.toKummerPresentation univ 0) := by
  let _ := geoTopology D.toKummerPresentation
  obtain ⟨hf,hg⟩ := geo_holomorphic_two C.point_holomorphic
  refine ⟨C.vectorMap,C.pointMap,C.vector_center,C.point_center D,C.vector_continuous,?_,
    (C.point_vector D).mono fun x h => h (mem_univ x),C.vector_point,?_,?_⟩
  · exact C.point_continuous.self_of_nhds
  · exact (C.vector_holomorphic (hf.add D.toKummerPresentation hg)
      (by simp only [Prod.fst_zero,Prod.snd_zero,C.point_center D,add_zero]; exact D.entry_ne _)
      ).restrictScalars
  · exact (C.vector_holomorphic (hf.sub D.toKummerPresentation hg)
      (by simp only [Prod.fst_zero,Prod.snd_zero,C.point_center D,sub_zero]; exact D.entry_ne _)
      ).restrictScalars

def geoAddChart {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P) :
    let _ := geoTopology D.toKummerPresentation
    GeoAddChart A (geoLie D.toKummerPresentation) :=
  geoAddChartOf D (geoAmbientChart D 0)

variable {A E : Type*} [AddCommGroup A] [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (C : GeoAddChart A E)

def GeoAddChart.sumLaw (z : E × E) := C.c (C.p z.1 + C.p z.2)

def GeoAddChart.subLaw (z : E × E) := C.c (C.p z.1 - C.p z.2)

def GeoAddChart.field (v x : E) := fderiv ℝ C.sumLaw (x,0) (0,v)

theorem GeoAddChart.plus_analytic : AnalyticAt ℝ C.sumLaw 0 := C.plus

theorem GeoAddChart.minus_analytic : AnalyticAt ℝ C.subLaw 0 := C.minus

theorem GeoAddChart.field_smooth [CompleteSpace E] (v : E) :
    ContDiffAt ℝ 1 (C.field v) 0 := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ C.sumLaw) (0,0) :=
    C.plus_analytic.fderiv.contDiffAt
  exact (h.comp 0 (f := fun x : E => (x,(0:E))) (contDiffAt_id.prodMk contDiffAt_const)).clm_apply contDiffAt_const

theorem GeoAddChart.zero_direction_right (v : E) : C.field v 0 = v := by
  have hl : HasDerivAt (fun t : ℝ => ((0:E),t • v)) (0,v) 0 := by
    have ht := (hasDerivAt_id' (0:ℝ)).smul_const v
    rw [one_smul] at ht
    exact (hasDerivAt_const _ _).prodMk ht
  have h := C.plus_analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hl (by rw [zero_smul]; rfl)
  have he : (C.sumLaw ∘ (fun t : ℝ => ((0:E),t • v))) =ᶠ[𝓝 0] (fun t => t • v) := by
    have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
      have hh : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
      simpa only [zero_smul] using (hh.continuousAt (x := 0)).tendsto
    filter_upwards [ht.eventually C.right] with t h'
    simp only [Function.comp_apply,GeoAddChart.sumLaw,C.p0,zero_add,h']
  have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  exact (h.congr_of_eventuallyEq he.symm).unique hv

theorem GeoAddChart.sum_derivative (u v : E) :
    fderiv ℝ C.sumLaw 0 (u,v) = u + v := by
  have hl : HasDerivAt (fun t : ℝ => (t • u,(0:E))) (u,0) 0 := by
    have ht := (hasDerivAt_id' (0:ℝ)).smul_const u
    rw [one_smul] at ht
    exact ht.prodMk (hasDerivAt_const _ _)
  have hr : HasDerivAt (fun t : ℝ => ((0:E),t • u)) (0,u) 0 := by
    have ht := (hasDerivAt_id' (0:ℝ)).smul_const u
    rw [one_smul] at ht
    exact (hasDerivAt_const _ _).prodMk ht
  have h₁ := C.plus_analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hl (by rw [zero_smul]; rfl)
  have h₂ := C.plus_analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hr (by rw [zero_smul]; rfl)
  have he : (C.sumLaw ∘ (fun t : ℝ => (t • u,(0:E)))) =
      C.sumLaw ∘ (fun t : ℝ => ((0:E), t • u)) := by
    funext t
    exact congrArg C.c (add_comm _ _)
  rw [he] at h₁
  have h := congrArg (fderiv ℝ C.sumLaw 0)
    (show (u, v) = (u,0)+(0,v) by simp)
  rw [map_add,h₁.unique h₂] at h
  exact h.trans (congrArg₂ (· + ·) (C.zero_direction_right u) (C.zero_direction_right v))

end
end Bogomolov
