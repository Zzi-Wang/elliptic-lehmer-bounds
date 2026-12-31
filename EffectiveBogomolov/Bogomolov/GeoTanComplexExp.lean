import Bogomolov.GeoTanCover
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
/-! Holomorphy of the global exponential. Differentiability propagates
by translations. The one-variable Cauchy theorem then applies on each
complex coordinate line, and the addition law recombines the lines. -/
namespace Bogomolov
open Filter Set Topology Module
noncomputable section
variable {A E : Type*} [AddCommGroup A] [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E] (C : GeoAddChart A E)
    {f : E →+ A}

omit [CompleteSpace E] in
theorem GeoAddChart.complex_derivative
    (hd : HasStrictFDerivAt (C.c ∘ f) (ContinuousLinearMap.id ℝ E) 0) :
    HasFDerivAt (C.c ∘ f) (ContinuousLinearMap.id ℂ E) 0 :=
  hasFDerivAt_of_restrictScalars ℝ hd.hasFDerivAt rfl

theorem GeoAddChart.exp_differentiable (ha : AnalyticAt ℂ C.sumLaw 0)
    (hf : Continuous f) (hd : HasStrictFDerivAt (C.c ∘ f) (ContinuousLinearMap.id ℝ E) 0) :
    ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ (C.c ∘ f) x := by
  let g := C.c ∘ f
  have h0 : g 0 = 0 := by rw [show g 0 = C.c (f 0) from rfl,map_zero,C.c0]
  have hg : DifferentiableAt ℂ g 0 := (C.complex_derivative hd).differentiableAt
  have he : ∀ᶠ x in 𝓝 0, C.p (g x) = f x := by
    have ht : Tendsto f (𝓝 0) (𝓝 0) := by simpa using (hf.continuousAt (x := 0)).tendsto
    exact ht.eventually C.left
  have hpair : Tendsto (fun x => (g x, (0:E))) (𝓝 0) (𝓝 0) := by
    have ht : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [h0] using hg.continuousAt.tendsto
    exact ht.prodMk_nhds tendsto_const_nhds
  filter_upwards [hpair.eventually ha.eventually_analyticAt,he] with x hx he'
  let t := fun y => y-x
  have ht : DifferentiableAt ℂ t x := differentiableAt_id.sub_const _
  have htx : t x = 0 := sub_self _
  have hq : DifferentiableAt ℂ (fun y => (g x,g (t y))) x :=
    (differentiableAt_const (g x)).prodMk
      ((show DifferentiableAt ℂ g (t x) by rw [htx]; exact hg).comp _ ht)
  have hw : DifferentiableAt ℂ C.sumLaw (g x,g (t x)) := by
    rw [htx,h0]
    exact hx.differentiableAt
  apply (hw.comp x (f := fun y => (g x,g (t y))) hq).congr_of_eventuallyEq
  have ht' : Tendsto t (𝓝 x) (𝓝 0) := htx ▸ ht.continuousAt.tendsto
  filter_upwards [ht'.eventually he] with y hy
  simp only [Function.comp_apply,GeoAddChart.sumLaw,he',hy,← map_add,t,add_sub_cancel]

theorem GeoAddChart.exp_line (ha : AnalyticAt ℂ C.sumLaw 0)
    (hf : Continuous f) (hd : HasStrictFDerivAt (C.c ∘ f) (ContinuousLinearMap.id ℝ E) 0)
    (v : E) : AnalyticAt ℂ (fun t : ℂ => C.c (f (t • v))) 0 := by
  let L := ContinuousLinearMap.toSpanSingleton ℂ v
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa using (L.continuous.continuousAt (x := 0)).tendsto
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [ht.eventually (C.exp_differentiable ha hf hd)] with z hz
  exact hz.comp z (L.differentiableAt)

omit [IsScalarTower ℝ ℂ E] [CompleteSpace E] in
theorem GeoAddChart.exp_add (ha : AnalyticAt ℂ C.sumLaw 0) (hf : Continuous f)
    (L M : E →L[ℂ] E) (hL : AnalyticAt ℂ (C.c ∘ f ∘ L) 0)
    (hM : AnalyticAt ℂ (C.c ∘ f ∘ M) 0) :
    AnalyticAt ℂ (C.c ∘ f ∘ ⇑(L+M)) 0 := by
  have hc (T : E →L[ℂ] E) : ∀ᶠ x in 𝓝 0, C.p (C.c (f (T x))) = f (T x) := by
    have ht : Tendsto (f ∘ T) (𝓝 0) (𝓝 0) := by
      simpa using ((hf.comp T.continuous).continuousAt (x := 0)).tendsto
    exact ht.eventually C.left
  have he := ha.comp_of_eq (hL.prod hM)
    (by simp only [Function.comp_apply,map_zero,C.c0]; rfl)
  refine he.congr ?_
  filter_upwards [hc L,hc M] with x hx hy
  simp only [Function.comp_apply,GeoAddChart.sumLaw,hx,hy,← map_add]
  rfl

theorem GeoAddChart.exp_analytic [FiniteDimensional ℂ E]
    (ha : AnalyticAt ℂ C.sumLaw 0) (hf : Continuous f)
    (hd : HasStrictFDerivAt (C.c ∘ f) (ContinuousLinearMap.id ℝ E) 0) :
    AnalyticAt ℂ (C.c ∘ f) 0 := by
  classical
  let b := finBasis ℂ E
  let L := fun i => (b.coord i).toContinuousLinearMap.smulRight (b i)
  have hb (t : Finset (Fin (finrank ℂ E))) :
      AnalyticAt ℂ (C.c ∘ f ∘ ⇑(∑ i ∈ t, L i)) 0 := by
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact analyticAt_const (𝕜 := ℂ) (v := C.c (f 0)) (x := (0:E))
    | @insert a t han ih =>
      rw [Finset.sum_insert han]
      apply C.exp_add ha hf _ _ _ ih
      exact (C.exp_line ha hf hd (b a)).comp_of_eq
        ((b.coord a).toContinuousLinearMap.analyticAt 0) (map_zero _)
  have he : ∑ i, L i = ContinuousLinearMap.id ℂ E := by
    ext x
    change ContinuousLinearMap.apply ℂ E x (∑ i, L i) = _
    rw [map_sum]
    exact b.sum_repr x
  have h := hb Finset.univ
  rw [he] at h
  exact h

end
end Bogomolov
