import Bogomolov.MetricDefect
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! Smoothing a local parallelogram equation. The unknown function need
only be continuous near the point and at the origin. The defect is
integrated against an even bump supported in an arbitrarily small ball.
The two translates give the same smooth convolution. -/

open MeasureTheory Metric Filter Topology
open scoped ContDiff Convolution
namespace Bogomolov
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (φ : ContDiffBump (0:E))

theorem metric_bump_zero {y : E} (hy : y ∉ closedBall 0 φ.rOut) : φ.normed μ y = 0 := by
  by_contra h
  have hm : y ∈ Function.support (φ.normed μ) := h
  rw [φ.support_normed_eq] at hm
  exact hy (ball_subset_closedBall hm)

theorem metric_bump_mass :
    (∫ y in closedBall 0 φ.rOut, φ.normed μ y ∂μ) = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hy => metric_bump_zero μ φ hy)]
  exact φ.integral_normed

theorem metric_bump_even (f : E → ℝ) (z : E) :
    (∫ y in closedBall 0 φ.rOut, φ.normed μ y * f (z+y) ∂μ) =
    (∫ y in closedBall 0 φ.rOut, φ.normed μ y * f (z-y) ∂μ) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ hy => by rw [metric_bump_zero μ φ hy,zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ hy => by rw [metric_bump_zero μ φ hy,zero_mul]),
    ← integral_neg_eq_self (fun y => φ.normed μ y * f (z-y)) μ]
  simp only [φ.normed_neg,sub_neg_eq_add]

theorem metric_bump_smooth {f : E → ℝ} {x : E}
    (hf : ∀ a ∈ closedBall x φ.rOut, ∀ y ∈ closedBall (0:E) φ.rOut, ContinuousAt f (a-y)) :
    ContDiffAt ℝ ∞ (fun z => ∫ y in closedBall 0 φ.rOut, φ.normed μ y * f (z-y) ∂μ) x := by
  let T := (fun z : E × E => z.1-z.2) '' (closedBall x φ.rOut ×ˢ closedBall 0 φ.rOut)
  have hT : IsCompact T :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
      (continuous_fst.sub continuous_snd)
  have hc : ContinuousOn f T := by
    rintro _ ⟨⟨a,y⟩,⟨ha,hy⟩,rfl⟩
    exact (hf a ha y hy).continuousWithinAt
  have hi : Integrable (T.indicator f) μ :=
    (integrable_indicator_iff hT.measurableSet).mpr (hc.integrableOn_compact hT)
  have hs : ContDiff ℝ ∞ (φ.normed μ ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] T.indicator f) :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hi.locallyIntegrable
  apply hs.contDiffAt.congr_of_eventuallyEq
  filter_upwards [closedBall_mem_nhds x φ.rOut_pos] with a ha
  rw [convolution_def,setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ hy => by rw [metric_bump_zero μ φ hy,zero_mul])]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  dsimp only
  rw [ContinuousLinearMap.mul_apply']
  by_cases hy : y ∈ closedBall (0:E) φ.rOut
  · rw [Set.indicator_of_mem (show a-y ∈ T from ⟨(a,y),⟨ha,hy⟩,rfl⟩)]
  · rw [metric_bump_zero μ φ hy,zero_mul,zero_mul]

theorem metric_bump_defect {f g : E → ℝ} {z : E}
    (hf : ∀ y ∈ closedBall (0:E) φ.rOut, ContinuousAt f (z+y) ∧ ContinuousAt f (z-y))
    (hg : ∀ y ∈ closedBall (0:E) φ.rOut, ContinuousAt g y) :
    (∫ y in closedBall 0 φ.rOut, φ.normed μ y * localDefect f g (z,y) ∂μ) =
      2 * (∫ y in closedBall 0 φ.rOut, φ.normed μ y * f (z-y) ∂μ) -
        2 * (f z + ∫ y in closedBall 0 φ.rOut, φ.normed μ y * g y ∂μ) := by
  let S := closedBall (0:E) φ.rOut
  have hS := isCompact_closedBall (0:E) φ.rOut
  have ha : IntegrableOn (fun y => φ.normed μ y * f (z+y)) S μ :=
    ContinuousOn.integrableOn_compact hS fun y hy =>
      (φ.continuous_normed.continuousAt.mul
        ((hf y hy).1.comp (continuousAt_const.add continuousAt_id))).continuousWithinAt
  have hb : IntegrableOn (fun y => φ.normed μ y * f (z-y)) S μ :=
    ContinuousOn.integrableOn_compact hS fun y hy =>
      (φ.continuous_normed.continuousAt.mul
        ((hf y hy).2.comp (continuousAt_const.sub continuousAt_id))).continuousWithinAt
  have hc : IntegrableOn (fun y => φ.normed μ y * g y) S μ :=
    ContinuousOn.integrableOn_compact hS fun y hy =>
      (φ.continuous_normed.continuousAt.mul (hg y hy)).continuousWithinAt
  have hd : IntegrableOn (fun y => φ.normed μ y * f z) S μ :=
    (φ.integrable_normed.integrableOn).mul_const _
  have he (y : E) : φ.normed μ y * localDefect f g (z,y) =
      (φ.normed μ y * f (z+y) + φ.normed μ y * f (z-y)) -
      2 * (φ.normed μ y * f z + φ.normed μ y * g y) := by
    unfold localDefect; ring
  simp_rw [he]
  rw [integral_sub (show IntegrableOn (fun y => φ.normed μ y * f (z+y) +
      φ.normed μ y * f (z-y)) S μ from ha.add hb)
      (show IntegrableOn (fun y => 2 * (φ.normed μ y * f z + φ.normed μ y * g y)) S μ
        from (hd.add hc).const_mul _),
    integral_add ha hb,integral_const_mul,integral_add hd hc,integral_mul_const]
  unfold S
  rw [metric_bump_mass,metric_bump_even]
  ring


omit [MeasurableSpace E] [BorelSpace E] in
theorem localDefect_smooth {f g : E → ℝ} {x : E}
    (hf : ∀ᶠ z in 𝓝 x, ContinuousAt f z)
    (hg : ∀ᶠ z in 𝓝 (0:E), ContinuousAt g z)
    (hd : ∀ᶠ z in 𝓝 (x,0), ContDiffAt ℝ ∞ (localDefect f g) z) :
    ContDiffAt ℝ ∞ f x := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let ν : Measure E := Measure.addHaar
  have hp : Tendsto (fun z : E × E => z.1 + z.2) (𝓝 (x,0)) (𝓝 x) := by
    simpa using! ((continuous_fst.add continuous_snd).continuousAt (x := (x,0))).tendsto
  have hm : Tendsto (fun z : E × E => z.1 - z.2) (𝓝 (x,0)) (𝓝 x) := by
    simpa using! ((continuous_fst.sub continuous_snd).continuousAt (x := (x,0))).tendsto
  have h := hd.and (((hp.eventually hf).and (hm.eventually hf)).and
    ((continuous_snd.continuousAt (x := (x,(0:E)))).tendsto.eventually hg))
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  have he (a : E) (ha : a ∈ closedBall x r) (y : E) (hy : y ∈ closedBall 0 r) :=
    hb (show (a,y) ∈ closedBall (x,0) r by
      rw [Metric.mem_closedBall,Prod.dist_eq]
      exact max_le ha hy)
  let b : ContDiffBump (0:E) := ⟨r/2,r,by positivity,by linarith⟩
  let p (a y : E) := b.normed ν y * localDefect f g (a,y)
  have hs : ContDiffOn ℝ ∞ p.uncurry (ball x r ×ˢ closedBall 0 r) := by
    have hu : ContDiffOn ℝ ∞ (localDefect f g) (ball x r ×ˢ closedBall 0 r) :=
      fun z hz => (he _ (ball_subset_closedBall hz.1) _ hz.2).1.contDiffWithinAt
    exact (b.contDiff_normed.comp contDiff_snd).contDiffOn.mul hu
  have hI : ContDiffAt ℝ ∞ (fun a => ∫ y in closedBall 0 r, p a y ∂ν) x :=
    (hs.parametric_integral isOpen_ball (isCompact_closedBall _ _) (Set.Subset.refl _)
      (isCompact_closedBall _ _).measure_ne_top).contDiffAt (ball_mem_nhds x hr)
  have hA := metric_bump_smooth ν b (x := x) (f := f) (fun a ha y hy =>
    (he a ha y hy).2.1.2)
  let B := ∫ y in closedBall 0 r, b.normed ν y * g y ∂ν
  apply ((hA.sub (hI.div_const 2)).sub (contDiffAt_const (c := B))).congr_of_eventuallyEq
  filter_upwards [closedBall_mem_nhds x hr] with a ha
  dsimp only [p]
  rw [metric_bump_defect ν b (f := f) (g := g) (z := a)
    (fun y hy => (he a ha y hy).2.1) (fun y hy => (he a ha y hy).2.2)]
  change f a = _ - _ - (∫ y in closedBall 0 b.rOut, b.normed ν y * g y ∂ν)
  ring

end
end Bogomolov
