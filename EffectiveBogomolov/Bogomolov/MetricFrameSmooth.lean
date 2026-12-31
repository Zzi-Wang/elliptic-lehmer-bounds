import Bogomolov.MetricRegularity

/-! Smoothness of the canonical complex metric. Local holomorphic
frames on the uniformization satisfy a smooth parallelogram equation,
so the convolution argument applies at every point. -/

open Filter Topology MvPolynomial Projectivization NumberField
open scoped ContDiff
namespace Bogomolov
noncomputable section

variable {I A E : Type*} [Fintype I] [AddCommGroup A] {P : A → I → ℂ}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {m d : ℕ}
    {e : E →+ A} {p q : E → I → ℂ} {x : E}

def metricFrame (P : A → I → ℂ) (e : E →+ A) (p : E → I → ℂ) (x : E) : Prop :=
  AnalyticAt ℂ p x ∧ ∀ᶠ z in 𝓝 x, ∃ a : ℂ, a ≠ 0 ∧ p z = a • P (e z)

theorem metricFrame.near (hp : metricFrame P e p x) :
    ∀ᶠ z in 𝓝 x, metricFrame P e p z :=
  hp.1.eventually_analyticAt.and hp.2.eventually_nhds

theorem metricFrame.valid (hp : metricFrame P e p x) (Q : QuarticLift I ℂ m)
    (hQ : Q.represents P) : Q.valid (p x) := by
  obtain ⟨c,hc,he⟩ := hp.2.self_of_nhds
  rw [he]
  exact Q.valid_scale (Q.valid_of_represents hQ _) hc

theorem metricFrame.class_eq (hp : metricFrame P e p x) (H : KummerPresentation P)
    (hn : p x ≠ 0) : geoClass H (e x) = Projectivization.mk ℂ (p x) hn := by
  obtain ⟨c,_,he⟩ := hp.2.self_of_nhds
  exact ((Projectivization.mk_eq_mk_iff' ..).mpr ⟨c,he.symm⟩).symm

theorem metricFrame.green_continuous (hp : metricFrame P e p x) (Q : QuarticLift I ℂ m)
    (hQ : Q.represents P) : ContinuousAt (Q.green complexValue ∘ p) x := by
  have h : {z | Q.valid (p z)} ∈ 𝓝 x := hp.near.mono fun _ hz => hz.valid Q hQ
  have hs : Tendsto p (𝓝 x) (𝓝[{z | Q.valid z}] p x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hp.1.continuousAt,h⟩
  exact (Q.green_continuous complexValue continuous_norm _ (hp.valid Q hQ)).tendsto.comp hs

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

theorem metric_unit_smooth {u : E → ℂ} (hu : AnalyticAt ℂ u x) (hne : u x ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => Real.log ‖u z‖) x :=
  ((hu.restrictScalars (𝕜 := ℝ)).contDiffAt.norm ℂ hne).log (norm_ne_zero_iff.mpr hne)

variable (H : PolarizedModel P) (Q : QuarticLift I ℂ m) (hQ : Q.represents P)
    [FiniteDimensional ℝ E]

include H hQ in
theorem metricFrame.green_smooth (hp : metricFrame P e p x) (hq : metricFrame P e q 0) :
    ContDiffAt ℝ ∞ (Q.green complexValue ∘ p) x := by
  obtain ⟨u,hu,hn,he⟩ := H.defect_unit Q hQ e hp.1 hq.1 hp.2 hq.2
  apply localDefect_smooth (hp.near.mono fun _ hz => hz.green_continuous Q hQ)
    (hq.near.mono fun _ hz => hz.green_continuous Q hQ)
  filter_upwards [hu.eventually_analyticAt,hu.continuousAt.eventually_ne hn,
    he.eventually_nhds] with z hz hz' hz''
  exact ((metric_unit_smooth hz hz').neg.sub contDiffAt_const).congr_of_eventuallyEq hz''

include hQ in
theorem PolarizedModel.section_smooth
    (hx : GeoHolomorphic P e x) (h₀ : GeoHolomorphic P e 0)
    {s : MvPolynomial I ℂ} (hs : s.IsHomogeneous d) (hn : eval (P (e x)) s ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => -Real.log
      (Q.sectionNorm complexValue d s (geoClass H.toKummerPresentation (e z)))) x := by
  obtain ⟨p,hp⟩ := hx
  obtain ⟨q,hq⟩ := h₀
  change metricFrame P e p x at hp
  change metricFrame P e q 0 at hq
  have hg := hp.green_smooth H Q hQ hq
  have ha := metric_analytic_poly (p := p) (fun i => geo_analytic_coord hp.1 i) s
  have hn' : eval (p x) s ≠ 0 := by
    obtain ⟨a,ha,he⟩ := hp.2.self_of_nhds
    rw [he,hs.eval_smul]
    exact mul_ne_zero (pow_ne_zero _ ha) hn
  have hc := metric_unit_smooth ha hn'
  apply ((contDiffAt_const (c := (d:ℝ))).mul hg |>.sub hc).congr_of_eventuallyEq
  filter_upwards [hp.near,ha.continuousAt.eventually_ne hn'] with z hz hnz
  have hv := hz.valid Q hQ
  rw [hz.class_eq H.toKummerPresentation hv.1,Q.sectionLog_mk complexValue hs hv hnz]
  rfl


variable {F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [DecidableEq I] {T : A → I → F} {K : IntermediateField ℚ F}
    (D : ProjectiveMetricModel T K m) (U : PolarizedModel T) (v : InfinitePlace K)

theorem ProjectiveMetricModel.arch_log_smooth {s : MvPolynomial I ℂ} (hs : s.IsHomogeneous d)
    (a : archTangent U v) (hn : eval (D.cover U v a).val.rep s ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => -Real.log
      ((D.lift.map v.embedding).sectionNorm complexValue d s (D.cover U v z))) a := by
  let V := archFiberModel U v
  unfold ProjectiveMetricModel.cover at hn
  rw [D.archHomeomorph_apply] at hn
  exact V.section_smooth (D.lift.map v.embedding) (D.arch_doubling U v)
    (geoExp_holomorphic V a) (geoExp_holomorphic V 0) hs ((geo_projective_nonzero hs _).mp hn)

theorem ProjectiveMetricModel.arch_frame_smooth (a : archTangent U v) :
    ∃ i : I, (D.cover U v a).val.rep i ≠ 0 ∧
      ContDiffAt ℝ ∞ (fun z => -Real.log
        ((D.lift.map v.embedding).sectionNorm complexValue 1 (X i) (D.cover U v z))) a := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (D.cover U v a).val.rep_ne_zero
  exact ⟨i,hi,D.arch_log_smooth U v (isHomogeneous_X _ _) a (by rw [eval_X]; exact hi)⟩

end
end Bogomolov
