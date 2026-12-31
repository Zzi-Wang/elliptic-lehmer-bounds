import Bogomolov.MetricCovolume

/-! Complex directional derivations on a real covering space. The
imaginary direction need not be fixed by a basis choice. Smooth
periodic functions are closed under these derivations and the
derivations commute. -/

open Filter Topology MeasureTheory
open scoped ContDiff
namespace Bogomolov
noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Γ : AddSubgroup E} {f g : E → ℂ}

def MetricPeriodic (Γ : AddSubgroup E) (f : E → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ u ∈ Γ, ∀ x, f (u+x) = f x

def metricPartial (a b : E) (f : E → ℂ) (x : E) :=
  fderiv ℝ f x a - Complex.I * fderiv ℝ f x b

theorem MetricPeriodic.const (Γ : AddSubgroup E) (c : ℂ) :
    MetricPeriodic Γ (fun _ => c) :=
  ⟨contDiff_const,fun _ _ _ => rfl⟩

theorem MetricPeriodic.add (hf : MetricPeriodic Γ f) (hg : MetricPeriodic Γ g) :
    MetricPeriodic Γ (fun x => f x + g x) :=
  ⟨hf.1.add hg.1,fun u hu _ => by simp only [hf.2 u hu,hg.2 u hu]⟩

theorem MetricPeriodic.mul (hf : MetricPeriodic Γ f) (hg : MetricPeriodic Γ g) :
    MetricPeriodic Γ (fun x => f x * g x) :=
  ⟨hf.1.mul hg.1,fun u hu _ => by simp only [hf.2 u hu,hg.2 u hu]⟩

theorem MetricPeriodic.prod (s : Finset ι) {F : ι → E → ℂ}
    (h : ∀ i ∈ s, MetricPeriodic Γ (F i)) :
    MetricPeriodic Γ (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MetricPeriodic.const Γ 1
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

theorem MetricPeriodic.diff (hf : MetricPeriodic Γ f) : Differentiable ℝ f :=
  hf.1.differentiable (by simp)

theorem MetricPeriodic.partial (hf : MetricPeriodic Γ f) (a b : E) :
    MetricPeriodic Γ (metricPartial a b f) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ f) := hf.1.fderiv_right (by simp)
  refine ⟨(h.clm_apply contDiff_const).sub (contDiff_const.mul (h.clm_apply contDiff_const)),?_⟩
  intro u hu x
  unfold metricPartial
  rw [← fderiv_comp_add_left (𝕜 := ℝ) (f := f) u,funext (hf.2 u hu)]

theorem metricPartial_const (a b : E) (c : ℂ) (x : E) :
    metricPartial a b (fun _ => c) x = 0 := by
  simp [metricPartial]

theorem metricPartial_add (a b : E) (hf : MetricPeriodic Γ f)
    (hg : MetricPeriodic Γ g) (x : E) :
    metricPartial a b (fun z => f z + g z) x = metricPartial a b f x + metricPartial a b g x := by
  unfold metricPartial
  rw [fderiv_fun_add (hf.diff x) (hg.diff x)]
  change fderiv ℝ f x a + fderiv ℝ g x a -
    Complex.I * (fderiv ℝ f x b + fderiv ℝ g x b) = _
  ring

theorem metricPartial_mul (a b : E) (hf : MetricPeriodic Γ f)
    (hg : MetricPeriodic Γ g) (x : E) :
    metricPartial a b (fun z => f z * g z) x =
      metricPartial a b f x * g x + f x * metricPartial a b g x := by
  unfold metricPartial
  rw [fderiv_fun_mul (hf.diff x) (hg.diff x)]
  change f x * fderiv ℝ g x a + g x * fderiv ℝ f x a -
    Complex.I * (f x * fderiv ℝ g x b + g x * fderiv ℝ f x b) = _
  ring

theorem metricPartial_prod [DecidableEq ι] (a b : E) (s : Finset ι) {F : ι → E → ℂ}
    (h : ∀ i ∈ s, MetricPeriodic Γ (F i)) (x : E) :
    metricPartial a b (fun z => ∏ i ∈ s, F i z) x =
      ∑ i ∈ s, metricPartial a b (F i) x * ∏ j ∈ s.erase i, F j x := by
  induction s using Finset.induction_on with
  | empty => simp [metricPartial_const]
  | @insert i s hi ih =>
    have hs (j) (hj : j ∈ s) := h j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.prod_insert hi]
    rw [metricPartial_mul a b (h _ (Finset.mem_insert_self ..)) (MetricPeriodic.prod s hs),
      ih hs,Finset.sum_insert hi,Finset.erase_insert hi,Finset.mul_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => ?_)
    have hij : i ≠ j := by rintro rfl; exact hi hj
    rw [Finset.erase_insert_of_ne hij,Finset.prod_insert (fun h' => hi (Finset.mem_of_mem_erase h'))]
    ring

theorem metricPartial_second (hf : MetricPeriodic Γ f) (a b v x : E) :
    fderiv ℝ (metricPartial a b f) x v =
      fderiv ℝ (fderiv ℝ f) x v a - Complex.I * fderiv ℝ (fderiv ℝ f) x v b := by
  have hh : ContDiff ℝ 1 (fderiv ℝ f) := hf.1.fderiv_right (by simp)
  have hd := (hh.differentiable one_ne_zero x).hasFDerivAt
  let L (u : E) := ContinuousLinearMap.apply ℝ ℂ u
  have h (u : E) := (L u).hasFDerivAt.comp x hd
  have he := (h a).fun_sub ((h b).const_mul Complex.I)
  change fderiv ℝ (fun z => (L a ∘ fderiv ℝ f) z -
    Complex.I * (L b ∘ fderiv ℝ f) z) x v = _
  rw [he.fderiv]
  rfl

theorem metricPartial_comm (hf : MetricPeriodic Γ f) (a b c d x : E) :
    metricPartial a b (metricPartial c d f) x = metricPartial c d (metricPartial a b f) x := by
  have he := hf.1.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)
  rw [metricPartial,metricPartial_second hf,metricPartial_second hf,
    metricPartial,metricPartial_second hf,metricPartial_second hf,
    he a c,he a d,he b c,he b d]
  ring


variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {S : Set E}

theorem metric_integrable_bounded {F : Type*} [NormedAddCommGroup F]
    {u : E → F} (h : Continuous u) (hs : Bornology.IsBounded S) : IntegrableOn u S μ :=
  (ContinuousOn.integrableOn_compact hs.isCompact_closure h.continuousOn).mono_set
    subset_closure

theorem MetricPeriodic.integrable (hf : MetricPeriodic Γ f) (hs : Bornology.IsBounded S) :
    IntegrableOn f S μ := metric_integrable_bounded hf.1.continuous hs

variable [Countable Γ] (hS : IsAddFundamentalDomain Γ S μ)
include hS

omit [FiniteDimensional ℝ E] in
theorem MetricPeriodic.translate_integral (hf : MetricPeriodic Γ f) (w : E) :
    (∫ x in S, f (w+x) ∂μ) = ∫ x in S, f x ∂μ := by
  have h := hS.setIntegral_eq (hS.vadd_of_comm w) (f := f)
    (fun u => hf.2 u.val u.property)
  exact ((measurePreserving_add_left μ w).setIntegral_image_emb
    (measurableEmbedding_addLeft w) f S).symm.trans h.symm

theorem MetricPeriodic.fderiv_integral (hf : MetricPeriodic Γ f) (hs : Bornology.IsBounded S) :
    (∫ x in S, fderiv ℝ f x ∂μ) = 0 := by
  have hc : ContDiff ℝ 1 (fun z : E × E => f (z.1+z.2)) :=
    (hf.1.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).comp (contDiff_fst.add contDiff_snd)
  have h := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (x₀ := (0:E))
    (μ := μ) (f := fun y x => f (y+x)) (u := Set.univ) Filter.univ_mem
      hs.isCompact_closure hs.measure_lt_top.ne subset_closure hc.contDiffOn
  simp only [fderiv_comp_add_right,zero_add,fun w => hf.translate_integral hS w] at h
  exact h.unique (hasFDerivAt_const _ _)

theorem MetricPeriodic.direction_integral (hf : MetricPeriodic Γ f) (hs : Bornology.IsBounded S)
    (a : E) : (∫ x in S, fderiv ℝ f x a ∂μ) = 0 := by
  have hc : ContDiff ℝ 1 (fderiv ℝ f) := hf.1.fderiv_right (by simp)
  rw [← ContinuousLinearMap.integral_apply (metric_integrable_bounded hc.continuous hs),
    hf.fderiv_integral hS hs]
  rfl

theorem MetricPeriodic.partial_integral (hf : MetricPeriodic Γ f) (hs : Bornology.IsBounded S)
    (a b : E) : (∫ x in S, metricPartial a b f x ∂μ) = 0 := by
  have hc : ContDiff ℝ 1 (fderiv ℝ f) := hf.1.fderiv_right (by simp)
  have hi (v : E) : IntegrableOn (fun x => fderiv ℝ f x v) S μ :=
    metric_integrable_bounded (hc.clm_apply contDiff_const).continuous hs
  rw [show metricPartial a b f = fun x => fderiv ℝ f x a - Complex.I * fderiv ℝ f x b from rfl,
    integral_sub (hi a) ((hi b).const_mul _),integral_const_mul,hf.direction_integral hS hs,
    hf.direction_integral hS hs,mul_zero,sub_zero]

end
end Bogomolov
