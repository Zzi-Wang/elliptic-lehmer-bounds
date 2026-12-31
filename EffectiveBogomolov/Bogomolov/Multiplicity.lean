import Bogomolov.GeoTanAreaIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
open Set Filter Topology Module MeasureTheory
open scoped ENNReal
namespace Bogomolov
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : Set E} {f : E → E}

def localSingle (f : E → E) := {x | ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ InjOn f U}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem localSingle_open : IsOpen (localSingle f) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨U,hu,hx,hi⟩
  exact ⟨U,fun _ h => ⟨U,hu,h,hi⟩,hu,hx⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem singular_of_not_localSingle {x : E} (hf : ContDiffAt ℝ 1 f x)
    (hx : x ∉ localSingle f) : (fderiv ℝ f x).det = 0 := by
  by_contra h
  let e := (LinearMap.equivOfDetNeZero (fderiv ℝ f x).toLinearMap h).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt f e.toContinuousLinearMap x :=
    hf.hasStrictFDerivAt (hf.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  let u := hs.toOpenPartialHomeomorph f
  exact hx ⟨u.source,u.open_source,hs.mem_toOpenPartialHomeomorph_source,u.injOn⟩

theorem regular_partition (hs : MeasurableSet s) (f : E → E) :
    ∃ T : ℕ → Set E, (⋃ n, T n) = s ∩ localSingle f ∧
      Pairwise (Function.onFun Disjoint T) ∧ (∀ n, MeasurableSet (T n)) ∧
        ∀ n, InjOn f (T n) := by
  apply geo_measurable_pieces (hs.inter localSingle_open.measurableSet) (InjOn f) (injOn_empty f)
  rintro x ⟨_,U,hu,hx,hi⟩
  exact ⟨U,hu.mem_nhds hx,fun _ ht _ => hi.mono ht⟩

def multiplicityAt (f : E → E) (s : Set E) (y : E) : ℝ≥0∞ :=
  Measure.count (f ⁻¹' {y} ∩ s)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem multiplicity_inj (hi : InjOn f s) (y : E) :
    multiplicityAt f s y = (f '' s).indicator (fun _ => (1:ℝ≥0∞)) y := by
  unfold multiplicityAt
  by_cases h : y ∈ f '' s
  · rw [indicator_of_mem h]
    obtain ⟨x,hx,rfl⟩ := h
    have he : f ⁻¹' {f x} ∩ s = {x} := by
      ext a
      exact ⟨fun h => hi h.2 hx h.1,fun he => he.symm ▸ ⟨rfl,hx⟩⟩
    rw [he,Measure.count_singleton]
  · have he : f ⁻¹' {y} ∩ s = ∅ := eq_empty_of_forall_notMem fun x hx =>
      h ⟨x,hx.2,hx.1⟩
    rw [he,measure_empty,indicator_of_notMem h]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem multiplicity_union (T : ℕ → Set E) (hm : ∀ n, MeasurableSet (T n))
    (hd : Pairwise (Function.onFun Disjoint T)) (hc : ∀ n, ContinuousOn f (T n))
    (y : E) : multiplicityAt f (⋃ n, T n) y = ∑' n, multiplicityAt f (T n) y := by
  simp only [multiplicityAt,inter_iUnion]
  exact measure_iUnion (fun i j hij => (hd hij).mono inter_subset_right inter_subset_right)
    (fun i => geo_preimage_measurable (hm i) (hc i) (measurableSet_singleton _))


theorem multiplicity_regular (μ : Measure E) [μ.IsAddHaarMeasure]
    (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) :
    multiplicityAt f s =ᵐ[μ] multiplicityAt f (s ∩ localSingle f) := by
  have hz : μ (f '' (s \ localSingle f)) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := fderiv ℝ f)
      (fun x hx => ((hf x hx.1).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
      (fun x hx => singular_of_not_localSingle (hf x hx.1) hx.2)
  have he : ∀ᵐ y ∂μ, y ∉ f '' (s \ localSingle f) := ae_iff.mpr (measure_mono_null (fun _ h => not_not.mp h) hz)
  filter_upwards [he] with y hy
  unfold multiplicityAt
  congr 1
  ext x
  exact ⟨fun h => ⟨h.1,h.2,by_contra fun hh => hy ⟨x,⟨h.2,hh⟩,h.1⟩⟩,
    fun h => ⟨h.1,h.2.1⟩⟩

theorem regular_integral (μ : Measure E) [μ.IsAddHaarMeasure]
    (hs : MeasurableSet s) (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) (g : E → ℝ≥0∞) :
    (∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det| * g (f x) ∂μ) =
      ∫⁻ x in s ∩ localSingle f, ENNReal.ofReal |(fderiv ℝ f x).det| * g (f x) ∂μ := by
  have hm : MeasurableSet (localSingle f) := localSingle_open.measurableSet
  rw [inter_comm s,← Measure.restrict_restrict hm, ← lintegral_indicator hm]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  by_cases he : x ∈ localSingle f
  · rw [indicator_of_mem he]
  · simp [indicator_of_notMem he,singular_of_not_localSingle (hf x hx) he]


/-- The area formula with multiplicities for differentiable charts of
equal real dimension. The critical values are discarded by Sard's lemma. -/
theorem multiplicity_change_of_variables (μ : Measure E) [μ.IsAddHaarMeasure]
    (hs : MeasurableSet s) (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x)
    (g : E → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ y, multiplicityAt f s y * g y ∂μ) =
      ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det| * g (f x) ∂μ := by
  obtain ⟨T,he,hd,hm,hi⟩ := regular_partition hs f
  have ht (n) : T n ⊆ s :=
    (subset_iUnion T n).trans (he.symm ▸ inter_subset_left)
  have hc (n) : ContinuousOn f (T n) :=
    continuousOn_of_forall_continuousAt fun x hx => (hf x (ht n hx)).continuousAt
  have hme (n) : MeasurableSet (f '' T n) :=
    (hm n).image_of_continuousOn_injOn (hc n) (hi n)
  rw [regular_integral μ hs hf,← he,lintegral_iUnion hm hd]
  calc
    _ = ∫⁻ y, ∑' n, (f '' T n).indicator g y ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [multiplicity_regular μ hf] with y hy
      rw [hy,← he,multiplicity_union _ hm hd hc,← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro n
      rw [multiplicity_inj (hi n)]
      by_cases h : y ∈ f '' T n <;> simp [h]
    _ = _ := by
      rw [lintegral_tsum (fun n => (hg.indicator (hme n)).aemeasurable)]
      apply tsum_congr
      intro n
      rw [lintegral_indicator (hme n)]
      exact lintegral_image_eq_lintegral_abs_det_fderiv_mul μ (hm n) (f' := fderiv ℝ f)
        (fun x hx => ((hf x (ht n hx)).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
          (hi n) g

end
end Bogomolov
