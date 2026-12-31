import Bogomolov.MetricAffine
import Bogomolov.GeoTanNegligible
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Comparison of the product of the planar Lebesgue measures with
Euclidean volume for a complex orthonormal frame. The two Haar
normalizations are identified by the integral of the same Gaussian. -/

open MeasureTheory Module Matrix Real
open scoped ComplexInnerProductSpace ENNReal
namespace Bogomolov
noncomputable section
attribute [local instance] InnerProductSpace.complexToReal

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem metric_gaussian_mass (ι : Type*) [Fintype ι] :
    (∫ z : ι → ℂ, productWeight z) = 1 := by
  unfold productWeight
  rw [integral_fintype_prod_volume_eq_prod (fun _ : ι => gaussWeight π)]
  simp [gaussWeight_integral Real.pi_pos,Real.pi_ne_zero]

theorem metric_gaussian_preserving (L : E ≃L[ℝ] (ι → ℂ))
    (h : ∀ x, ∑ i, ‖L x i‖^2 = ‖x‖^2) :
    MeasurePreserving L volume volume := by
  have h₁ : ∀ x, productWeight (L x) = Real.exp (-π * ‖x‖^2) := by
    intro x
    rw [← h x,Finset.mul_sum,Real.exp_sum]
    rfl
  let μ := Measure.map L volume
  have : μ.IsAddHaarMeasure := L.isAddHaarMeasure_map volume
  have hi : (∫ z, productWeight z ∂μ) = 1 := by
    unfold μ
    rw [integral_map L.continuous.measurable.aemeasurable
      (productWeight_continuous.measurable.aestronglyMeasurable)]
    simp_rw [h₁]
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm Real.pi_pos,div_self Real.pi_ne_zero,
      Real.one_rpow]
  let c := μ.addHaarScalarFactor volume
  have hm : μ = c • volume := Measure.isAddLeftInvariant_eq_smul _ _
  rw [hm,integral_smul_nnreal_measure,metric_gaussian_mass] at hi
  have hc : c = 1 := by
    apply NNReal.eq
    change (c:ℝ) * 1 = 1 at hi
    simpa using hi
  exact ⟨L.continuous.measurable,hm.trans (by rw [hc,one_smul])⟩

def metricEuclideanProjection (ι : Type*) [Fintype ι] :
    EuclideanSpace ℂ ι ≃L[ℝ] (ι → ℂ) :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℂ)

theorem metricEuclideanProjection_preserving (ι : Type*) [Fintype ι] :
    MeasurePreserving (metricEuclideanProjection ι) volume volume :=
  metric_gaussian_preserving _ fun x => (EuclideanSpace.norm_sq_eq x).symm

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {m : ℕ} (H : PolarizedModel P) (Q : QuarticLift I ℂ m)
    (e : polarizationSpace H ≃ₗ[ℂ] (ι → ℂ))

theorem metric_hermPair_pi (u v : EuclideanSpace ℂ ι) :
    hermPair u.ofLp v.ofLp = inner ℂ u v := by
  rw [PiLp.inner_apply]
  simp only [hermPair,RCLike.inner_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem metric_pi_axes (hQ : Q.represents P) {n : ℕ} (hn : ambientDim P = n) :
    ∃ e : polarizationSpace H ≃ₗ[ℂ] (Fin n → ℂ), ∀ u v,
      hermPair (e u) (e v) = metricHermitian H Q u v := by
  obtain ⟨L,hL⟩ := canonicalComplexCoordinates H Q hQ hn
  let p := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)
  exact ⟨L.trans p.toLinearEquiv,fun u v => (metric_hermPair_pi (L u) (L v)).trans (hL u v)⟩

theorem metric_bad_null {S : Set A} (hS : @IsClosed _ (zariski P) S) (hne : S ≠ Set.univ) :
    volume (geoPeriodicLift H (e.restrictScalars ℝ) S) = 0 := by
  rcases S.eq_empty_or_nonempty with hs | hs
  · simp [geoPeriodicLift,hs]
  let proj := metricEuclideanProjection ι
  let b := (e.restrictScalars ℝ).trans proj.symm.toLinearEquiv
  have hb : MeasurableSet (geoPeriodicLift H (e.restrictScalars ℝ) S) :=
    (geoPeriodicLift_closed H _ hS).measurableSet
  have hdim : dimension P S < ambientDim P :=
    dimension_strict P H.nonzero hs hS H.integral
      ⟨Set.subset_univ _,fun h => hne (Set.eq_univ_of_univ_subset h)⟩
  have h := geo_hausdorff_dimension H b hS hne
    (n := ((2 * ambientDim P : ℕ) : ℝ)) (by exact_mod_cast Nat.mul_lt_mul_of_pos_left hdim (by decide))
  rw [← (metricEuclideanProjection_preserving ι).measure_preimage hb.nullMeasurableSet]
  change volume (geoPeriodicLift H b S) = 0
  rw [← geoArea_volume (geoUniform_dimension H b),geoArea_apply,h,mul_zero]


theorem metric_pi_measure
    (r : polarizationSpace H ≃ₗ[ℝ] E) (hr : ∀ x y, inner ℝ (r x) (r y) = canonicalLevi H Q x y)
    (he : ∀ x y, hermPair (e x) (e y) = metricHermitian H Q x y) :
    MeasurePreserving (r.symm.trans (e.restrictScalars ℝ)) volume volume := by
  let L := r.symm.trans (e.restrictScalars ℝ)
  apply metric_gaussian_preserving L.toContinuousLinearEquiv
  intro x
  change ∑ i, ‖e (r.symm x) i‖^2 = ‖x‖^2
  have h := congrArg Complex.re (he (r.symm x) (r.symm x))
  rw [hermPair_self,Complex.ofReal_re] at h
  change (∑ i, ‖e (r.symm x) i‖^2) = canonicalLevi H Q (r.symm x) (r.symm x) at h
  rwa [← hr,r.apply_symm_apply,real_inner_self_eq_norm_sq] at h

theorem metric_pi_cell (r : polarizationSpace H ≃ₗ[ℝ] E)
    (hr : ∀ x y, inner ℝ (r x) (r y) = canonicalLevi H Q x y)
    (he : ∀ x y, hermPair (e x) (e y) = metricHermitian H Q x y) :
    volume (geoCell H (e.restrictScalars ℝ)) = volume (geoCell H r) := by
  let L := r.symm.trans (e.restrictScalars ℝ)
  let b := geoPeriodBasis H r
  have hl (x : E) : L x ∈ geoPeriods H (e.restrictScalars ℝ) ↔ x ∈ geoPeriods H r := by
    change geoExp H ((e.restrictScalars ℝ).symm ((e.restrictScalars ℝ) (r.symm x))) = 0 ↔ _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hd : geoPeriods H (e.restrictScalars ℝ) =
      (Submodule.span ℤ (Set.range (b.map L))).toAddSubgroup := by
    rw [← ZSpan.map]
    ext y
    refine ⟨fun hy => ?_,?_⟩
    · have h' := (hl (L.symm y)).mp (by rwa [L.apply_symm_apply])
      rw [geoPeriodBasis_span] at h'
      exact ⟨_,h',L.apply_symm_apply _⟩
    · rintro ⟨x,hx,rfl⟩
      apply (hl x).mpr
      rw [geoPeriodBasis_span]
      exact hx
  have hμ : MeasurePreserving L volume volume := metric_pi_measure H Q e r hr he
  have : Countable (geoPeriods H (e.restrictScalars ℝ)) := geoPeriods_countable H _
  have hf := (geoCell_fundamental H (e.restrictScalars ℝ) volume).measure_eq
    (geo_period_domain hd volume)
  rw [hf,← hμ.measure_preimage (ZSpan.fundamentalDomain_measurableSet (b.map L)).nullMeasurableSet,
    ← ZSpan.map_fundamentalDomain,Set.preimage_image_eq _ L.injective]
  rfl

theorem metric_pi_normalization (hQ : Q.represents P)
    (he : ∀ x y, hermPair (e x) (e y) = metricHermitian H Q x y) :
    volume.real (geoCell H (e.restrictScalars ℝ)) = metricPeriodVolume H Q hQ := by
  rw [Measure.real_def,metric_pi_cell H Q e (canonicalCoordinates H Q hQ)
    (canonicalCoordinates_inner H Q hQ) he]
  rfl

end
end Bogomolov
