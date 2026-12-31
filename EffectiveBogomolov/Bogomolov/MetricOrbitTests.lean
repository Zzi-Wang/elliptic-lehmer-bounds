import Bogomolov.MetricMixedMoment
import Bogomolov.GeoTanArchCutTarget

/-! A fixed list of periodic tests recovers the mean, the energy
and all entries of the two weighted projection matrices. Its index
set is the same at every complex place. -/

open Set Module LinearMap InnerProductSpace MeasureTheory NumberField
open scoped RealInnerProductSpace Gradient
namespace Bogomolov
noncomputable section

abbrev MetricOrbitTest (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Unit ⊕ Unit ⊕ Bool × Fin (finrank ℝ E) × Fin (finrank ℝ E)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Γ : AddSubgroup E} {f : E → ℝ}

def metricOrbitTests (f : E → ℝ) : MetricOrbitTest E → GeoTestSpace E :=
  let b := stdOrthonormalBasis ℝ E
  Sum.elim (fun _ x => (f x / 2) • ContinuousLinearMap.id ℝ E)
    (Sum.elim (fun _ x => f x • fderiv ℝ (∇ f) x)
      (fun i x => (if i.1 then f x else f x ^ 2) • rankOne ℝ (b i.2.2) (b i.2.1)))

theorem metricOrbitTests_continuous (hf : Trig Γ f) (i : MetricOrbitTest E) :
    Continuous (metricOrbitTests f i) := by
  have h : ContDiff ℝ 2 f := hf.smooth.of_le (by simp)
  rcases i with _ | _ | ⟨s,i,j⟩
  · exact (h.continuous.div_const _).smul continuous_const
  · exact h.continuous.smul ((geoGradient_smooth h).continuous_fderiv one_ne_zero)
  · cases s
    · exact (h.continuous.pow 2).smul continuous_const
    · exact h.continuous.smul continuous_const

theorem metricOrbitTests_periodic (hf : Trig Γ f) (i : MetricOrbitTest E) :
    ∀ z ∈ Γ, ∀ x, metricOrbitTests f i (z+x) = metricOrbitTests f i x := by
  have h : ContDiff ℝ 2 f := hf.smooth.of_le (by simp)
  have hp : ∀ z ∈ Γ, ∀ x, ∇ f (z+x) = ∇ f x := fun z hz x =>
    congrArg (toDual ℝ E).symm (geo_fderiv_periodic hf.diff (fun _ hg => hf.periodic hg) z hz x)
  intro z hz x
  have hd := geo_fderiv_periodic ((geoGradient_smooth h).differentiable one_ne_zero) hp z hz x
  rcases i with _ | _ | i <;> simp only [metricOrbitTests,Sum.elim_inl,Sum.elim_inr,hd,hf.periodic hz]


variable {I A F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → F} {K : IntermediateField ℚ F}
    {m : ℕ} (D : ProjectiveMetricModel P K m) (H : PolarizedModel P)
    {S : Set A} (hs : IntegralProper P S)
    {g : InfinitePlace K → archEuclidean P → ℝ}
    (hg : ∀ v, Trig (D.sample H hs v).periods (g v))

include hg in
theorem ProjectiveMetricModel.metric_orbit_tests :
    GeoOrbitTests D H (fun v => metricOrbitTests (g v)) := by
  intro v i
  have h := hg v
  rw [D.sample_periods] at h
  exact ⟨metricOrbitTests_continuous h i,metricOrbitTests_periodic h i⟩

include hg in
theorem ProjectiveMetricModel.metric_mixed_tests (u : geoEndRing H) (σ : Bool)
    (W : SquareWeights) (t : ℝ) :
    GeoSquareTests D H (fun v (_ : Unit) =>
      metricMixedTest (D.realRepresentation H v u) σ W t (g v)) := by
  intro v _
  have h := hg v
  rw [D.sample_periods] at h
  exact ⟨metricMixedTest_continuous _ _ _ _ h,
    metricMixedTest_periodic _ _ _ _ _ _ h⟩

end
end Bogomolov
