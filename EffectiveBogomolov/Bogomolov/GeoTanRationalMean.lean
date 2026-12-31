import Bogomolov.GeoTanMeanPeriods
import Bogomolov.ArchTransport

/-! Unconditional rationality of the mean tangent projection at
each archimedean place of the canonical projective metric. The
denominator comes from oriented periods on the cycle itself. -/
namespace Bogomolov
open NumberField Module MeasureTheory
noncomputable section
variable {I A F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → F} {K : IntermediateField ℚ F}
    {m : ℕ} (D : ProjectiveMetricModel P K m) (H : PolarizedModel P)
    {S : Set A} (hs : IntegralProper P S)

theorem ProjectiveMetricModel.sample_mean_periods (v : InfinitePlace K) :
    ∃ n : ℕ, 0 < n ∧ ∀ z ∈ (D.sample H hs v).periods,
      (n:ℝ) • D.sampleMean H hs v z ∈ (D.sample H hs v).periods := by
  let B := geoExtension (archFiberEmbedding v)
  let e := D.archAxes H v
  have h := geoSample_mean_periods (B.polarized H) e (D.archAxes_hermitian H v)
    (B.proper H.toKummerPresentation hs) (D.rotation H v)
    (fun x => (D.rotation_formula H v x).symm) (D.period_pair H v)
  obtain ⟨n,hn,_,hp⟩ := h
  refine ⟨n,hn,?_⟩
  rw [D.sample_periods]
  unfold ProjectiveMetricModel.sampleMean ProjectiveMetricModel.sample GeoExtension.archSample
  erw [geoSampleAt_mean]
  exact hp

theorem ProjectiveMetricModel.sample_rational (v : InfinitePlace K) :
    ∃ (n : ℕ) (u : geoEndRing H), 0 < n ∧
      D.realRepresentation H v u = (n:ℝ) • D.sampleMean H hs v :=
  D.mean_rational H hs (D.sample_mean_periods H hs) v

end
end Bogomolov