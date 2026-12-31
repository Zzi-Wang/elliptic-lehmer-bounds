import Bogomolov.MetricArchSample
import Bogomolov.GeoTanRealEnd
import Bogomolov.TraceMoments

/-! Real representations of algebraic endomorphisms on the canonical
Euclidean spaces. A single denominator works simultaneously as soon
as the two traces are identified with intersection numbers. -/
open NumberField Set Module LinearMap
namespace Bogomolov
noncomputable section
variable {I A F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → F} {K : IntermediateField ℚ F}
    {m : ℕ} (D : ProjectiveMetricModel P K m) (H : PolarizedModel P)
    {S : Set A} (hs : IntegralProper P S)

def ProjectiveMetricModel.realRepresentation (v : InfinitePlace K) :
    geoEndRing H →+* Module.End ℝ (archEuclidean P) :=
  (geoExtension (archFiberEmbedding v)).realEnd H (D.archAxes H v)

def ProjectiveMetricModel.sampleMean (v : InfinitePlace K) :=
  (D.sample H hs v).mean

theorem ProjectiveMetricModel.rotation_formula (v : InfinitePlace K) (z : archEuclidean P) :
    D.archAxes H v (Complex.I • (D.archAxes H v).symm z) = D.rotation H v z := by
  rw [← D.rotation_apply,(D.archAxes H v).apply_symm_apply]

theorem ProjectiveMetricModel.mean_realization (v : InfinitePlace K) (n : ℕ)
    (hp : ∀ z ∈ (D.sample H hs v).periods,
      (n:ℝ) • D.sampleMean H hs v z ∈ (D.sample H hs v).periods) :
    ∃ u : geoEndRing H, D.realRepresentation H v u = (n:ℝ) • D.sampleMean H hs v := by
  apply (geoExtension (archFiberEmbedding v)).realEnd_image H (D.archAxes H v)
  · intro z
    let T : Module.End ℝ (archEuclidean P) := D.sampleMean H hs v
    have hT : T (D.rotation H v z) = D.rotation H v (T z) :=
      (D.sample H hs v).mean_complex (D.rotation H v)
        (D.rotation_sq H v) (D.sample_complex H hs v) z
    have ha := congrArg (fun x => (n:ℝ) • T x) (D.rotation_formula H v z)
    have hb := congrArg (fun x => (n:ℝ) • x) hT
    have hc := (D.rotation H v).map_smul (n:ℝ) (T z)
    exact ha.trans (hb.trans (hc.symm.trans (D.rotation_formula H v ((n:ℝ) • T z)).symm))
  · rw [D.sample_periods] at hp
    exact hp

theorem ProjectiveMetricModel.mean_rational
    (hp : ∀ v, ∃ n : ℕ, 0 < n ∧ ∀ z ∈ (D.sample H hs v).periods,
      (n:ℝ) • D.sampleMean H hs v z ∈ (D.sample H hs v).periods) (v : InfinitePlace K) :
    ∃ (n : ℕ) (u : geoEndRing H), 0 < n ∧
      D.realRepresentation H v u = (n:ℝ) • D.sampleMean H hs v := by
  obtain ⟨n,hn,ht⟩ := hp v
  obtain ⟨u,hu⟩ := D.mean_realization H hs v n ht
  exact ⟨n,u,hn,hu⟩

theorem ProjectiveMetricModel.mean_transport
    (ha : GeoAmbientTrace (D.realRepresentation H))
    (hw : GeoWeightedTrace (D.realRepresentation H) (D.sampleMean H hs))
    (hp : ∀ v, ∃ n : ℕ, 0 < n ∧ ∀ z ∈ (D.sample H hs v).periods,
      (n:ℝ) • D.sampleMean H hs v z ∈ (D.sample H hs v).periods) (v : InfinitePlace K) :
    ∃ (n : ℕ) (u : geoEndRing H), 0 < n ∧
      ∀ w, D.realRepresentation H w u = (n:ℝ) • D.sampleMean H hs w := by
  have hr := D.mean_rational H hs hp
  obtain ⟨n,u,hn,hu⟩ := hr v
  exact ⟨n,u,hn,geo_simultaneous_transport ha hw
    (fun w => (D.sample H hs w).mean_symmetric) hr hu⟩

theorem ProjectiveMetricModel.mean_charpoly
    (ha : GeoAmbientTrace (D.realRepresentation H))
    (hw : GeoWeightedTrace (D.realRepresentation H) (D.sampleMean H hs))
    (hp : ∀ v, ∃ n : ℕ, 0 < n ∧ ∀ z ∈ (D.sample H hs v).periods,
      (n:ℝ) • D.sampleMean H hs v z ∈ (D.sample H hs v).periods) (v w : InfinitePlace K) :
    (D.sample H hs v).mean.charpoly = (D.sample H hs w).mean.charpoly :=
  simultaneous_charpoly ha hw (fun a => (D.sample H hs a).mean_symmetric)
    (D.mean_rational H hs hp) v w

end
end Bogomolov

