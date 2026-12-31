import Bogomolov.MetricCutTests
import Bogomolov.GeoTanChoiceLevel

/-! Uniform orbit levels for finite systems of continuous periodic
tests. The same bounds apply to all conjugates of each chosen cut. -/

open Set Module NumberField MeasureTheory Filter
namespace Bogomolov
noncomputable section

theorem metricCutControl_continuous {E I A ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (H : PolarizedModel P) (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    (he : GeoHermitian H.toKummerPresentation e) (L : Module.End ℝ E)
    [Finite ι] {G : ι → GeoTestSpace E} (hG : ∀ i, Continuous (G i) ∧
      ∀ z ∈ geoPeriods H e, ∀ x, G i (z+x) = G i x) :
    GeoCutControl H e L G :=
  geo_control_dense H e he (fun hL i _ hε => metricCutTests H e L hL (G i)
    (hG i).1 (hG i).2 hε)

variable {I A F ι : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → F} {K : IntermediateField ℚ F}
    {n : ℕ} (D : ProjectiveMetricModel P K n) (H : PolarizedModel P)
    (h : ActionField H K) [NumberField K] [Finite ι] {ε : ℝ}

theorem metric_orbit_select_level {G : InfinitePlace K → ι → GeoTestSpace (archEuclidean P)}
    (hG : GeoOrbitTests D H G) (hε : 0 < ε) : ∀ᶠ k in atTop, GeoOrbitSelected D H h G k ε :=
  geo_orbit_select_level D H h
    (fun v => metricCutControl_continuous _ _ (D.archAxes_hermitian H v) _ (hG v)) hε

theorem metric_square_select_level (u : geoEndRing H) (W : SquareWeights) (σ : Bool)
    {G : InfinitePlace K → ι → GeoTestSpace (GeoSquareSpace P)}
    (hG : GeoSquareTests D H G) (hε : 0 < ε) :
    ∀ᶠ k in atTop, GeoSquareSelected D H h u W σ G k ε :=
  geo_square_select_level D H h u W σ
    (fun v => metricCutControl_continuous _ _
      (metricSquare_hermitian _ _ (D.archAxes_hermitian H v)) _ (hG v)) hε

end
end Bogomolov
