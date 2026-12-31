import Bogomolov.GeoTanCutSelection

/-! Selection of a common orbit level, with norms of both
cutting systems bounded on the fixed set of archimedean fibres. -/
namespace Bogomolov
open Set NumberField MeasureTheory Filter MvPolynomial
noncomputable section
variable {I A F ι : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → F} {K : IntermediateField ℚ F}
    {n : ℕ} (D : ProjectiveMetricModel P K n) (H : PolarizedModel P)
    (h : ActionField H K)

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] [Fintype I]
    [DecidableEq I] [AddCommGroup A] in
theorem geo_segre_proper {S : Set A} (hn : ∀ x, P x ≠ 0) (hs : IntegralProper P S) :
    IntegralProper (segreSquare P) (S ×ˢ S) := by
  refine ⟨geo_segre_closed hn hs.closed,geo_segre_integral hs.integral,fun h => hs.proper ?_⟩
  exact eq_univ_of_forall fun x =>
    (show (x,x) ∈ S ×ˢ S from by rw [h]; exact mem_univ _).1

variable [NumberField K] {ε : ℝ}

theorem geo_orbit_select_level {G : InfinitePlace K → ι → GeoTestSpace (archEuclidean P)}
    (hc : ∀ v, GeoCutControl (archFiberModel H v) (D.archAxes H v) 1 (G v))
    (hε : 0 < ε) : ∀ᶠ k in atTop, GeoOrbitSelected D H h G k ε := by
  choose C hC hM using fun v : InfinitePlace K => D.orbit_cut_model H v
  have hall := eventually_all.mpr fun v =>
    geo_cut_tolerance _ _ (D.archAxes_hermitian H v) (hc v) (hC v) hε
  filter_upwards [hall] with k hk S hs
  refine geo_above_eventually H h hs (fun v V m =>
    GeoSelected (archFiberModel H v) (D.archAxes H v)
      (orbitPair (arithPlaceCoords H v) k) (orbitPair P k) 1 (G v) k ε V m) ?_
  exact fun v V hv => geo_tolerance_selection _ _ _ (hk v) (hC v) (hM v k) hv

theorem geo_square_select_level (u : geoEndRing H) (W : SquareWeights) (σ : Bool)
    {G : InfinitePlace K → ι → GeoTestSpace (GeoSquareSpace P)}
    (hc : ∀ v, GeoCutControl (archFiberModel H v).squareModel
      (squareAxes (archFiberModel H v) (D.archAxes H v))
      (metricBaseBlock (D.realRepresentation H v u) σ W) (G v))
    (hε : 0 < ε) : ∀ᶠ k in atTop, GeoSquareSelected D H h u W σ G k ε := by
  choose C hC hM using fun v : InfinitePlace K => D.square_cut_model H v h u σ W
  have hall := eventually_all.mpr fun v =>
    geo_cut_tolerance _ _ (metricSquare_hermitian _ _ (D.archAxes_hermitian H v)) (hc v) (hC v) hε
  filter_upwards [hall] with k hk T ht _
  refine geo_above_eventually H h ht (fun v V m =>
    GeoSelected (archFiberModel H v).squareModel (squareAxes (archFiberModel H v) (D.archAxes H v))
      (arithPlaceBase H v u W σ k) (squareBase H u W σ k)
      (metricBaseBlock (D.realRepresentation H v u) σ W) (G v) k ε (V ×ˢ V) m) ?_
  exact fun v V hv => geo_tolerance_selection _ _ _ (hk v) (hC v) (hM v k)
    (geo_segre_proper (archFiberModel H v).nonzero hv)

end
end Bogomolov