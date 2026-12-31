import Bogomolov.GeoTanOrbitJoin
import Bogomolov.MetricSelectLevel
import Bogomolov.ArithSelectSquare

/-! Integral flags simultaneously approximating all mixed test
moments over every extension of every archimedean place. The two
choices use a common orbit level, even though the intermediate
subvariety may vary with that level. -/
namespace Bogomolov
open Set NumberField MeasureTheory Filter MvPolynomial
noncomputable section
variable {I A F ι : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → F} {K : IntermediateField ℚ F}
    {n : ℕ} (D : ProjectiveMetricModel P K n) (H : PolarizedModel P)
    (h : ActionField H K)
    [NumberField K] [Finite ι] {ε : ℝ}

theorem geo_select_orbit_cost (hM : OrbitCutMass D H h)
    {G : InfinitePlace K → ι → GeoTestSpace (archEuclidean P)}
    (hG : GeoOrbitTests D H G) (hε : 0 < ε) {B : ℝ} (hB : 0 < B) (r : ℕ) :
    ∀ᶠ k in atTop, ∀ S : Set A, IntegralProper P S → dimension P S = 1+r →
      ∃ (T : Set A) (m : ℕ) (c : ℝ), IntegralProper P T ∧ dimension P T = 1 ∧
        SparseFlag (orbitPair P k) S T r m c ∧ c ≤ B ∧ GeoOrbitApprox D H h S T G k m r ε := by
  induction r generalizing ε B with
  | zero =>
    refine Eventually.of_forall fun k S hs hd => ?_
    have hi : @IsIrreducible _ (zariski (orbitPair P k)) S := by
      rw [H.orbitPair_topology]; exact hs.integral
    refine ⟨S,1,0,hs,hd,.nil hi,hB.le,fun a i => ?_⟩
    have h₀ : 0 ≤ (projectiveDegree P S:ℝ) :=
      (Int.cast_pos (R := ℝ) |>.mpr (projectiveDegree_pos P H.nonzero hs.integral.1)).le
    simpa using mul_nonneg hε.le h₀
  | succ r ih =>
    have htail := ih (half_pos hε) (half_pos hB)
    have hfirst := metric_orbit_select_level D H h hG
      (show 0 < ε/2/r.factorial by positivity)
    filter_upwards [htail,hfirst] with k hk hsel S hs hd
    obtain ⟨m,hm,hcost⟩ := ((hsel S hs).and (ArithPowerCut.eventually_cost
      (P := orbitPair P k) (half_pos hB))).exists
    have hi : @IsIrreducible _ (zariski (orbitPair P k)) S := by
      rw [H.orbitPair_topology]; exact hs.integral
    have hc : @IsClosed _ (zariski (orbitPair P k)) S := by
      rw [H.orbitPair_topology]; exact hs.closed
    have hd' : 2 ≤ dimension (orbitPair P k) S := by
      rw [(H.orbitPair_degree hs.integral.1 k).1]; omega
    obtain ⟨T,ht,hit,⟨f⟩⟩ := ArithPowerCut.exists_cut (H.orbitPair_closed k)
      (orbitPair_nonzero H.nonzero k) hi hc hd' m
    rw [H.orbitPair_topology] at ht hit
    have hT : IntegralProper P T :=
      ⟨ht,hit,fun h => hs.proper (eq_univ_of_univ_subset (h ▸ f.subset))⟩
    obtain ⟨hr,hdeg,hstep⟩ := geo_orbit_power_cut D H h hM hs (by omega) hT f hm
    obtain ⟨U,d,c,hU,hu,hu',hc',happ⟩ := hk T hT (by omega)
    refine ⟨U,_,_,hU,hu,f.flag U r d c hu',?_,
      geo_orbit_join D H h hM hs hd hdeg (Nat.succ_pos _) hu'.flag.pos hε hstep happ⟩
    linarith [hcost _ _ f]

theorem geo_select_orbit (hM : OrbitCutMass D H h)
    {G : InfinitePlace K → ι → GeoTestSpace (archEuclidean P)}
    (hG : GeoOrbitTests D H G) (hε : 0 < ε) (r : ℕ) :
    ∀ᶠ k in atTop, ∀ S : Set A, IntegralProper P S → dimension P S = 1+r →
      ∃ (T : Set A) (m : ℕ) (c : ℝ), IntegralProper P T ∧ dimension P T = 1 ∧
        SparseFlag (orbitPair P k) S T r m c ∧ c ≤ 1 ∧ GeoOrbitApprox D H h S T G k m r ε :=
  geo_select_orbit_cost D H h hM hG hε zero_lt_one r

theorem geo_select_square (u : geoEndRing H) (W : SquareWeights) (σ : Bool)
    (hM : SquareCutMass D H h u W σ)
    {G : InfinitePlace K → ι → GeoTestSpace (GeoSquareSpace P)}
    (hG : GeoSquareTests D H G) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ T : Set A, IntegralProper P T → dimension P T = 1 →
      ∃ (U : Set (A × A)) (m : ℕ) (c : ℝ),
        IntegralProper (segreSquare P) U ∧ dimension (segreSquare P) U = 1 ∧
        SparseFlag (squareBase H u W σ k) (T ×ˢ T) U 1 m c ∧ c ≤ 1 ∧
        GeoSquareApprox D H h T U u W σ G k m ε :=
  (metric_square_select_level D H h u W σ hG hε).mono fun _ hk =>
    arith_select_square D H h u W σ hM hk

end
end Bogomolov