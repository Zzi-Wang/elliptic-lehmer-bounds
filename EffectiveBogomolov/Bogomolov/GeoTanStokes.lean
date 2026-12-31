import Bogomolov.GeoTanCost

/-! Vanishing first variation for the entire periodic algebraic cycle.
The exceptional part has Hausdorff codimension at least two. The
uniform local mass bound controls the derivatives of the cutoffs, so
there is no residual term supported on the singular locus. -/
namespace Bogomolov
open Set Module Filter Topology Metric MeasureTheory
open scoped ENNReal
noncomputable section
variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A}

theorem geo_avoid_bad_by_cutoff (he : GeoHermitian D.toKummerPresentation e)
    (hs : IntegralProper P S) {V : E → E} (hv : ContDiff ℝ 1 V)
    (hc : HasCompactSupport V) {b : E → ℝ} (hb : ContDiff ℝ 1 b)
    {U : Set E} (ho : IsOpen U)
    (hU : tsupport V ∩ geoPeriodicLift D e (geoBad P S) ⊆ U)
    (h : ∀ x ∈ U, b x = 0) :
    geoFirstVariation D e S V = geoFirstVariation D e S (V - b • V) := by
  have hz : geoFirstVariation D e S (b • V) = 0 := by
    refine geo_off_bad_stokes D e he hs (hb.smul hv) hc.smul_left ?_
    intro x hx hn
    have hx' : x ∈ tsupport V := tsupport_smul_subset_right b V hx
    have hnot : x ∉ tsupport (b • V) := by
      apply notMem_tsupport_iff_eventuallyEq.mpr
      filter_upwards [ho.mem_nhds (hU ⟨hx',hn⟩)] with y hy
      change b y • V y = 0
      rw [h y hy,zero_smul]
    exact hnot hx
  rw [geoFirstVariation_sub D e hs hv (hb.smul hv) hc hc.smul_left,hz,sub_zero]

theorem geo_singular_stokes (he : GeoHermitian D.toKummerPresentation e)
    (hs : IntegralProper P S) {V : E → E} (hv : ContDiff ℝ 1 V) (hc : HasCompactSupport V)
    {n : ℕ} (hn : 0 < n) (hd : 2 * dimension P S = n+1) :
    geoFirstVariation D e S V = 0 := by
  let Z := geoPeriodicLift D e (geoBad P S)
  have hz : Measure.hausdorffMeasure (n:ℝ) Z = 0 := by
    refine geo_proper_subset_null D e hs (geoBad_closed P S)
      (geoBad_strict D.closed D.nonzero hs.closed hs.integral) ?_
    rw [hd,Nat.cast_add,Nat.cast_one]
    linarith
  have hK : IsCompact (tsupport V ∩ Z) :=
    hc.isCompact.inter_right (geoPeriodicLift_closed D e (geoBad_closed P S))
  have hz' := measure_mono_null (inter_subset_right (s := tsupport V)) hz
  obtain ⟨B,hB,hg⟩ := geoCycle_growth D e hs hc.isCompact
  rw [hd] at hg
  obtain ⟨M₁,h₁⟩ := hc.exists_bound_of_continuous hv.continuous
  obtain ⟨M₂,h₂⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hv.continuous_fderiv one_ne_zero)
  let M := max M₁ M₂
  have hM : 0 ≤ M := (norm_nonneg _).trans ((h₁ 0).trans (le_max_left _ _))
  obtain ⟨c,hc',hcut⟩ := geo_cut_finite E
  let C := (finrank ℝ E : ℝ) * M * (B.toReal * c * 3^(n+1))
  have hC : 0 ≤ C := by unfold C; positivity
  have hbound (ε : ℝ) (hε : 0 < ε) : ‖geoFirstVariation D e S V‖ ≤ C * ε := by
    obtain ⟨s,x,r,hr,hr',hcov,hsum⟩ := geo_small_cover hK hn hz' hε
    obtain ⟨b,hb,_,h0,he'⟩ := hcut x r hr hr' s
    have ho : IsOpen (⋃ i ∈ s, ball (x i) (r i)) :=
      isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
    rw [geo_avoid_bad_by_cutoff D e he hs hv hc hb ho hcov h0]
    exact (geo_cut_variation D e hs hv hc hM (fun y => (h₁ y).trans (le_max_left _ _))
      (fun y => (h₂ y).trans (le_max_right _ _)) hB hg hc' hr hb he').trans
      (mul_le_mul_of_nonneg_left hsum.le hC)
  have ht : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun ε : ℝ => C * ε) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  exact norm_le_zero_iff.mp (ge_of_tendsto ht
    (eventually_mem_nhdsWithin.mono fun ε hε => hbound ε hε))

theorem geo_stokes (he : GeoHermitian D.toKummerPresentation e)
    (hs : IntegralProper P S) {V : E → E} (hv : ContDiff ℝ 1 V) (hc : HasCompactSupport V) :
    geoFirstVariation D e S V = 0 := by
  by_cases h : dimension P S = 0
  · refine geo_off_bad_stokes D e he hs hv hc fun y _ hy => ?_
    have hlt := geoBad_dim D.closed D.nonzero hs.closed hs.integral ⟨_,hy⟩
    omega
  · exact geo_singular_stokes D e he hs hv hc (n := 2 * dimension P S - 1)
      (by omega) (by omega)

end
end Bogomolov