import Bogomolov.GeoTanMassBound
import Bogomolov.GeoTanExpMetric

/-! The full periodic lift has locally finite mass even across
singularities. On compact subsets its mass in a ball of radius r
is bounded by a constant times r to the real dimension. -/
namespace Bogomolov
open Set Filter Topology Module Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section
variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    {S : Set A}

theorem geo_regular_measurable (hs : IntegralProper P S) :
    MeasurableSet (geoPeriodicLift D e (geoRegularOpen P S)) :=
  (geoPeriodicLift_closed D e hs.closed).measurableSet.inter
    (geoPeriodicLift_closed D e (geoBad_closed P S)).measurableSet.compl

theorem geoCycle_regular_measure (hs : IntegralProper P S) :
    geoCycleMeasure D e S =
      (geoArea E (2 * dimension P S)).restrict (geoPeriodicLift D e (geoRegularOpen P S)) := by
  have h : ∀ᵐ y ∂geoCycleMeasure D e S, y ∈ geoPeriodicLift D e (geoRegularOpen P S) :=
    geoCycle_regular_ae D e hs
  rw [← Measure.restrict_eq_self_of_ae_mem h,geoCycleMeasure]
  exact Measure.restrict_restrict_of_subset (preimage_mono (show geoRegularOpen P S ⊆ S from sdiff_subset))

theorem geoCycle_patch_bound (hs : IntegralProper P S) (x : E) :
    ∃ (W : Set E) (C : ℝ≥0∞), W ∈ 𝓝 x ∧ C < ⊤ ∧
      ∀ z : E, ∀ r : ℝ, 0 < r → geoCycleMeasure D e S (ball z r ∩ W) ≤
        C * ENNReal.ofReal r ^ (2 * dimension P S) := by
  classical
  let i := D.entry (geoUniform D e x)
  let a := P (geoUniform D e x) i
  let g := geoLocalRep D e x
  let T := geoPeriodicLift D e (geoRegularOpen P S)
  obtain ⟨K,B,U,hU,_,hB,hl,hinv⟩ := geoLocalRep_metric D e x
  obtain ⟨W,hW,ho,hx⟩ := _root_.eventually_nhds_iff.mp
    ((eventually_mem_set.mpr hU).and (geoLocalRep_eventually D e x))
  have hc (y) (hy : y ∈ W ∩ T) : ContinuousAt g y :=
    hl.continuousOn.continuousAt (mem_of_superset (ho.mem_nhds hy.1)
      (show W ⊆ U from fun _ h => (hW _ h).1))
  have hm (y) (hy : y ∈ W ∩ T) :
      g y ∈ geoSliceSet (locusIdeal P S) i a := by
    obtain ⟨_,_,ha,c,_,he⟩ := hW _ hy.1
    refine ⟨ha,?_⟩
    unfold g
    rw [he]
    exact geo_scaled_point (show geoUniform D e y ∈ S from hy.2.1) _
  have hr (y) (hy : y ∈ W ∩ T) :
      finrank ℂ (geoSlice (geoAffineTangent (locusIdeal P S) (g y)) i) = dimension P S := by
    obtain ⟨_,hi,_,c,hc,he⟩ := hW _ hy.1
    unfold g
    rw [he]
    exact geo_affine_slice_rank (geoRegularOpen_subset P S hy.2) hc hi
  have hk (y) (hy : y ∈ W ∩ T) (z) (hz : z ∈ W ∩ T) :
      dist y z ≤ K * dist (g y) (g z) := hinv y (hW y hy.1).1 z (hW z hz.1).1
  obtain ⟨C,hC,hbound⟩ := geo_coordinate_mass (D.entry_ne _) hc hm hr hk
  let n := 2 * dimension P S
  let b := (2:ℝ) * B
  have hb : 0 < b := by unfold b; positivity
  refine ⟨W,C * (ENNReal.ofReal b)^n,ho.mem_nhds hx,
    ENNReal.mul_lt_top hC (ENNReal.pow_lt_top ENNReal.ofReal_lt_top),fun z r hr => ?_⟩
  rw [geoCycle_regular_measure D e hs,Measure.restrict_apply (measurableSet_ball.inter ho.measurableSet),
    inter_assoc]
  let V := ball z r ∩ (W ∩ T)
  change geoArea E n V ≤ _
  rcases V.eq_empty_or_nonempty with he|he
  · rw [he,measure_empty]
    exact bot_le
  obtain ⟨y,hy⟩ := he
  have hmaps : MapsTo g V (ball (g y) (b*r)) := by
    intro w hw
    have hdist : dist w y < 2 * r := (dist_triangle_right w y z).trans_lt
      (by rw [two_mul]; exact add_lt_add hw.1 hy.1)
    have hw' := hl.dist_le_mul w (hW w hw.2.1).1 y (hW y hy.2.1).1
    refine hw'.trans_lt ?_
    change (B:ℝ)*dist w y < (2*B)*r
    rw [mul_comm (2:ℝ),mul_assoc]
    exact mul_lt_mul_of_pos_left hdist hB
  have hV : MeasurableSet V := measurableSet_ball.inter
    (ho.measurableSet.inter (geo_regular_measurable D e hs))
  refine (hbound V inter_subset_right hV (g y) (b*r) (mul_pos hb hr) hmaps).trans_eq ?_
  rw [ENNReal.ofReal_mul hb.le,mul_pow,← mul_assoc]

theorem geoCycle_growth (hs : IntegralProper P S) {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ z : E, ∀ r : ℝ, 0 < r →
      geoCycleMeasure D e S (ball z r ∩ K) ≤ C * ENNReal.ofReal r ^ (2 * dimension P S) := by
  choose W C hW hC hb using geoCycle_patch_bound D e hs
  obtain ⟨s,_,he⟩ := hK.elim_nhds_subcover W (fun x _ => hW x)
  refine ⟨∑ x ∈ s, C x,ENNReal.sum_lt_top.mpr (fun _ _ => hC _),fun z r hr => ?_⟩
  have h : ball z r ∩ K ⊆ ⋃ x ∈ s, ball z r ∩ W x := by
    intro y hy
    obtain ⟨x,hx⟩ := mem_iUnion.mp (he hy.2)
    obtain ⟨hx',hy'⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hx',hy.1,hy'⟩⟩
  rw [Finset.sum_mul]
  exact (measure_mono h).trans ((measure_biUnion_finset_le s (fun x => ball z r ∩ W x)).trans
    (Finset.sum_le_sum fun x _ => hb x z r hr))

theorem geoCycle_finite_compacts (hs : IntegralProper P S) :
    IsFiniteMeasureOnCompacts (geoCycleMeasure D e S) := by
  constructor
  intro K hK
  obtain ⟨C,hC,hb⟩ := geoCycle_growth D e hs hK
  obtain ⟨r,hr,hsub⟩ := hK.isBounded.subset_ball_lt 0 0
  have h := hb 0 r hr
  rw [inter_eq_right.mpr hsub] at h
  exact h.trans_lt (ENNReal.mul_lt_top hC (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))

theorem geoCycle_cell_finite (hs : IntegralProper P S) :
    geoCycleMeasure D e S (geoCell D e) ≠ ⊤ := by
  have _ := geoCycle_finite_compacts D e hs
  have _ := FiniteDimensional.proper_real E
  exact (geoCell_bounded D e).measure_lt_top.ne

end
end Bogomolov