import Bogomolov.GeoTanDissection

/-! Exact representatives in the half-open period cell and a
decomposition on any nonempty Zariski-open regular subvariety. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory
open scoped ENNReal
noncomputable section
variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E) {S T : Set A}

theorem geoCell_unique (x : E) :
    ∃! g : geoPeriods D e, g.val + x ∈ geoCell D e := by
  rw [geoPeriodBasis_span]
  exact ZSpan.exist_unique_vadd_mem_fundamentalDomain (geoPeriodBasis D e) x

theorem geoCell_bijOn (T : Set A) :
    BijOn (geoUniform D e) (geoCell D e ∩ geoPeriodicLift D e T) T := by
  refine ⟨fun _ h => h.2,?_,?_⟩
  · intro x hx y hy h
    let g : geoPeriods D e :=
      ⟨x-y,show geoUniform D e (x-y) = 0 by rw [map_sub,h,sub_self]⟩
    have hg : g.val+y = x := sub_add_cancel _ _
    have h0 : (0 : geoPeriods D e).val + y = y := zero_add _
    have he := (geoCell_unique D e y).unique (show g.val+y ∈ geoCell D e by rw [hg]; exact hx.1)
      (show (0 : geoPeriods D e).val + y ∈ geoCell D e by rw [h0]; exact hy.1)
    exact hg.symm.trans (he.symm ▸ h0)
  · intro x hx
    obtain ⟨u,rfl⟩ := geoUniform_surjective D e x
    obtain ⟨g,hg,_⟩ := geoCell_unique D e u
    have he : geoUniform D e (g.val+u) = geoUniform D e u := by
      rw [map_add,show geoUniform D e g.val = 0 from g.prop,zero_add]
    exact ⟨_,⟨hg,(geoPeriodicLift_periodic D e T g.val g.prop u).mpr hx⟩,he⟩

variable [MeasurableSpace E] [BorelSpace E]

theorem geoCell_dissection (hs : IntegralProper P S)
    (hr : T ⊆ geoRegular P S) (ht : @IsClosed _ (zariski P) (S \ T)) :
    Nonempty (GeoDissection D e S (geoCell D e ∩ geoPeriodicLift D e T)) := by
  have hs' : T ⊆ S := fun _ h => (hr h).1
  have h : MeasurableSet (geoPeriodicLift D e T) := by
    rw [show T = S \ (S \ T) from (sdiff_sdiff_cancel_left hs').symm]
    exact (geoPeriodicLift_closed D e hs.closed).measurableSet.diff
      (geoPeriodicLift_closed D e ht).measurableSet
  exact geo_dissection D e hs ((geoCell_measurable D e).inter h)
    (inter_subset_right.trans (preimage_mono hr))

theorem geoCycle_restrict_regular (hs : IntegralProper P S) (hr : T ⊆ geoRegular P S)
    (ht : @IsClosed _ (zariski P) (S \ T)) (hne : T.Nonempty) (U : Set E) :
    (geoCycleMeasure D e S).restrict U =
      (geoArea E (2*dimension P S)).restrict (U ∩ geoPeriodicLift D e T) := by
  have hs' : T ⊆ S := fun _ h => (hr h).1
  have h : S \ T ⊂ S := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨sdiff_subset,fun hsub => (hsub (hs' hx)).2 hx⟩
  have hn : geoArea E (2*dimension P S) (geoPeriodicLift D e (S \ T)) = 0 := by
    rw [geoArea_apply,geo_proper_subset_null D e hs ht h (by linarith),mul_zero]
  have hv : MeasurableSet (geoPeriodicLift D e S) :=
    (geoPeriodicLift_closed D e hs.closed).measurableSet
  have hw : MeasurableSet (geoPeriodicLift D e T) := by
    rw [show T = S \ (S \ T) from (sdiff_sdiff_cancel_left hs').symm]
    exact hv.diff (geoPeriodicLift_closed D e ht).measurableSet
  rw [geoCycleMeasure,← Measure.restrict_restrict' hw]
  congr 1
  apply Measure.restrict_congr_set
  have hnot : ∀ᵐ y ∂geoArea E (2*dimension P S), y ∉ geoPeriodicLift D e (S \ T) :=
    ae_iff.mpr (by simpa only [not_not,ofPred_mem_eq] using hn)
  filter_upwards [hnot] with y hy
  exact ⟨fun hs'' => Classical.byContradiction fun h' => hy ⟨hs'',h'⟩,fun ht' => hs' ht'⟩

end
end Bogomolov