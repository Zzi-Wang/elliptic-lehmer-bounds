import Bogomolov.GeoTanDensity
import Bogomolov.GeoTanLiftReal

/-! The periodic geometric measure on an embedded complex subvariety.
The normalization is independent of the projective representatives.
At each regular point it has the density of a real Euclidean plane. -/
namespace Bogomolov
open Set Module Filter Topology Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section

variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A}

def geoCycleMeasure (S : Set A) :=
  (geoArea E (2 * dimension P S)).restrict (geoPeriodicLift D e S)

theorem geoCycle_periodic (S : Set A) :
    VAddInvariantMeasure (geoPeriods D e) E (geoCycleMeasure D e S) := by
  constructor
  intro c s hs
  let L := IsometryEquiv.addLeft c.val
  have he : L ⁻¹' geoPeriodicLift D e S = geoPeriodicLift D e S :=
    Set.ext fun x => geoPeriodicLift_periodic D e S _ c.prop x
  change geoCycleMeasure D e S (L ⁻¹' s) = _
  rw [geoCycleMeasure,Measure.restrict_apply (L.continuous.measurable hs),
    Measure.restrict_apply hs,← he,← preimage_inter,geoArea_apply,geoArea_apply]
  rw [L.hausdorffMeasure_preimage,he]

variable [FiniteDimensional ℝ E]

theorem geoCycle_cell (S : Set A) :
    IsAddFundamentalDomain (geoPeriods D e) (geoCell D e) (geoCycleMeasure D e S) :=
  geoCell_fundamental D e _

theorem geoCycle_mem (hs : @IsClosed _ (zariski P) S) :
    ∀ᵐ y ∂geoCycleMeasure D e S, geoUniform D e y ∈ S :=
  ae_restrict_mem (geoPeriodicLift_closed D e hs).measurableSet

theorem geoCycle_density (hs : IntegralProper P S) {a : E}
    (ha : geoUniform D e a ∈ geoRegular P S) :
    RegularDensity (geoCycleMeasure D e S) (dimension P S) a := by
  let C := geoRegularChart D hs ha
  let V := geoPlane D.toKummerPresentation e S (geoUniform D e a)
  have hd : HasStrictFDerivAt (C.graph D e a) V.subtypeₗᵢ.toContinuousLinearMap 0 :=
    C.graph_derivative D e a
  have hv (U : Set V) (hU : U ∈ 𝓝 0) :
      ∀ᶠ z in 𝓝 (C.graph D e a 0), z ∈ geoPeriodicLift D e S →
        z ∈ C.graph D e a '' U := by
    rw [C.graph_zero]
    exact C.graph_covers D e rfl hU
  have h := geo_area_density (geoPlane_rank _ e ha) hd (C.graph_mem D e hs.closed rfl) hv
  rw [C.graph_zero] at h
  exact h

theorem geoCycle_local_bounds (hs : IntegralProper P S) {a : E}
    (ha : geoUniform D e a ∈ geoRegular P S) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < geoCycleMeasure D e S (ball a r) ∧
      geoCycleMeasure D e S (ball a r) < ⊤ := by
  have h := geoCycle_density D e hs ha
  unfold RegularDensity at h
  have hp : 0 < Real.pi^(dimension P S) / (dimension P S).factorial := by positivity
  filter_upwards [h.eventually (Ioi_mem_nhds hp),self_mem_nhdsWithin] with r hr hr'
  change 0 < r at hr'
  have hm : 0 < (geoCycleMeasure D e S (ball a r)).toReal :=
    by
      have h' := (lt_div_iff₀ (by positivity : 0 < r^(2 * dimension P S))).mp hr
      rwa [zero_mul] at h'
  exact ⟨(ENNReal.toReal_pos_iff.mp hm).1,(ENNReal.toReal_pos_iff.mp hm).2⟩

end
end Bogomolov