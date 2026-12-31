import Bogomolov.GeoTanOrientation
import Bogomolov.GeoTanRowStokes

/-! Descent of almost everywhere statements to coordinates and
the oriented area identity in a regular chart. -/
namespace Bogomolov
open Set Filter Module MeasureTheory Topology
open scoped ENNReal
noncomputable section
variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {D : PolarizedModel P} {e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E} {S : Set A}
    (C : GeoLiftPatch D e S) {s : Set (GeoParam (dimension P S))}

theorem GeoLiftPatch.measure (hm : MeasurableSet s) (hs : s ⊆ C.window) :
    (geoCycleMeasure D e S).restrict (C.param '' s) =
      ((volume.restrict s).withDensity
        (fun z => ENNReal.ofReal (areaFactor C.param z))).map C.param := by
  have h : C.param '' s ⊆ geoPeriodicLift D e S :=
    mapsTo_iff_image_subset.mp (fun _ hz => C.inside (hs hz))
  rw [geoCycleMeasure,Measure.restrict_restrict_of_subset h,
    geo_area_measure (geoParam_rank _) hm (fun _ hz => (C.smooth (hs hz)).contDiffAt)
      (C.inj.mono hs) (fun _ hz => C.immersion _ (hs hz)),restrict_withDensity hm]

theorem GeoLiftPatch.ae (hm : MeasurableSet s) (hs : s ⊆ C.window) {p : E → Prop}
    (h : ∀ᵐ y ∂geoCycleMeasure D e S, p y) : ∀ᵐ z ∂volume.restrict s, p (C.param z) := by
  have hc : ContinuousOn C.param s :=
    continuousOn_of_forall_continuousAt fun _ hz => (C.smooth (hs hz)).continuousAt
  have hJ : ContinuousOn (areaFactor C.param) s := continuousOn_of_forall_continuousAt
    fun _ hz => geo_areaFactor_continuousAt (C.smooth (hs hz)).contDiffAt
  have h' := ae_restrict_of_ae (s := C.param '' s) h
  rw [C.measure hm hs] at h'
  have hv := (ae_withDensity_iff' (hJ.aemeasurable hm).ennreal_ofReal).mp
    (ae_of_ae_map ((hc.aemeasurable hm).mono_ac (withDensity_absolutelyContinuous _ _)) h')
  filter_upwards [ae_restrict_mem hm,hv] with z hz hp
  exact hp (ENNReal.ofReal_pos.mpr (geoJacobian_pos (C.immersion _ (hs hz)))).ne'

variable (O : GeoOrientation D e S)

theorem GeoLiftPatch.oriented (hS : IntegralProper P S) (hm : MeasurableSet s)
    (hs : s ⊆ C.window) :
    ∀ᵐ z ∂volume.restrict s, ∀ L : GeoRows (GeoPair (dimension P S)) E,
      areaFactor C.param z * O.jac L (C.param z) =
        (geoRowMatrix L (fderiv ℝ C.param z ∘ geoParamBasis (dimension P S))).det := by
  filter_upwards [ae_restrict_mem hm,C.ae hm hs O.basis,
    C.ae hm hs (geoCycle_regular_ae D e hS)] with z hz hb hr
  have hc := C.smooth (hs hz)
  have hsub : LinearMap.range (fderiv ℝ C.param z).toLinearMap ≤ geoLiftPlane D e S (C.param z) :=
    geoLift_range_le D e hS (geoRegularOpen_subset _ _ hr) hc.differentiableAt
      ((C.isOpen.eventually_mem (hs hz)).mono fun _ h => C.inside h)
  have hJ (v) : fderiv ℝ C.param z (Complex.I • v) = O.J (fderiv ℝ C.param z v) := by
    rw [O.complex]
    exact C.complex (hs hz) v
  exact fun L => (geo_oriented_jacobian O.square hb.1 (hsub.trans hb.2.ge) hJ L).symm

theorem GeoLiftPatch.integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hm : MeasurableSet s) (hs : s ⊆ C.window) {g : E → V}
    (hg : AEStronglyMeasurable g (geoCycleMeasure D e S)) :
    ∫ y in C.param '' s, g y ∂geoCycleMeasure D e S =
      ∫ z in s, areaFactor C.param z • g (C.param z) ∂volume := by
  have h : C.param '' s ⊆ geoPeriodicLift D e S :=
    mapsTo_iff_image_subset.mp (fun _ hz => C.inside (hs hz))
  have ha := hg.restrict (s := C.param '' s)
  rw [geoCycleMeasure,Measure.restrict_restrict_of_subset h] at ha ⊢
  exact geo_area_integral (geoParam_rank _) hm (fun _ hz => (C.smooth (hs hz)).contDiffAt)
    (C.inj.mono hs) (fun _ hz => C.immersion _ (hs hz)) ha

end
end Bogomolov