import Bogomolov.MetricAreaImage
import Bogomolov.GeoTanArchSample

/-! Change of metric on the regular part of an integral projective
cycle. No continuous tangent frame or compact nonsingular model is
needed for the measure identity. -/

open Set Filter Topology Matrix MeasureTheory Module
open scoped RealInnerProductSpace ENNReal
namespace Bogomolov
noncomputable section

variable {I A E F κ : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {H : PolarizedModel P}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E} {S : Set A} {B : Set E}
    (C : GeoDissection H e S B) (hs : IntegralProper P S)
    (hr : B ⊆ geoPeriodicLift H e (geoRegular P S))
    [Fintype κ] [DecidableEq κ] {T : E → κ → E}
    (hm : ∀ k, Measurable (fun x => T x k))
    (ho : ∀ᵐ x ∂(geoArea E (2*dimension P S)).restrict B, Orthonormal ℝ (T x))
    (hT : ∀ᵐ x ∂(geoArea E (2*dimension P S)).restrict B,
      Submodule.span ℝ (range (T x)) = geoLiftPlane H e S x)

omit [BorelSpace E] in
include hs hr in
theorem metricDissection_range {n : ℕ} {z} (hz : z ∈ C.piece n) :
    LinearMap.range (fderiv ℝ (C.chart n).param z).toLinearMap =
      geoLiftPlane H e S ((C.chart n).param z) := by
  have hw := C.withinChart n hz
  exact geoLift_range H e hs (hr (C.mapsTo n hz)) ((C.chart n).smooth hw).differentiableAt
    (Filter.mem_of_superset ((C.chart n).isOpen.mem_nhds hw) (C.chart n).inside)
    (geoParam_rank _) ((C.chart n).immersion z hw)

include C hs hr hm ho hT in
theorem metricDissection_image (L : E ≃L[ℝ] F) :
    geoArea F (2*dimension P S) (L '' B) =
      ∫⁻ y in B, ENNReal.ofReal (metricPlaneFactor L.toContinuousLinearMap (T y))
        ∂geoArea E (2*dimension P S) := by
  let C' := fun n => (C.chart n).param '' C.piece n
  have hmeas (n : ℕ) : MeasurableSet (L '' C' n) :=
    L.toHomeomorph.measurableEmbedding.measurableSet_image' (C.imageMeasurable n)
  have hd : Pairwise (fun i j => Disjoint (L '' C' i) (L '' C' j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨u,hu,rfl⟩ ⟨v,hv,h⟩
    exact Set.disjoint_left.mp (C.disjoint hij) hu (L.injective h ▸ hv)
  rw [← C.cover,image_iUnion,measure_iUnion hd hmeas,lintegral_iUnion C.imageMeasurable C.disjoint]
  apply tsum_congr
  intro n
  have hsub := mapsTo_iff_image_subset.mp (C.mapsTo n)
  have hf (z) (hz : z ∈ C.piece n) : ContDiffAt ℝ 1 (C.chart n).param z :=
    ((C.chart n).smooth (C.withinChart n hz)).contDiffAt
  have hi : InjOn (C.chart n).param (C.piece n) := (C.chart n).inj.mono (C.withinChart n)
  have hd' (z) (hz : z ∈ C.piece n) : Function.Injective (fderiv ℝ (C.chart n).param z) :=
    (C.chart n).immersion _ (C.withinChart n hz)
  have h' := metricArea_ae (geoParam_rank _) (C.measurable n) hf hi hd'
    (ae_restrict_of_ae_restrict_of_subset hsub hT)
  refine metricArea_image (L := L.toContinuousLinearMap) (geoParam_rank _) (C.measurable n) hf hi hd'
    L.injective hm (ae_restrict_of_ae_restrict_of_subset hsub ho) ?_
  filter_upwards [ae_restrict_mem (C.measurable n),h'] with z hz he
  rw [metricDissection_range C hs hr hz]
  exact he

end
end Bogomolov
