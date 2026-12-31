import Bogomolov.ProductUnion
import Bogomolov.MetricDissectionArea

/-! Weighted product integration for a dissection of the regular locus. -/

open Set Filter Topology Matrix MeasureTheory Module
open scoped RealInnerProductSpace ENNReal
namespace Bogomolov
noncomputable section

variable {I A E F κ : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    {S : Set A} (hs : IntegralProper P S)
    [Fintype κ] [DecidableEq κ] {T : E → κ → E}
    (hm : ∀ k, Measurable (fun x => T x k))
    {B : Set E}
    (C : GeoDissection H e S B)
    (hr : B ⊆ geoPeriodicLift H e (geoRegular P S))
    (ho : ∀ᵐ x ∂(geoArea E (2*dimension P S)).restrict B, Orthonormal ℝ (T x))
    (hT : ∀ᵐ x ∂(geoArea E (2*dimension P S)).restrict B,
      Submodule.span ℝ (range (T x)) = geoLiftPlane H e S x)

include C hs hr hm ho hT in
theorem pairDissection_image (hfin : geoArea E (2*dimension P S) B ≠ ∞)
    (L : planePair E ≃L[ℝ] F) {w : F → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ z in L '' pairSet B B, w z ∂geoArea F (2*(2*dimension P S)) =
      ∫⁻ x in B, ∫⁻ y in B, pairWeight L T w (WithLp.toLp 2 (x,y))
        ∂geoArea E (2*dimension P S) ∂geoArea E (2*dimension P S) := by
  have hf (i : ℕ) (z) (hz : z ∈ C.piece i) : ContDiffAt ℝ 1 (C.chart i).param z :=
    ((C.chart i).smooth (C.withinChart i hz)).contDiffAt
  have hi (i : ℕ) : InjOn (C.chart i).param (C.piece i) :=
    (C.chart i).inj.mono (C.withinChart i)
  have hd (i : ℕ) (z) (hz : z ∈ C.piece i) :
      Function.Injective (fderiv ℝ (C.chart i).param z) :=
    (C.chart i).immersion _ (C.withinChart i hz)
  have hsub (i) := mapsTo_iff_image_subset.mp (C.mapsTo i)
  have ht (i : ℕ) : PatchFrame T (C.chart i).param (C.piece i) := by
    have h := metricArea_ae (geoParam_rank _) (C.measurable i) (hf i) (hi i) (hd i)
      (ae_restrict_of_ae_restrict_of_subset (hsub i) (ho.and hT))
    unfold PatchFrame
    filter_upwards [ae_restrict_mem (C.measurable i),h] with z hz h'
    rw [metricDissection_range C hs hr hz]
    exact h'
  have hu : Measurable (fun z : E × E => pairWeight L T w (WithLp.toLp 2 z)) :=
    (pairWeight_measurable hm L hw).comp (MeasurableEquiv.toLp 2 (E × E)).measurable
  rw [pairSet_integral_union C.imageMeasurable C.disjoint C.cover,
    pairSet_double_union C.imageMeasurable C.disjoint C.cover _ hfin hu]
  refine tsum_congr fun i => tsum_congr fun j => ?_
  exact pairPatch_image hm (geoParam_rank _) (C.measurable i) (C.measurable j)
    (hf i) (hi i) (hd i) (hf j) (hi j) (hd j) (ht i) (ht j)
    ((measure_mono (hsub j)).trans_lt hfin.lt_top).ne L hw

end
end Bogomolov
