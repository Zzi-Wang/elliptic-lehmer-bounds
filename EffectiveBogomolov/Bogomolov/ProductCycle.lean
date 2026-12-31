import Bogomolov.ProductRegular
import Bogomolov.ProductDissection

/-! A weighted product formula over a full period cell, including
the removal of both singular sets. -/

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
    (ho : ∀ᵐ x ∂geoProb H e S, Orthonormal ℝ (T x))
    (hT : ∀ᵐ x ∂geoProb H e S, Submodule.span ℝ (range (T x)) = geoLiftPlane H e S x)

include hs hm ho hT in
theorem pairCycle_image (L : planePair E ≃L[ℝ] F) {w : F → ℝ≥0∞} (hw : Measurable w) :
    let B := geoCell H e ∩ geoPeriodicLift H e S
    ∫⁻ z in L '' pairSet B B, w z ∂geoArea F (2*(2*dimension P S)) =
      ∫⁻ x in geoCell H e, ∫⁻ y in geoCell H e, pairWeight L T w (WithLp.toLp 2 (x,y))
        ∂geoCycleMeasure H e S ∂geoCycleMeasure H e S := by
  let R := geoRegularOpen P S
  have ht : @IsClosed _ (zariski P) (S \ R) := by
    change @IsClosed _ (zariski P) (S \ (S \ geoBad P S))
    rw [sdiff_sdiff_cancel_left (geoBad_subset hs.closed)]
    exact geoBad_closed P S
  have hne : R.Nonempty := by
    obtain ⟨x,hx,hx'⟩ := Set.exists_of_ssubset
      (geoBad_strict H.closed H.nonzero hs.closed hs.integral)
    exact ⟨x,hx,hx'⟩
  have hr : R ⊆ geoRegular P S := geoRegularOpen_subset P S
  have hm' := geoCycle_restrict_regular H e hs hr ht hne (geoCell H e)
  have ho' := (geoProb_ae_iff H e hs).mp ho
  have hT' := (geoProb_ae_iff H e hs).mp hT
  have hfin := geoCycle_cell_finite H e hs
  have hfin' := congrArg (fun μ : Measure E => μ univ) hm'
  simp only [Measure.restrict_apply_univ] at hfin'
  rw [hfin'] at hfin
  rw [hm'] at ho' hT'
  dsimp only
  rw [pairSet_regular H e hs L,hm']
  obtain ⟨C⟩ := geoCell_dissection H e hs hr ht
  exact pairDissection_image H e hs hm C (inter_subset_right.trans (preimage_mono hr))
    ho' hT' hfin L hw

end
end Bogomolov
