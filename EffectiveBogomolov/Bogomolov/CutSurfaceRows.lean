import Bogomolov.CutMass
import Bogomolov.SurfaceEnd
import Bogomolov.MetricLinePlace

/-! Joint sections at every continuation of a fixed archimedean
place, including loci which need a larger field of definition. -/

open scoped Pointwise RealInnerProductSpace
open Set Module NumberField MeasureTheory
namespace Bogomolov
noncomputable section

variable {I A F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → F} {K : IntermediateField ℚ F}
    {n : ℕ} (D : ProjectiveMetricModel P K n) (H : PolarizedModel P)
    (h : ActionField H K)
    (a : ArithAbove K)

def placeSample {T : Set A} (ht : IntegralProper P T) :=
  geoSample (archFiberModel H a.place) (D.archAxes H a.place)
    (D.archAxes_hermitian H a.place) (h.placeLocus_proper a.place a.over ht)

theorem place_surface_rows (u : geoEndRing H) (W : SquareWeights) (σ : Bool) (k : ℕ) :
    let V := polarizationGram (D.realRepresentation H a.place u)
    let rows := SurfaceRows H (archFiberModel H a.place) (h.placeMap a.place a.over)
      (D.archAxes H a.place) k
    rows (H.orbitFamily k).split 1 0 ∧
    rows (squareCutFamily H u W σ k) (arithPadded V W.b W.l) (arithSigned σ V W.b) := by
  let v := (geoExtension (archFiberEmbedding a.place)).endomorphism H.toKummerPresentation
    (geoAlgEnd H u)
  have ht := metricEnd_regular (archFiberModel H a.place).toKummerPresentation v
  have hf := h.placeMap_end a.place a.over u
  have hs := D.metric_line_uniform H a.place u
  refine ⟨?_,jointMap_signed H (archFiberModel H a.place) _ (D.archAxes H a.place)
    hf ht hs k σ W.b W.l W.hl⟩
  have h' := jointMap_split H (archFiberModel H a.place) _ (D.archAxes H a.place)
    hf ht hs k 0 1 Nat.one_pos
  simpa only [splitFamily,arithPadded,Nat.cast_zero,Nat.cast_one,zero_smul,one_smul,zero_add]
    using h'

end
end Bogomolov
