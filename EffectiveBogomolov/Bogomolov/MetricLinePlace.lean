import Bogomolov.MetricLinePair
import Bogomolov.ArithPlaceSquare
import Bogomolov.ArchTransport

/-! The actual adjacent-pair construction over every infinite place
of an action field. The extension of the embedding may be chosen
separately at each place, even when the sliced curve has larger
field of definition. -/

open Set Module NumberField MeasureTheory
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {I A F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → F} {K : IntermediateField ℚ F}
    {m : ℕ} (D : ProjectiveMetricModel P K m) (H : PolarizedModel P)
    (h : ActionField H K) (v : InfinitePlace K) {τ : F →+* ℂ}
    (he : τ.comp K.val.toRingHom = v.embedding)
    (u : geoEndRing H) (σ : Bool) (W : SquareWeights) (k : ℕ)

theorem ProjectiveMetricModel.metric_line_uniform (z : archEuclidean P) :
    geoUniform (archFiberModel H v) (D.archAxes H v) (D.realRepresentation H v u z) =
      ((geoExtension (archFiberEmbedding v)).endomorphism H.toKummerPresentation
        (geoAlgEnd H u)).toAddMonoidHom (geoUniform (archFiberModel H v) (D.archAxes H v) z) := by
  let G := archFiberModel H v
  let e := D.archAxes H v
  let U := (geoExtension (archFiberEmbedding v)).endomorphism H.toKummerPresentation (geoAlgEnd H u)
  change geoExp G (e.symm (e (geoRepEnd G U (e.symm z)))) = U.toAddMonoidHom (geoExp G (e.symm z))
  rw [e.symm_apply_apply,geoRepEnd_spec]

theorem metricPairExtension_closure (X : Set (A × A)) :
    h.placeSquare v he X = @closure _
      (zariski (segreSquare ((geoExtension (archFiberEmbedding v)).coords H.toKummerPresentation)))
      (range (metricPairExtension (h.placeMap v he) X)) := by
  have h₀ : range (metricPairExtension (h.placeMap v he) X) = h.placePair v he '' X := by
    change range (h.placePair v he ∘ (Subtype.val : X → A × A)) = _
    rw [Set.range_comp,Subtype.range_coe]
  rw [h₀]
  rfl

abbrev MetricSquarePoint :=
  (geoExtension (archFiberEmbedding v)).points H.toKummerPresentation ×
    (geoExtension (archFiberEmbedding v)).points H.toKummerPresentation

abbrev MetricSquareAmbient :=
  archEuclidean (segreSquare ((geoExtension (archFiberEmbedding v)).coords H.toKummerPresentation))

abbrev MetricSquareTest (P : A → I → F) := WithLp 2 (archEuclidean P × archEuclidean P) → ℝ

def ProjectiveMetricModel.metricLineValue (X : Set (A × A)) (T : MetricSquareTest P) (t : ℝ) :=
  metricLineTarget (archFiberModel H v) (D.archAxes H v) (h.placeSquare v he X)
    (D.realRepresentation H v u) σ W k T t

variable {X : Set (A × A)} (hc : @IsClosed _ (zariski (segreSquare P)) X)
    (hi : @IsIrreducible _ (zariski (segreSquare P)) X)
    (hd : dimension (segreSquare P) X = 1)
    {T : MetricSquareTest P} {N i : ℕ} {C B t a : ℝ} (hT : ContDiff ℝ 2 T)
    (hp : ∀ g ∈ geoPeriods (archFiberModel H v).squareModel
      (squareAxes (archFiberModel H v) (D.archAxes H v)), ∀ x, T (g+x) = T x)
    (hC : MetricSecondBound T C) (hB : ∀ x, |T x| ≤ B)
    (ht : |t| * C ≤ Real.pi * (graphScale k * (2*(N:ℝ))))

include hc hi hd hT hp hC hB ht in
theorem ProjectiveMetricModel.metric_line_pair (hn : 0 < N) (hi' : i+2 ≤ 2*N)
    (ha : metricNodeError (D.lift.map v.embedding) W N ≤ a) :
    ∃ L : MetricCurvePlace (arith_slice (metricJoint P (metricNodeMap k u.val σ W N (i+2))) X)
        τ (MetricSquarePoint H v) (MetricSquareAmbient H v),
      ∃ M : MetricCurvePlace (arith_slice (metricJoint P (metricNodeMap k u.val σ W N i)) X)
        τ (MetricSquarePoint H v) (MetricSquareAmbient H v),
      L.Pairs M ∧ L.error a ∧ M.error a ∧ L.nonneg t ∧ M.nonneg (-t) ∧
      (∀ x, |L.test x| ≤ B) ∧ (∀ x, |M.test x| ≤ B) ∧
      L.variation t + M.variation (-t) = D.metricLineValue H h v he u σ W k X T t := by
  obtain ⟨hs,hd'⟩ := h.placeSquare_curve v he hc hi hd
  exact metricNode_pair (archFiberModel H v) (D.archAxes H v) hs hd' hT hp hC hB ht _
    (D.arch_doubling H v) (D.archAxes_inner H v) _ (D.metric_line_uniform H v u)
    τ (h.placeMap v he) u.val (h.placeMap_end v he u) (h.placeMap_scale v he)
    X (metricPairExtension_closure H h v he X) hn hi' ha

end
end Bogomolov
