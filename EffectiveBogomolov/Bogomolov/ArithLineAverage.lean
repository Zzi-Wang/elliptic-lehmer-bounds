import Bogomolov.ArithMeanOver
import Bogomolov.MetricLineConstants

/-! The summed first and second variations use a finite field of
definition of the chosen curve. Enlarging that field leaves their
average unchanged. -/
namespace Bogomolov
open Set NumberField Filter Topology
noncomputable section

variable {Y I F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [Fintype I] [DecidableEq I] [AddCommGroup Y] {P : Y → I → F}
    {K L E : IntermediateField ℚ F} {m : ℕ}
    (D : ProjectiveMetricModel P K m) (H : PolarizedModel P)
    (h : ActionField H K) (u : geoEndRing H) (σ : Bool) (W : SquareWeights) (k : ℕ)
    (X : Set (Y × Y)) (T : InfinitePlace K → MetricSquareTest P) (t : ℝ)

theorem ActionField.placeSquare_eq {H : PolarizedModel P} (h : ActionField H K)
    (v : InfinitePlace K) {τ τ' : F →+* ℂ} (he : τ.comp K.val.toRingHom = v.embedding)
    (he' : τ'.comp K.val.toRingHom = v.embedding)
    {X : Set (Y × Y)} (hL : ConeOver (arith_slice (segreSquare P) X) L)
    (heq : τ.comp L.val.toRingHom = τ'.comp L.val.toRingHom) :
    h.placeSquare v he X = h.placeSquare v he' X := by
  have hz := geo_segre_nonzero (archFiberModel H v).nonzero
  ext x
  rw [placeSquare,placeSquare,arithFiber_iff (h.placePair_scale v he) _ hz,
    arithFiber_iff (h.placePair_scale v he') _ hz]
  exact congrArg (fun U => segreSquare ((geoExtension (archFiberEmbedding v)).coords H.toKummerPresentation) x ∈ U)
    (hL.extension_eq heq) |>.to_iff

def ProjectiveMetricModel.lineValueAt (ζ : ArithAbove K) :=
  D.metricLineValue H h ζ.place ζ.over u σ W k X (T ζ.place) t

theorem ProjectiveMetricModel.lineValueAt_eq (hL : ConeOver (arith_slice (segreSquare P) X) L)
    (ζ ζ' : ArithAbove K) (hp : ζ.place = ζ'.place)
    (heq : ζ.embedding.comp L.val.toRingHom = ζ'.embedding.comp L.val.toRingHom) :
    D.lineValueAt H h u σ W k X T t ζ = D.lineValueAt H h u σ W k X T t ζ' := by
  obtain ⟨v,τ,he⟩ := ζ
  obtain ⟨v',τ',he'⟩ := ζ'
  change v = v' at hp
  subst v'
  unfold lineValueAt metricLineValue
  simp only [h.placeSquare_eq v he he' hL heq]

def ProjectiveMetricModel.lineAverageOver [NumberField L] (hKL : K ≤ L) :=
  arithMeanOver hKL (D.lineValueAt H h u σ W k X T t)

theorem ProjectiveMetricModel.lineAverageOver_extension [IsTotallyComplex K]
    [NumberField L] [NumberField E] (hKL : K ≤ L) (hLE : L ≤ E)
    (hL : ConeOver (arith_slice (segreSquare P) X) L) :
    D.lineAverageOver H h u σ W k X T t (hKL.trans hLE) =
      D.lineAverageOver H h u σ W k X T t hKL :=
  arithMeanOver_extension hKL hLE (D.lineValueAt_eq H h u σ W k X T t hL)

theorem ProjectiveMetricModel.lineAverageOver_compare [NumberField K] [NumberField L]
    (hKL : K ≤ L) {g : InfinitePlace K → ℝ} {ε : ℝ}
    (he : ∀ v : InfinitePlace K, ∀ τ : F →+* ℂ,
      ∀ hτ : τ.comp K.val.toRingHom = v.embedding,
      |D.metricLineValue H h v hτ u σ W k X (T v) t - g v| ≤ ε) :
    |D.lineAverageOver H h u σ W k X T t hKL - archMean g| ≤ ε :=
  arithMeanOver_compare hKL fun ζ => he ζ.place ζ.embedding ζ.over

end
end Bogomolov
