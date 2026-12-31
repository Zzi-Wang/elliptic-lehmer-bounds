import Bogomolov.CutModel
import Bogomolov.GeoTanArchCutTarget

/-! The volume equalities used by the two kinds of successive cuts.
They quantify over every extension of a chosen embedding. -/

open Set Module NumberField MeasureTheory
namespace Bogomolov
noncomputable section

variable {I A F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → F} {K : IntermediateField ℚ F}
    {n : ℕ} (D : ProjectiveMetricModel P K n) (H : PolarizedModel P)
    (h : ActionField H K)

structure OrbitCutMass : Prop where
  volume : ∀ (a : ArithAbove K) {S : Set A}, IntegralProper P S →
    (metricCellMeasure (archFiberModel H a.place) (D.archAxes H a.place)
      (h.placeLocus a.place a.over S)).real univ =
        (projectiveDegree P S : ℝ) / (dimension P S).factorial
  cut : ∀ (a : ArithAbove K) {S T : Set A} {k d : ℕ}, IntegralProper P S →
    IntegralProper P T → dimension P S = dimension P T + 1 →
    ProjectiveFlag (orbitPair P k) S T 1 d →
    (metricCellMeasure (archFiberModel H a.place) (D.archAxes H a.place)
      (h.placeLocus a.place a.over T)).real univ =
        (d * graphScale k) * (∫ x, geoLeviTrace (archFiberModel H a.place) (D.archAxes H a.place)
          (h.placeLocus a.place a.over S) 1 x ∂metricCellMeasure
          (archFiberModel H a.place) (D.archAxes H a.place) (h.placeLocus a.place a.over S))

structure SquareCutMass (u : geoEndRing H) (W : SquareWeights) (σ : Bool) : Prop where
  volume : ∀ (a : ArithAbove K) {T : Set A}, IntegralProper P T → dimension P T = 1 →
    let G := (archFiberModel H a.place).squareModel
    let e := squareAxes (archFiberModel H a.place) (D.archAxes H a.place)
    let V := h.placeLocus a.place a.over T
    (metricCellMeasure G e (V ×ˢ V)).real univ = (projectiveDegree P T:ℝ)^2
  cut : ∀ (a : ArithAbove K) {T : Set A} {U : Set (A × A)} {k d : ℕ},
    IntegralProper P T → dimension P T = 1 → @IsClosed _ (zariski (segreSquare P)) U →
    ProjectiveFlag (squareBase H u W σ k) (T ×ˢ T) U 1 d →
    let G := (archFiberModel H a.place).squareModel
    let e := squareAxes (archFiberModel H a.place) (D.archAxes H a.place)
    let V := h.placeLocus a.place a.over T
    (metricCellMeasure G e (h.placeSquare a.place a.over U)).real univ =
      (d*graphScale k) * (∫ x, geoLeviTrace G e (V ×ˢ V)
        (metricBaseBlock (D.realRepresentation H a.place u) σ W) x
          ∂metricCellMeasure G e (V ×ˢ V))

end
end Bogomolov
