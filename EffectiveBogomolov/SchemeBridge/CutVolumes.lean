import Bogomolov.CutAxes
import Bogomolov.CutTrace
import Bogomolov.CutSurfaceRows
import SchemeBridge.SurfaceDegree

/-! Total masses on all extensions of a fixed archimedean place. -/
open Bogomolov NumberField Set Module MeasureTheory
open scoped Pointwise RealInnerProductSpace
noncomputable section
namespace SchemeBridge

variable {I A F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → F} {K : IntermediateField ℚ F}
    {n : ℕ} (D : ProjectiveMetricModel P K n) (H : PolarizedModel P)
    (h : ActionField H K)
    (a : ArithAbove K)

theorem placeMass {T : Set A} (ht : IntegralProper P T) :
    geoMass (archFiberModel H a.place) (D.archAxes H a.place) (h.placeLocus a.place a.over T) =
      (projectiveDegree P T:ℝ) := by
  have hx := h.placeLocus_proper a.place a.over ht
  rw [metric_cycle_real_degree (archFiberModel H a.place) _ (D.arch_doubling H a.place)
    _ (D.archAxes_inner H a.place) hx.closed hx.integral,h.placeLocus_degree]

theorem orbitCutMass : OrbitCutMass D H h := by
  apply orbitCutMass_of_volume D H h
  intro a S hs
  rw [metricCell_real_volume,placeMass D H h a hs,h.placeLocus_dimension]

theorem placeSquareMass {U : Set (A × A)} (hu : IntegralProper (segreSquare P) U) :
    geoMass (archFiberModel H a.place).squareModel
      (squareAxes (archFiberModel H a.place) (D.archAxes H a.place)) (h.placeSquare a.place a.over U) =
        (projectiveDegree (segreSquare P) U:ℝ) := by
  let G := archFiberModel H a.place
  have hx := h.placeSquare_proper a.place a.over hu
  obtain ⟨k,Z,hZ⟩ := G.squareModel.toKummerPresentation.rigid_lift
  have he := squareAxes_metric G (D.archAxes H a.place) _ (D.arch_doubling H a.place)
    Z hZ (D.archAxes_inner H a.place)
  rw [metric_cycle_real_degree G.squareModel Z hZ.1 _ he hx.closed hx.integral,
    h.placeSquare_degree]

end SchemeBridge
end
