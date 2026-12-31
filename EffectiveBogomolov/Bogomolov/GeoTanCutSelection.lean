import Bogomolov.GeoTanCutTransfer
import Bogomolov.ArithPowerEstimate

/-! Simultaneous selection at all complex conjugates. The orbit
level is uniform over subvarieties. At that level the power may be
taken arbitrarily large depending on the chosen subvariety. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory
open scoped RealInnerProductSpace Gradient
noncomputable section
variable {E I A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P) (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    {S : Set A} {g : E → ℝ} {L : Module.End ℝ E} {q : ℝ}
    {ι : Type*} {G : ι → E → E →L[ℝ] E}
open InnerProductSpace

open MvPolynomial

theorem geo_tolerance_selection {B J F : Type*} [Fintype J] [Field F]
    {Q : A → J → ℂ} (P₀ : B → J → F) {k : ℕ} {C ε : ℝ}
    (hTol : GeoCutTolerance D e L G k C ε)
    (hC : 0 ≤ C) (hmodel : GeoCutModel D e Q L k C) (hs : IntegralProper P S) :
    ∀ᶠ n in atTop, GeoSelected D e Q P₀ L G k ε S n := by
  have _ := metricCellMeasure_finite D e hs
  obtain ⟨b,hb,hc,hm,hdata⟩ := hmodel
  have he := arith_power_estimate (P := P₀) (metricCellMeasure D e S)
    (Q ∘ geoUniform D e) b hb (fun i => (hm i).measurable) hC hc (hTol S hs).choose_spec.1
  exact he.mono fun _ h => geo_select_of_power_bounds D e Q P₀ hTol hs hb (hdata S hs) h

end

open Set NumberField MeasureTheory Filter MvPolynomial
noncomputable section
variable {I A F ι : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → F} {K : IntermediateField ℚ F}
    {n : ℕ} (D : ProjectiveMetricModel P K n) (H : PolarizedModel P)
    (h : ActionField H K)

def GeoOrbitSelected (G : InfinitePlace K → ι → GeoTestSpace (archEuclidean P))
    (k : ℕ) (ε : ℝ) : Prop :=
  ∀ S : Set A, IntegralProper P S → ∀ᶠ m in atTop, ∀ a : ArithAbove K,
    GeoSelected (archFiberModel H a.place) (D.archAxes H a.place)
      (orbitPair (arithPlaceCoords H a.place) k) (orbitPair P k) 1 (G a.place)
      k ε (h.placeLocus a.place a.over S) m

def GeoSquareSelected (u : geoEndRing H) (W : SquareWeights) (σ : Bool)
    (G : InfinitePlace K → ι → GeoTestSpace (GeoSquareSpace P)) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ T : Set A, IntegralProper P T → dimension P T = 1 → ∀ᶠ m in atTop, ∀ a : ArithAbove K,
    GeoSelected (archFiberModel H a.place).squareModel
      (squareAxes (archFiberModel H a.place) (D.archAxes H a.place))
      (arithPlaceBase H a.place u W σ k) (squareBase H u W σ k)
      (metricBaseBlock (D.realRepresentation H a.place u) σ W) (G a.place)
      k ε (h.placeLocus a.place a.over T ×ˢ h.placeLocus a.place a.over T) m

end
end Bogomolov