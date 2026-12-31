import Bogomolov.GeoTanStationary
import Bogomolov.TorusObstruction

/-! Geometric volume per period cell, multiplied by the factorial
of the complex dimension. Its comparison with the algebraic degree
depends on the choice of the polarization metric. -/
namespace Bogomolov
open Set Module Filter Topology Metric MeasureTheory
open scoped ENNReal
noncomputable section
variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A}

def geoMass (S : Set A) :=
  ((dimension P S).factorial : ℝ) * (geoCycleMeasure D e S).real (geoCell D e)

theorem geoCycle_univ : geoCycleMeasure D e univ = volume := by
  have h : geoPeriodicLift D e univ = univ := preimage_univ
  rw [geoCycleMeasure,h,Measure.restrict_univ]
  exact geoArea_volume (geoUniform_dimension D e)

theorem geoMass_univ :
    geoMass D e univ = ((ambientDim P).factorial : ℝ) * volume.real (geoCell D e) := by
  rw [geoMass,geoCycle_univ]
  rfl

theorem geoMass_univ_pos : 0 < geoMass D e univ := by
  rw [geoMass_univ]
  exact mul_pos (by positivity) (geoCell_volume D e _)

theorem geoCycle_nonzero (hs : IntegralProper P S) : geoCycleMeasure D e S ≠ 0 := by
  obtain ⟨x,hx⟩ := hs.integral.1
  obtain ⟨v,rfl⟩ := geoUniform_surjective D e x
  exact Measure.measure_univ_ne_zero.mp (geoCycle_support D e hs
    (show v ∈ geoPeriodicLift D e S from hx) univ_mem).ne'

theorem geoCycle_cell_nonzero (hs : IntegralProper P S) :
    geoCycleMeasure D e S (geoCell D e) ≠ 0 := by
  have _ := geoPeriods_countable D e
  have _ := geoCycle_periodic D e S
  exact (geoCycle_cell D e S).measure_ne_zero (geoCycle_nonzero D e hs)

theorem geoMass_pos (hs : IntegralProper P S) : 0 < geoMass D e S :=
  mul_pos (by positivity) (ENNReal.toReal_pos (geoCycle_cell_nonzero D e hs)
    (geoCycle_cell_finite D e hs))

variable {X ι κ : Type*} [MeasurableSpace X] [Fintype ι] [Fintype κ]

def geoCycleLift (he : GeoHermitian D.toKummerPresentation e)
    (hs : IntegralProper P S) (M : TorusSample E X ι κ)
    (hΓ : M.periods = geoPeriods D e) (hD : M.D = geoCell D e)
    (hp : ∀ x, geoUniform D e (M.p x) ∈ S) :
    CycleLift M (ambientDim P) (dimension P S) (geoMass D e univ) (geoMass D e S) where
  Z := geoPeriodicLift D e S
  closed := geoPeriodicLift_closed D e hs.closed
  periodic y hy := geoPeriodicLift_periodic D e S y (hΓ ▸ hy)
  contains := hp
  σ := geoCycleMeasure D e S
  localFinite := geoCycle_finite_compacts D e hs
  inv := by rw [hΓ]; exact geoCycle_periodic D e S
  cell := by rw [hΓ,hD]; exact geoCycle_cell D e S
  finite := by rw [hD]; exact geoCycle_cell_finite D e hs
  frames := geoCycleFrame D e S
  stat := geoCycle_stationary D e he hs
  regular := geoCycle_density_dense D e hs
  ambient := by rw [hD,geoMass_univ]
  mass := by rw [hD]; rfl

end
end Bogomolov