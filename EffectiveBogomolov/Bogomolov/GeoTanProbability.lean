import Bogomolov.GeoTanMass
import Bogomolov.GeoTanMeasurableFrame
import Bogomolov.GeoTanPeriodStokes

/-! Probability on the geometric period cell and the descended
stationarity identity for measurable orthonormal frames. -/
namespace Bogomolov
open Set Module Filter Topology MeasureTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A}

def geoProb (S : Set A) : Measure E :=
  (geoCycleMeasure D e S (geoCell D e))⁻¹ • (geoCycleMeasure D e S).restrict (geoCell D e)

theorem geoProb_probability (hs : IntegralProper P S) :
    IsProbabilityMeasure (geoProb D e S) := by
  constructor
  rw [geoProb,smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (geoCycle_cell_nonzero D e hs) (geoCycle_cell_finite D e hs)

theorem geoProb_ae_iff (hs : IntegralProper P S) {p : E → Prop} :
    (∀ᵐ x ∂geoProb D e S, p x) ↔
      ∀ᵐ x ∂(geoCycleMeasure D e S).restrict (geoCell D e), p x := by
  rw [ae_iff,ae_iff,geoProb,smul_apply,smul_eq_mul,mul_eq_zero,
    or_iff_right (ENNReal.inv_ne_zero.mpr (geoCycle_cell_finite D e hs))]

theorem geoProb_ae (hs : IntegralProper P S) {p : E → Prop}
    (h : ∀ᵐ x ∂geoCycleMeasure D e S, p x) : ∀ᵐ x ∂geoProb D e S, p x :=
  (geoProb_ae_iff D e hs).mpr (ae_restrict_of_ae h)

theorem geoProb_mem (hs : IntegralProper P S) :
    ∀ᵐ x ∂geoProb D e S, x ∈ geoCell D e ∩ geoPeriodicLift D e S := by
  apply (geoProb_ae_iff D e hs).mpr
  exact (ae_restrict_mem (geoCell_measurable D e)).and
    (ae_restrict_of_ae (geoCycle_mem D e hs.closed))

theorem geoProb_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set A) (f : E → F) :
    ∫ x, f x ∂geoProb D e S = ((geoCycleMeasure D e S).real (geoCell D e))⁻¹ •
      ∫ x in geoCell D e, f x ∂geoCycleMeasure D e S := by
  rw [geoProb,integral_smul_measure,ENNReal.toReal_inv,Measure.real_def]

theorem geoProb_section_exists (hs : IntegralProper P S) :
    ∃ p : E → E, Measurable p ∧ (∀ x, p x ∈ geoCell D e ∩ geoPeriodicLift D e S) ∧
      ∀ᵐ x ∂geoProb D e S, p x = x := by
  classical
  let U := geoCell D e ∩ geoPeriodicLift D e S
  obtain ⟨a,ha⟩ := hs.integral.1
  obtain ⟨x,hx,_⟩ := (geoCell_bijOn D e S).surjOn ha
  have hm : MeasurableSet U := (geoCell_measurable D e).inter
    (geoPeriodicLift_closed D e hs.closed).measurableSet
  refine ⟨U.piecewise id (fun _ => x),measurable_id.piecewise hm measurable_const,?_,?_⟩
  · intro y
    by_cases hy : y ∈ U
    · rw [piecewise_eq_of_mem _ _ _ hy]
      exact hy
    · rw [piecewise_eq_of_notMem _ _ _ hy]
      exact hx
  · filter_upwards [geoProb_mem D e hs] with y hy
    exact piecewise_eq_of_mem _ _ _ hy

theorem geoProb_stationary (he : GeoHermitian D.toKummerPresentation e)
    (hs : IntegralProper P S) {p : E → E} (hp : ∀ᵐ x ∂geoProb D e S, p x = x)
    {T : E → Fin (2 * dimension P S) → E}
    (hT : ∀ᵐ x ∂geoCycleMeasure D e S, Orthonormal ℝ (T x) ∧
      Submodule.span ℝ (range (T x)) = geoLiftPlane D e S x) :
    TorusStationary (geoPeriods D e) (geoProb D e S) p T := by
  intro V hv hV
  have hx : (fun x => ∑ k, ⟪T x k,fderiv ℝ V (p x) (T x k)⟫) =ᵐ[geoProb D e S]
      geoTangentialDiv D e S V := by
    filter_upwards [hp,geoProb_ae D e hs hT] with x hx ht
    rw [hx,geoTangentialDiv,geoProjTrace_orthonormal ht.1 ht.2]
  rw [integral_congr_ae hx,geoProb_integral,
    geo_period_stokes D e he hs hv (fun g => hV g.val g.prop),smul_zero]

end
end Bogomolov