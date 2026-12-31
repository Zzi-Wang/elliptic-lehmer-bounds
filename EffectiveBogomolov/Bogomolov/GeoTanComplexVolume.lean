import Bogomolov.GeoTanComplexJacobian

/-! Complex area formulas in standard Euclidean coordinates. The
period representatives cover the chosen regular open exactly once. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory Matrix
open scoped ENNReal
noncomputable section
variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {D : PolarizedModel P} {g d : ℕ}
    {L : geoLie D.toKummerPresentation ≃ₗ[ℂ] GeoParam g} {S T : Set A}

def geoComplexGram (φ : GeoParam d → GeoParam g) (z : GeoParam d) :=
  gram ℂ (fun i => fderiv ℂ φ z (EuclideanSpace.single i 1))

theorem geo_real_inner_unique {E : Type*} [NormedAddCommGroup E]
    (a b : InnerProductSpace ℝ E) (h : a.toNormedSpace = b.toNormedSpace) : a = b := by
  have he : a.toInner = b.toInner := by
    have he : @inner ℝ E a.toInner = @inner ℝ E b.toInner := by
      funext x y
      exact (@real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two E _ a x y).trans
        (@real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two E _ b x y).symm
    exact congrArg Inner.mk he
  cases a
  cases b
  cases h
  cases he
  rfl

theorem geoParam_inner (n : ℕ) :
    InnerProductSpace.complexToReal (G := GeoParam n) =
      (inferInstance : InnerProductSpace ℝ (GeoParam n)) :=
  geo_real_inner_unique _ _ rfl

theorem geoComplexGram_area {φ : GeoParam d → GeoParam g} {z : GeoParam d}
    (h : DifferentiableAt ℂ φ z) : areaFactor φ z = (geoComplexGram φ z).det.re := by
  have he := geo_complex_area h (EuclideanSpace.basisFun (Fin d) ℂ)
  simp only [EuclideanSpace.basisFun_apply] at he
  refine Eq.trans ?_ he
  congr 1
  · exact (geoParam_inner g).symm
  · exact (geoParam_inner d).symm

variable (C : GeoLiftPatch D (L.restrictScalars ℝ) S)

theorem GeoLiftPatch.holomorphic {z} (hz : z ∈ C.window) :
    AnalyticAt ℂ C.param z :=
  (L.toContinuousLinearEquiv.analyticAt _).comp (C.analytic z hz)

theorem GeoLiftPatch.complex_injective {z} (hz : z ∈ C.window) :
    Function.Injective (fderiv ℂ C.param z) := by
  have hi : Function.Injective (fderiv ℝ C.param z) := C.immersion _ hz
  rw [((C.holomorphic hz).differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv] at hi
  exact hi

variable (K : GeoDissection D (L.restrictScalars ℝ) S
    (geoCell D (L.restrictScalars ℝ) ∩ geoPeriodicLift D (L.restrictScalars ℝ) T))

theorem GeoDissection.period_unique {x : A} (hx : x ∈ T) :
    ∃! a : ℕ × GeoParam (dimension P S),
      a.2 ∈ K.piece a.1 ∧ geoUniform D (L.restrictScalars ℝ)
        ((K.chart a.1).param a.2) = x :=
  K.unique (geoCell_bijOn _ _ _) hx

theorem GeoDissection.complex_volume (hs : IntegralProper P S) (hr : T ⊆ geoRegular P S)
    (ht : @IsClosed _ (zariski P) (S \ T)) (hne : T.Nonempty) :
    ∑' n, ∫⁻ z in K.piece n, ENNReal.ofReal (geoComplexGram (K.chart n).param z).det.re ∂volume =
      ENNReal.ofReal ((geoCycleMeasure D (L.restrictScalars ℝ) S).real
        (geoCell D (L.restrictScalars ℝ))) := by
  refine Eq.trans ?_ (K.cell_volume hs hr ht hne)
  apply tsum_congr
  intro n
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem (K.measurable n)] with z hz
  exact congrArg ENNReal.ofReal (geoComplexGram_area
    ((K.chart n).holomorphic (K.withinChart n hz)).differentiableAt).symm

end
end Bogomolov