import Bogomolov.GeoTanCompactLift
import Bogomolov.GeoTanCurrentPeriod

/-! A measurable complex orientation for the geometric cycle. The
signed determinants of fixed real covectors are well defined almost
everywhere and invariant under all periods. -/
namespace Bogomolov
open Set Module MeasureTheory
noncomputable section
variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (D : PolarizedModel P) (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A}

structure GeoOrientation (S : Set A) where
  J : E ≃ₗᵢ[ℝ] E
  complex : ∀ x, J x = geoImag D.toKummerPresentation e x
  T : E → Fin (dimension P S) → E
  measurable : ∀ i, Measurable fun x => T x i
  basis : ∀ᵐ x ∂geoCycleMeasure D e S, Orthonormal ℝ (geoPairFrame J (T x)) ∧
    Submodule.span ℝ (range (geoPairFrame J (T x))) = geoLiftPlane D e S x

theorem geo_orientation (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ x, J x = geoImag D.toKummerPresentation e x)
    (hs : IntegralProper P S) : Nonempty (GeoOrientation D e S) := by
  have h (x) : J (J x) = -x := by rw [hJ,hJ,geoImag_square]
  have hr : ∀ᵐ x ∂geoCycleMeasure D e S, finrank ℝ (geoLiftPlane D e S x) = 2*dimension P S ∧
      ∀ y ∈ geoLiftPlane D e S x, J y ∈ geoLiftPlane D e S x := by
    filter_upwards [geoCycle_regular_ae D e hs] with x hx
    refine ⟨geoPlane_rank _ e (geoRegularOpen_subset _ _ hx),fun y hy => ?_⟩
    rw [hJ]
    exact geoImag_preserves _ e hy
  obtain ⟨T,hm,hb⟩ := geo_paired_frame J h (geoLiftPlane_measurable D e hs) hr
  exact ⟨J,hJ,T,hm,hb⟩

variable {D e} (O : GeoOrientation D e S)

omit [FiniteDimensional ℝ E] in
theorem GeoOrientation.square (x) : O.J (O.J x) = -x := by rw [O.complex,O.complex,geoImag_square]

def GeoOrientation.frame (x : E) := geoPairFrame O.J (O.T x)

omit [FiniteDimensional ℝ E] in
theorem GeoOrientation.frame_measurable (j) : Measurable fun x => O.frame x j :=
  geoPairFrame_measurable O.J O.measurable j

variable (L : GeoRows (GeoPair (dimension P S)) E)

def GeoOrientation.jac (x : E) := (geoRowMatrix L (O.frame x)).det

theorem GeoOrientation.jac_measurable : Measurable (O.jac L) :=
  geoRowMatrix_measurable (M := fun _ => L) (fun _ => measurable_const) O.frame_measurable

omit [FiniteDimensional ℝ E] in
theorem GeoOrientation.jac_bound :
    ∀ᵐ x ∂geoCycleMeasure D e S, ‖O.jac L x‖ ≤ geoRowBound L :=
  O.basis.mono fun _ h => geoRowMatrix_bound L h.1

def GeoOrientation.current (i : GeoPair (dimension P S)) : GeoCurrent (geoCycleMeasure D e S) ℝ where
  field x := geoRowTest L (O.frame x) i
  bound := geoTestBound L i
  nonneg := by unfold geoTestBound; positivity
  bounded := O.basis.mono fun _ h => geoRowTest_bound L h.1 i
  measurable _ hf := (geoRowTest_measurable L O.frame_measurable i
    (hf.continuous_fderiv one_ne_zero).measurable).aestronglyMeasurable

omit [FiniteDimensional ℝ E] in
theorem GeoOrientation.periodic (g : geoPeriods D e) :
    ∀ᵐ y ∂geoCycleMeasure D e S, ∀ M : GeoRows (GeoPair (dimension P S)) E,
      O.jac M (g.val+y) = O.jac M y := by
  have _ := geoCycle_periodic D e S
  have h := (measurePreserving_vadd g (geoCycleMeasure D e S)).quasiMeasurePreserving.ae O.basis
  filter_upwards [h,O.basis] with y hy hy'
  have he : geoLiftPlane D e S (g.val+y) = geoLiftPlane D e S y := by
    rw [geoLiftPlane,geoLiftPlane,map_add,show geoUniform D e g.val = 0 from g.prop,zero_add]
  exact fun M => geo_oriented_unique O.square hy.1 hy'.1
    (hy.2.trans (he.trans hy'.2.symm)) M

theorem GeoOrientation.current_periodic (i : GeoPair (dimension P S)) (g : geoPeriods D e) :
    ∀ᵐ y ∂geoCycleMeasure D e S, (O.current L i).field (g.val+y) = (O.current L i).field y :=
  (O.periodic g).mono fun _ h => LinearMap.ext fun a => h (Function.update L i a)

end
end Bogomolov