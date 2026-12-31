import Bogomolov.GeoTanPLFormula

/-! The differential data of a squared section norm and its invariant
Levi form. The operator uses real coordinates and the normalization
of the complex Laplacian by 2π. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory
open scoped RealInnerProductSpace Gradient
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure GeoLeviOperator (J L : Module.End ℝ E) : Prop where
  symmetric : ∀ x y, ⟪x,L y⟫ = ⟪L x,y⟫
  nonneg : ∀ x, 0 ≤ ⟪x,L x⟫
  hermitian : ∀ x, ⟪J x,L (J x)⟫ = ⟪x,L x⟫

variable [FiniteDimensional ℝ E] {I A : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup A] {P : A → I → ℂ} (D : PolarizedModel P)
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A}

def geoLeviTrace (S : Set A) (L : Module.End ℝ E) (x : E) :=
  geoProjTrace (geoLiftPlane D e S x) (LinearMap.toContinuousLinearMap L) / 2

def geoLeviBound (L : Module.End ℝ E) := (finrank ℝ E : ℝ) * ‖(LinearMap.toContinuousLinearMap L)‖ / 2

theorem geoLeviBound_nonneg (L : Module.End ℝ E) : 0 ≤ geoLeviBound L := by
  unfold geoLeviBound; positivity

theorem geoLeviTrace_bound (S : Set A) (L : Module.End ℝ E) (x : E) :
    ‖geoLeviTrace D e S L x‖ ≤ geoLeviBound L := by
  rw [geoLeviTrace,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (geoProjTrace_bound _ _) (by norm_num)

theorem geoLeviTrace_nonneg (S : Set A) {L : Module.End ℝ E} (h : ∀ v, 0 ≤ ⟪v,L v⟫) (x : E) :
    0 ≤ geoLeviTrace D e S L x := by
  obtain ⟨ho,hs⟩ := geoChosenFrame_spec (W := geoLiftPlane D e S x) rfl
  rw [geoLeviTrace,geoProjTrace_orthonormal ho hs]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => h _) (by norm_num)

theorem geoLeviTrace_periodic (S : Set A) (L : Module.End ℝ E)
    (z : E) (hz : z ∈ geoPeriods D e) (x : E) :
    geoLeviTrace D e S L (z+x) = geoLeviTrace D e S L x := by
  rw [geoLeviTrace,geoLeviTrace,geoLiftPlane,geoLiftPlane,map_add,
    show geoUniform D e z = 0 from hz,zero_add]

theorem geoLeviTrace_one (S : Set A) {x : E} (hx : geoUniform D e x ∈ geoRegular P S) :
    geoLeviTrace D e S 1 x = (dimension P S : ℝ) := by
  obtain ⟨ho,hs⟩ := geoChosenFrame_spec (geoPlane_rank D.toKummerPresentation e hx)
  rw [geoLeviTrace,geoLiftPlane,geoProjTrace_orthonormal ho hs]
  simp [ho.norm_eq_one]

omit [FiniteDimensional ℝ E] [Fintype I] [DecidableEq I] in
theorem geoLeviOperator_one (he : GeoHermitian D.toKummerPresentation e) :
    GeoLeviOperator (geoImag D.toKummerPresentation e) 1 := by
  refine ⟨fun _ _ => rfl,fun x => ?_,fun x => geoImag_inner _ _ he x x⟩
  exact real_inner_self_nonneg

def geoRotation (he : GeoHermitian D.toKummerPresentation e) : E ≃ₗᵢ[ℝ] E :=
  LinearIsometryEquiv.ofSurjective
    ({ geoImag D.toKummerPresentation e with
      norm_map' := fun x => (he (e.symm x)).trans (congrArg norm (e.apply_symm_apply _)) } : E →ₗᵢ[ℝ] E)
    (fun x => ⟨-geoImag D.toKummerPresentation e x,by
      change geoImag _ _ _ = _
      rw [map_neg,geoImag_square,neg_neg]⟩)

variable [MeasurableSpace E] [BorelSpace E]

theorem geoLeviTrace_local (hs : IntegralProper P S) (L : Module.End ℝ E) :
    LocallyIntegrable (geoLeviTrace D e S L) (geoCycleMeasure D e S) := by
  have _ := geoCycle_finite_compacts D e hs
  have h := geoTangentialDiv_local D e hs ((LinearMap.toContinuousLinearMap L).contDiff (n := 1))
  have he : geoLeviTrace D e S L = fun x =>
      geoTangentialDiv D e S (LinearMap.toContinuousLinearMap L) x * (2:ℝ)⁻¹ := by
    funext x
    rw [geoLeviTrace,geoTangentialDiv,(LinearMap.toContinuousLinearMap L).hasFDerivAt.fderiv,div_eq_mul_inv]
  rw [he]
  exact h.mul_continuous continuous_const

structure GeoSectionData (S : Set A) (g : E → ℝ) (L : Module.End ℝ E) (q : ℝ) : Prop where
  smooth : ContDiff ℝ 2 g
  periodic : ∀ z ∈ geoPeriods D e, ∀ x, g (z+x) = g x
  nonneg : ∀ x, 0 ≤ g x
  generic : ∀ᵐ x ∂geoCycleMeasure D e S, 0 < g x
  curvature : GeoLeviOperator (geoImag D.toKummerPresentation e) L
  scale : 0 < q
  levi : ∀ x, 0 < g x → ∀ v,
    geoSecond (geoLogNorm g) x v +
      geoSecond (geoLogNorm g) x (geoImag D.toKummerPresentation e v) =
        2 * Real.pi * q * ⟪v,L v⟫

end
end Bogomolov