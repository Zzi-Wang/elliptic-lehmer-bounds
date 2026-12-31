import Bogomolov.GeoTanPLChange

/-! Covariance of the squared norm and of the Levi operator under
arbitrary real covering-coordinate changes. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory
open scoped RealInnerProductSpace Gradient
noncomputable section
variable {E I A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {D : PolarizedModel P} {e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E}
    {S : Set A} {g : E → ℝ} {L : Module.End ℝ E} {q : ℝ}
    (R : E ≃L[ℝ] E)

def geoLeviChange (L : Module.End ℝ E) :=
  LinearMap.adjoint R.symm.toLinearEquiv.toLinearMap * L * R.symm.toLinearEquiv.toLinearMap

omit [MeasurableSpace E] [BorelSpace E] in
theorem geoLeviChange_inner (L : Module.End ℝ E) (v w : E) :
    ⟪v,geoLeviChange R L w⟫ = ⟪R.symm v,L (R.symm w)⟫ :=
  LinearMap.adjoint_inner_right _ _ _

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Fintype I] [DecidableEq I] in
theorem geo_change_imag (D : PolarizedModel P)
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E) (v : E) :
    R.symm (geoImag D.toKummerPresentation (e.trans R.toLinearEquiv) v) =
      geoImag D.toKummerPresentation e (R.symm v) :=
  R.symm_apply_apply _

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem geo_change_periodic {f : E → ℝ}
    (hf : ∀ z ∈ geoPeriods D e, ∀ y, f (z+y) = f y) :
    ∀ z ∈ geoPeriods D (e.trans R.toLinearEquiv), ∀ y, (f ∘ R.symm) (z+y) = (f ∘ R.symm) y := by
  intro z hz y
  have h := (geo_change_period D e R (R.symm z)).mp (by rwa [R.apply_symm_apply])
  simp only [Function.comp_apply,map_add,hf _ h]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem geo_change_plane (D : PolarizedModel P)
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E) (S : Set A) (x : E) :
    geoLiftPlane D (e.trans R.toLinearEquiv) S (R x) =
      (geoLiftPlane D e S x).map R.toLinearEquiv.toLinearMap := by
  rw [geoLiftPlane,geoLiftPlane,geo_change_uniform]
  ext y
  rw [geoPlane_iff,LinearEquiv.symm_trans_apply]
  constructor
  · exact fun h => ⟨R.symm y,(geoPlane_iff _ _).mpr h,R.apply_symm_apply _⟩
  · rintro ⟨z,hz,rfl⟩
    rw [show R.toLinearEquiv.symm (R.toLinearEquiv.toLinearMap z) = z from R.symm_apply_apply _]
    exact (geoPlane_iff _ _).mp hz

theorem GeoSectionData.change (h : GeoSectionData D e S g L q) :
    GeoSectionData D (e.trans R.toLinearEquiv) S (g ∘ R.symm) (geoLeviChange R L) q := by
  refine ⟨h.smooth.comp R.symm.contDiff,geo_change_periodic R h.periodic,
    fun _ => h.nonneg _,?_,⟨?_,?_,?_⟩,h.scale,?_⟩
  · let Z := {x | ¬ 0 < g x}
    have h₀ : MeasurableSet {x | 0 < g x} := measurableSet_lt measurable_const h.smooth.continuous.measurable
    have hm : MeasurableSet Z := h₀.compl
    have hn : geoCycleMeasure D e S Z = 0 := ae_iff.mp h.generic
    rw [geoCycleMeasure,Measure.restrict_apply hm] at hn
    rw [ae_iff]
    change geoCycleMeasure D (e.trans R.toLinearEquiv) S (R.symm ⁻¹' Z) = 0
    rw [geoCycleMeasure,Measure.restrict_apply (R.symm.continuous.measurable hm)]
    have he : R.symm ⁻¹' Z ∩ geoPeriodicLift D (e.trans R.toLinearEquiv) S =
        R '' (Z ∩ geoPeriodicLift D e S) := by
      ext x
      obtain ⟨y,rfl⟩ := R.surjective x
      simp only [mem_inter_iff,mem_preimage,R.symm_apply_apply,R.injective.mem_set_image,
        geoPeriodicLift,geo_change_uniform]
    rw [he]
    refine le_bot_iff.mp ((geoArea_lipschitz
      R.toContinuousLinearMap.lipschitzWith.lipschitzOnWith _).trans ?_)
    rw [hn,mul_zero]
    exact le_rfl
  · intro x y
    rw [geoLeviChange_inner,real_inner_comm _ (geoLeviChange R L x),geoLeviChange_inner,
      h.curvature.symmetric]
    exact real_inner_comm _ _
  · intro x
    rw [geoLeviChange_inner]
    exact h.curvature.nonneg _
  · intro x
    rw [geoLeviChange_inner,geoLeviChange_inner,geo_change_imag,h.curvature.hermitian]
  · intro x hx v
    have hu : ContDiffAt ℝ 2 (geoLogNorm g) (R.symm x) :=
      contDiffAt_const.mul (h.smooth.contDiffAt.log hx.ne')
    have he (w : E) : geoSecond (geoLogNorm (g ∘ R.symm)) x w =
        geoSecond (geoLogNorm g) (R.symm x) (R.symm w) :=
      geoSecond_linear R.symm.toContinuousLinearMap (x := x) hu w
    rw [he,he,geo_change_imag,geoLeviChange_inner]
    exact h.levi _ hx _

end
end Bogomolov