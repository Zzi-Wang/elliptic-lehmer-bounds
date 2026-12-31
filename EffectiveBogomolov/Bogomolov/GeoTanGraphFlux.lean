import Bogomolov.GeoTanImaginary

/-! The actual regular charts satisfy the pointwise divergence
identity. The complex chain rule supplies the cancellation of the
second derivative in the two conjugate tangent directions. -/
namespace Bogomolov
open Set Filter Topology Module
open scoped RealInnerProductSpace
noncomputable section
variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    {S : Set A} {x : A} (C : GeoChart D.toKummerPresentation S x)

theorem GeoChart.graph_complex (a : E) :
    ∀ᶠ u in 𝓝 0, ∀ v, fderiv ℝ (C.graph D e a) u
      (geoPlaneImag D.toKummerPresentation e S x v) =
      geoImag D.toKummerPresentation e (fderiv ℝ (C.graph D e a) u v) := by
  let L := (geoPlaneCoord D.toKummerPresentation e S x).toContinuousLinearMap
  let M := e.toContinuousLinearEquiv.toContinuousLinearMap
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by
    simpa using (L.continuous.continuousAt (x := 0)).tendsto
  filter_upwards [ht.eventually (C.inLie_analytic D).eventually_analyticAt] with u hu
  let T := fderiv ℂ (C.inLie D) (L u)
  have hd : HasFDerivAt (C.graph D e a) (M.comp ((T.restrictScalars ℝ).comp L)) u :=
    (M.hasFDerivAt.comp u
      ((hu.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp u L.hasFDerivAt)).const_add a
  intro v
  rw [hd.fderiv,geoImag_apply]
  change e (T (geoPlaneCoord _ e S x (geoPlaneImag _ e S x v))) =
    e (Complex.I • e.symm (e (T (L v))))
  rw [geoPlaneImag_coord,map_smul,e.symm_apply_apply]
  rfl

theorem GeoChart.graph_flux (he : GeoHermitian D.toKummerPresentation e)
    (hs : IntegralProper P S) {a : E} (ha : geoUniform D e a = x)
    (hx : x ∈ geoRegularOpen P S) :
    ∀ᶠ u in 𝓝 0, AnalyticAt ℝ (C.graph D e a) u ∧
      Function.Injective (fderiv ℝ (C.graph D e a) u) ∧
      C.graph D e a u ∈ geoPeriodicLift D e S ∧
      ∀ V : E → E, ContDiff ℝ 1 V →
      geoDiv (geoFlux (C.graph D e a) V) u = areaFactor (C.graph D e a) u *
        geoTangentialDiv D e S V (C.graph D e a u) := by
  let φ := C.graph D e a
  have han : AnalyticAt ℝ φ 0 := C.graph_analytic _ _ _
  have hi : Function.Injective (fderiv ℝ φ 0) := by
    rw [(C.graph_derivative D e a).hasFDerivAt.fderiv]
    exact Subtype.val_injective
  have hin := han.fderiv.continuousAt.tendsto.eventually (geo_injective_open hi)
  have hmem : ∀ᶠ u in 𝓝 0, φ u ∈ geoPeriodicLift D e S := C.graph_mem D e hs.closed ha
  have havoid : ∀ᶠ u in 𝓝 0, φ u ∉ geoPeriodicLift D e (geoBad P S) := by
    refine han.continuousAt.tendsto.eventually
      ((geoPeriodicLift_closed D e (geoBad_closed P S)).isOpen_compl.eventually_mem ?_)
    change geoUniform D e (C.graph D e a 0) ∉ geoBad P S
    rw [C.graph_zero,ha]
    exact hx.2
  filter_upwards [han.eventually_analyticAt,hin,hmem,hmem.eventually_nhds,havoid,
    (C.graph_complex D e a).eventually_nhds] with u hu hi' hm hm' hn hJ
  refine ⟨hu,hi',hm,fun V hV => ?_⟩
  have hr : geoUniform D e (φ u) ∈ geoRegular P S := geoRegularOpen_subset P S ⟨hm,hn⟩
  have heq := geoLift_range D e hs hr hu.differentiableAt hm'
    (geoPlane_rank _ e (geoRegularOpen_subset P S hx)) hi'
  unfold geoTangentialDiv
  rw [← heq]
  let K := (geoImag D.toKummerPresentation e).toContinuousLinearMap
  let J := geoPlaneImag D.toKummerPresentation e S x
  refine geo_flux_identity hu hi' (hV.contDiffAt) J (geoPlaneImag_square _ e) ?_
    (geo_complex_hessian hu J K (geoImag_square _ e) hJ)
  intro v w
  rw [hJ.self_of_nhds v,hJ.self_of_nhds w,geoImag_inner _ e he]

end
end Bogomolov