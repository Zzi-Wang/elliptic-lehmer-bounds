import Bogomolov.GeoTanRowBounds

/-! Oriented Jacobian identity for a complex immersion. A change of
complex tangent coordinates has nonnegative real determinant. Thus
the signed real determinant in coordinates differs from its value
in an oriented tangent frame by the ordinary positive area factor. -/
namespace Bogomolov
open Set Module
noncomputable section
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : E ≃ₗᵢ[ℝ] E}

theorem geo_complex_det_nonneg (A : GeoParam d →ₗ[ℝ] GeoParam d)
    (hA : ∀ z, A (Complex.I • z) = Complex.I • A z) : 0 ≤ LinearMap.det A := by
  have hs (a : ℂ) (z : GeoParam d) : a • z = a.re • z + a.im • (Complex.I • z) := by
    conv_lhs => rw [← Complex.re_add_im a,add_smul,mul_smul]
    exact congrArg₂ (· + ·) (IsScalarTower.algebraMap_smul ℂ a.re z)
      (IsScalarTower.algebraMap_smul ℂ a.im (Complex.I • z))
  let B : GeoParam d →ₗ[ℂ] GeoParam d := {
    toFun := A
    map_add' := map_add A
    map_smul' := fun a z => by
      rw [RingHom.id_apply,hs,hs a (A z),map_add,map_smul,map_smul,hA] }
  change 0 ≤ LinearMap.det (B.restrictScalars ℝ)
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply,Complex.normSq_eq_norm_sq]
  exact sq_nonneg _

theorem geo_oriented_factor (hJ : ∀ x, J (J x) = -x) {T : Fin d → E}
    (ho : Orthonormal ℝ (geoPairFrame J T)) {F : GeoParam d →L[ℝ] E}
    (hr : LinearMap.range F.toLinearMap ≤ Submodule.span ℝ (range (geoPairFrame J T)))
    (hc : ∀ v, F (Complex.I • v) = J (F v)) :
    ∃ A : GeoParam d →ₗ[ℝ] GeoParam d, F.toLinearMap = (geoPairMap J T).comp A ∧
      LinearMap.det A = geoJacobian F := by
  let U := geoPairMap J T
  have hu : Function.Injective U := (geoPairIsometry J T ho).injective
  obtain ⟨B,hB⟩ := U.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hu)
  let A := B.comp F.toLinearMap
  have he (z : GeoParam d) : U (A z) = F z := by
    rw [← geoPairMap_range] at hr
    obtain ⟨w,hw⟩ := hr (LinearMap.mem_range_self F.toLinearMap z)
    change U (B (F.toLinearMap z)) = F.toLinearMap z
    rw [← hw,← LinearMap.comp_apply B U,hB,LinearMap.id_apply]
  have hc' (v : GeoParam d) : A (Complex.I • v) = Complex.I • A v := by
    apply hu
    rw [he,hc,show U (Complex.I • A v) = J (U (A v)) from geoPairMap_complex J T hJ _,he]
  have he' : F = (geoPairIsometry J T ho).toContinuousLinearMap.comp A.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun z => (he z).symm
  refine ⟨A,LinearMap.ext fun z => (he z).symm,?_⟩
  rw [he',geoJacobian_comp_isometry]
  exact (abs_of_nonneg (geo_complex_det_nonneg A hc')).symm

theorem geo_oriented_jacobian (hJ : ∀ x, J (J x) = -x) {T : Fin d → E}
    (ho : Orthonormal ℝ (geoPairFrame J T)) {F : GeoParam d →L[ℝ] E}
    (hr : LinearMap.range F.toLinearMap ≤ Submodule.span ℝ (range (geoPairFrame J T)))
    (hc : ∀ v, F (Complex.I • v) = J (F v)) (L : GeoRows (GeoPair d) E) :
    (geoRowMatrix L (F ∘ geoParamBasis d)).det =
      geoJacobian F * (geoRowMatrix L (geoPairFrame J T)).det := by
  obtain ⟨A,hA,hd⟩ := geo_oriented_factor hJ ho hr hc
  have h : geoPairFrame J T = geoPairMap J T ∘ geoParamBasis d :=
    (funext (geoPairMap_apply J T)).symm
  change (geoRowMatrix L (F.toLinearMap ∘ geoParamBasis d)).det = _
  rw [h,← geoRowsMap_det,← geoRowsMap_det,hA,← LinearMap.comp_assoc,LinearMap.det_comp,hd,mul_comm]

theorem geo_oriented_unique (hJ : ∀ x, J (J x) = -x) {T U : Fin d → E}
    (hT : Orthonormal ℝ (geoPairFrame J T)) (hU : Orthonormal ℝ (geoPairFrame J U))
    (he : Submodule.span ℝ (range (geoPairFrame J T)) =
      Submodule.span ℝ (range (geoPairFrame J U))) (L : GeoRows (GeoPair d) E) :
    (geoRowMatrix L (geoPairFrame J T)).det = (geoRowMatrix L (geoPairFrame J U)).det := by
  let V := geoPairIsometry J T hT
  have hr : LinearMap.range V.toContinuousLinearMap.toLinearMap ≤
      Submodule.span ℝ (range (geoPairFrame J U)) := (geoPairMap_range J T).le.trans he.le
  have hw : geoJacobian V.toContinuousLinearMap = 1 := by
    have h := geoJacobian_comp_isometry (ContinuousLinearMap.id ℝ _) V
    simpa using h
  have h := geo_oriented_jacobian hJ hU hr (geoPairMap_complex J T hJ) L
  rw [hw,one_mul] at h
  exact (congrArg (fun t => (geoRowMatrix L t).det) (funext (geoPairMap_apply J T)).symm).trans h

end
end Bogomolov