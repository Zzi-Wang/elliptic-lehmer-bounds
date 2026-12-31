import Bogomolov.GeoTanOrientedJac

/-! Every nondegenerate analytic parametrization is locally onto
the regular lifted variety. Consequently one may work inside a
compact subset of its domain when testing a local differential. -/
namespace Bogomolov
open Set Filter Module Topology Metric
noncomputable section
variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    {D : PolarizedModel P} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E} {S : Set A}
    (C : GeoLiftPatch D e S)

omit [FiniteDimensional ℝ E] in
theorem GeoLiftPatch.complex {u} (hu : u ∈ C.window) (v : GeoParam (dimension P S)) :
    fderiv ℝ C.param u (Complex.I • v) =
      geoImag D.toKummerPresentation e (fderiv ℝ C.param u v) := by
  have h := e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp u
    ((C.analytic _ hu).differentiableAt.hasFDerivAt.restrictScalars ℝ)
  have he : fderiv ℝ C.param u = e.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((fderiv ℂ C.f u).restrictScalars ℝ) := h.fderiv
  rw [he,geoImag_apply]
  change e (fderiv ℂ C.f u (Complex.I • v)) =
    e (Complex.I • e.symm (e (fderiv ℂ C.f u v)))
  rw [map_smul,e.symm_apply_apply]

theorem GeoLiftPatch.cover_local (hs : IntegralProper P S) {u} (hu : u ∈ C.window)
    (ha : geoUniform D e (C.param u) ∈ geoRegular P S) {K} (hk : K ∈ 𝓝 u) :
    ∀ᶠ y in 𝓝 (C.param u), y ∈ geoPeriodicLift D e S → y ∈ C.param '' K := by
  let a := C.param u
  let B := geoRegularChart D hs ha
  let F := B.graph D e a
  let G := B.inverseGraph D e
  let H := G ∘ C.param
  have hG : AnalyticAt ℝ G a := B.inverseGraph_analytic D e rfl
  have hH : AnalyticAt ℝ H u := hG.comp (f := C.param) (C.smooth hu)
  have h0 : H u = 0 := B.inverseGraph_zero D e rfl
  have he : C.param =ᶠ[𝓝 u] F ∘ H := by
    filter_upwards [C.isOpen.eventually_mem hu,(C.smooth hu).continuousAt.tendsto.eventually
      (B.graph_inverse D e rfl)] with z hz he
    exact (he (C.inside hz)).symm
  have hF : DifferentiableAt ℝ F (H u) := by
    rw [h0]
    exact (B.graph_analytic D e a).differentiableAt
  have hi : Function.Injective (fderiv ℝ H u) := by
    have h' : Function.Injective (fderiv ℝ C.param u) := C.immersion _ hu
    rw [he.fderiv_eq,fderiv_comp _ hF hH.differentiableAt] at h'
    exact fun x y hxy => h' (congrArg (fderiv ℝ F (H u)) hxy)
  have hd : finrank ℝ (GeoParam (dimension P S)) =
      finrank ℝ (geoPlane D.toKummerPresentation e S (geoUniform D e a)) :=
    (geoParam_rank _).trans (geoPlane_rank _ e ha).symm
  have hh := hH.hasStrictFDerivAt.map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi))
  have hm : H '' (K ∩ {z | C.param z = F (H z)}) ∈ 𝓝 (G a) := by
    rw [show G a = H u from rfl,← hh]
    exact image_mem_map (inter_mem hk he)
  filter_upwards [hG.continuousAt.preimage_mem_nhds hm,B.graph_inverse D e rfl] with y hy hy'
  intro h
  obtain ⟨z,⟨hz,hz'⟩,he'⟩ := hy
  exact ⟨z,hz,Eq.trans hz' ((congrArg F he').trans (hy' h))⟩

theorem GeoLiftPatch.compact_near (hs : IntegralProper P S) {u} (hu : u ∈ C.window)
    (ha : geoUniform D e (C.param u) ∈ geoRegularOpen P S) :
    ∃ s K, IsOpen s ∧ IsCompact K ∧ K ⊆ s ∧ s ⊆ C.window ∧
      (∀ z ∈ s, geoUniform D e (C.param z) ∈ geoRegular P S) ∧
      ∀ᶠ y in 𝓝 (C.param u), y ∈ geoPeriodicLift D e S → y ∈ C.param '' K := by
  have hv := (C.smooth hu).continuousAt.tendsto.eventually
    ((geoPeriodicLift_closed D e (geoBad_closed P S)).isOpen_compl.eventually_mem
      (show C.param u ∈ (geoPeriodicLift D e (geoBad P S))ᶜ from ha.2))
  obtain ⟨s,h,ho,hmem⟩ := _root_.eventually_nhds_iff.mp
    ((C.isOpen.eventually_mem hu).and hv)
  obtain ⟨K,hK,hU,hK'⟩ := exists_compact_subset ho hmem
  refine ⟨s,K,ho,hK,hK',fun _ hz => (h _ hz).1,fun _ hz => ?_,C.cover_local hs hu
    (geoRegularOpen_subset _ _ ha) (mem_interior_iff_mem_nhds.mp hU)⟩
  exact geoRegularOpen_subset _ _ ⟨C.inside (h _ hz).1,(h _ hz).2⟩

end
end Bogomolov