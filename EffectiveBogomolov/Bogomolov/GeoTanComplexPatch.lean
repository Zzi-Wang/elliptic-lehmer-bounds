import Bogomolov.GeoTanGraphFlux
import Bogomolov.GeoTanAreaIntegral

/-! Holomorphic regular charts in a single common complex parameter space.
The map into the Lie algebra is holomorphic even when its realization
in the metric space uses an arbitrary real frame. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory
noncomputable section
variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A}

abbrev GeoParam (d : ℕ) := EuclideanSpace ℂ (Fin d)

structure GeoLiftPatch (S : Set A) where
  f : GeoParam (dimension P S) → geoLie D.toKummerPresentation
  window : Set (GeoParam (dimension P S))
  isOpen : IsOpen window
  analytic : ∀ z ∈ window, AnalyticAt ℂ f z
  inj : InjOn (e ∘ f) window
  immersion : ∀ z ∈ window, Function.Injective (fderiv ℝ (e ∘ f) z)
  inside : MapsTo (e ∘ f) window (geoPeriodicLift D e S)

variable {D e} in
def GeoLiftPatch.param (C : GeoLiftPatch D e S) := e ∘ C.f

variable {D e} in
omit [FiniteDimensional ℝ E] in
theorem GeoLiftPatch.smooth (C : GeoLiftPatch D e S) {z} (hz : z ∈ C.window) :
    AnalyticAt ℝ C.param z :=
  (e.toContinuousLinearEquiv.analyticAt _).comp (C.analytic z hz).restrictScalars

theorem geo_complex_patch (hs : IntegralProper P S) {a : E}
    (ha : geoUniform D e a ∈ geoRegular P S) :
    ∃ C : GeoLiftPatch D e S, ∃ U : Set E, IsOpen U ∧ a ∈ U ∧
      U ∩ geoPeriodicLift D e S ⊆ C.param '' C.window := by
  let H := D.toKummerPresentation
  let x := geoUniform D e a
  let C := geoRegularChart D hs ha
  let W := GeoParam (dimension P S)
  let L : W ≃L[ℂ] geoTangent H S x := (LinearEquiv.ofFinrankEq _ _ (R := ℂ)
    (by rw [geoTangent_regular H ha]; simp [W,GeoParam])).toContinuousLinearEquiv
  let f := fun z : W => e.symm a + C.inLie D (L z)
  have hf : AnalyticAt ℂ f 0 := analyticAt_const.fun_add
    ((C.inLie_analytic D).comp_of_eq (L.analyticAt 0) (map_zero _))
  have hφ : AnalyticAt ℝ (e ∘ f) 0 := (e.toContinuousLinearEquiv.analyticAt _).comp
    hf.restrictScalars
  have hi : Function.Injective (fderiv ℝ (e ∘ f) 0) := by
    have h0 : HasFDerivAt (C.inLie D) (C.inclusion D) (L 0) := by
      rw [map_zero]
      exact (C.inLie_derivative D).hasFDerivAt
    have h := (h0.comp 0 L.toContinuousLinearMap.hasFDerivAt).const_add (e.symm a)
    erw [(e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp 0
      (h.restrictScalars ℝ)).fderiv]
    intro u v huv
    exact L.injective (Subtype.ext (congrArg (fun b : geoLie H => b.val) (e.injective huv)))
  have hi' := hφ.fderiv.continuousAt.tendsto.eventually (geo_injective_open hi)
  have hL : Tendsto L (𝓝 0) (𝓝 0) := by
    simpa using (L.continuous.continuousAt (x := 0)).tendsto
  have hleft : ∀ᶠ z in 𝓝 0, C.vectorMap (geoUniform D e (e (f z))) = L z ∧
      e (f z) ∈ geoPeriodicLift D e S := by
    filter_upwards [hL.eventually C.vector_point,hL.eventually (C.exp_inLie D),
      hL.eventually (C.point_mem hs.closed)] with z hz he hm
    have ht : geoUniform D e (e (f z)) = C.pointMap (L z) := by
      rw [geoUniform_apply,e.symm_apply_apply]
      unfold f
      rw [map_add,he,← geoUniform_apply,add_sub_cancel]
    exact ⟨by rw [ht,hz],show geoUniform D e (e (f z)) ∈ S from ht ▸ hm⟩
  obtain ⟨s,h,ho,hz⟩ := _root_.eventually_nhds_iff.mp
    (hf.eventually_analyticAt.and (hi'.and hleft))
  have hinj : InjOn (e ∘ f) s := by
    intro u hu v hv huv
    apply L.injective
    rw [← (h u hu).2.2.1,← (h v hv).2.2.1]
    exact congrArg (C.vectorMap ∘ geoUniform D e) huv
  let B : GeoLiftPatch D e S := ⟨f,s,ho,fun _ h' => (h _ h').1,hinj,
    fun _ h' => (h _ h').2.1,fun _ h' => (h _ h').2.2.2⟩
  let q := L.symm ∘ geoPlaneCoord H e S x
  have hq : Continuous q := L.symm.continuous.comp (geoPlaneCoord _ _ _ _).continuous_of_finiteDimensional
  have hq0 : q 0 = 0 := by simp [q]
  have hv : q ⁻¹' s ∈ 𝓝 0 := hq.continuousAt.preimage_mem_nhds
    (ho.mem_nhds (by rw [hq0]; exact hz))
  obtain ⟨U,hU,hUo,hUa⟩ := _root_.eventually_nhds_iff.mp (C.graph_covers D e rfl hv)
  refine ⟨B,U,hUo,hUa,fun y hy => ?_⟩
  obtain ⟨v,hv,he⟩ := hU y hy.1 hy.2
  refine ⟨q v,hv,?_⟩
  change e (e.symm a + C.inLie D (L (L.symm _))) = y
  rw [L.apply_symm_apply,map_add,e.apply_symm_apply]
  exact he

end
end Bogomolov