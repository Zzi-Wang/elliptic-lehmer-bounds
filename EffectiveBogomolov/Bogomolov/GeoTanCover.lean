import Bogomolov.GeoTanExponential
import Mathlib.Topology.Covering.Quotient
/-! The exponential is an open covering with discrete kernel. Its
surjectivity follows from algebraic divisibility and compactness. -/
namespace Bogomolov
open Set Filter Topology
noncomputable section
variable {A E : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (C : GeoAddChart A E) {f : E →+ A}

theorem GeoAddChart.open_exp (hf : Continuous f)
    (hd : HasStrictFDerivAt (C.c ∘ f) (ContinuousLinearMap.id ℝ E) 0) : IsOpenMap f := by
  have hd' : HasStrictFDerivAt (C.c ∘ f)
      (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 := hd
  have hm := hd'.map_nhds_eq_of_equiv
  rw [Function.comp_apply,map_zero,C.c0] at hm
  have ht : Tendsto f (𝓝 0) (𝓝 0) := by simpa using (hf.continuousAt (x := 0)).tendsto
  have he : C.p ∘ (C.c ∘ f) =ᶠ[𝓝 0] f := ht.eventually C.left
  have he' : C.p ∘ C.c =ᶠ[𝓝 0] id := C.left
  have hc : Filter.map C.c (𝓝 0) ≤ 𝓝 0 := by
    have h := C.cc.tendsto
    rw [C.c0] at h
    exact h
  apply IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.mpr
  calc
    𝓝 (0:A) = Filter.map C.p (Filter.map C.c (𝓝 0)) := by
      rw [Filter.map_map,Filter.map_congr he',Filter.map_id]
    _ ≤ Filter.map C.p (𝓝 0) := Filter.map_mono hc
    _ = Filter.map f (𝓝 0) := by
      nth_rw 1 [← hm]
      rw [Filter.map_map,Filter.map_congr he]

omit [IsTopologicalAddGroup A] in
theorem GeoAddChart.discrete_exp
    (hd : HasStrictFDerivAt (C.c ∘ f) (ContinuousLinearMap.id ℝ E) 0) :
    DiscreteTopology f.ker := by
  have hd' : HasStrictFDerivAt (C.c ∘ f)
      (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 := hd
  have he := hd'.eventually_left_inverse
  apply discreteTopology_of_isOpen_singleton_zero
  apply isOpen_iff_mem_nhds.mpr
  rintro _ rfl
  have ht : Tendsto (Subtype.val : f.ker → E) (𝓝 0) (𝓝 0) := continuous_subtypeVal.continuousAt
  filter_upwards [ht.eventually he] with x hx
  have hx0 : f x.val = 0 := x.prop
  apply Subtype.ext
  exact hx.symm.trans ((congrArg (hd'.localInverse (C.c ∘ f) (ContinuousLinearEquiv.refl ℝ E) 0)
    (show (C.c ∘ f) x.val = (C.c ∘ f) 0 by rw [Function.comp_apply,hx0,Function.comp_apply,map_zero])).trans he.self_of_nhds)

end
noncomputable section
variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P)

theorem geo_covering_exists :
    let _ := geoTopology D.toKummerPresentation
    ∃ f : geoLie D.toKummerPresentation →+ A, Continuous f ∧ IsOpenMap f ∧
      Function.Surjective f ∧ DiscreteTopology f.ker ∧ IsCoveringMap f ∧
      HasStrictFDerivAt ((geoAddChart D).c ∘ f) (ContinuousLinearMap.id ℝ _) 0 := by
  let _ := geoTopology D.toKummerPresentation
  have _ := geo_topological_group D
  let C := geoAddChart D
  obtain ⟨f,hf,hd⟩ := C.exponential
  have ho := C.open_exp hf hd
  have hk := C.discrete_exp hd
  have hs : Function.Surjective f := by
    apply geo_surjective_of_nhds D
    have h := ho.image_mem_nhds (x := 0) univ_mem
    rwa [image_univ,map_zero] at h
  have hc := (ho.isQuotientMap hf hs).isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom
    (isDiscrete_iff_discreteTopology.mpr hk)
  exact ⟨f,hf,ho,hs,hk,hc.isCoveringMap _ _,hd⟩

end
end Bogomolov
