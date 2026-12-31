import Bogomolov.GeoTanGlobalCurve

/-! Adding global one-parameter subgroups yields a global additive
map whose expression in the origin chart has strict derivative the
identity. The argument uses a real basis of the Lie space. -/
namespace Bogomolov
open Set Filter Topology Module
noncomputable section
variable {A E : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (C : GeoAddChart A E)

omit [IsTopologicalAddGroup A] in
theorem GeoAddChart.add_maps {f g : E →+ A}
    (hf : Continuous f) (hg : Continuous g)
    {L M : E →L[ℝ] E} (hL : HasStrictFDerivAt (C.c ∘ f) L 0)
    (hM : HasStrictFDerivAt (C.c ∘ g) M 0) :
    HasStrictFDerivAt (C.c ∘ ⇑(f+g)) (L+M) 0 := by
  let p := fun x => (C.c (f x),C.c (g x))
  have h : HasStrictFDerivAt C.sumLaw (fderiv ℝ C.sumLaw 0) (p 0) := by
    simp only [p,map_zero,C.c0]
    exact C.plus_analytic.hasStrictFDerivAt
  have hh := h.comp 0 (f := p) (hL.prodMk hM)
  have he : (fderiv ℝ C.sumLaw 0).comp (L.prod M) = L + M := by
    ext x
    exact C.sum_derivative _ _
  rw [he] at hh
  refine hh.congr_of_eventuallyEq ?_
  have ht : Tendsto f (𝓝 0) (𝓝 0) := by simpa using (hf.continuousAt (x := 0)).tendsto
  have hu : Tendsto g (𝓝 0) (𝓝 0) := by simpa using (hg.continuousAt (x := 0)).tendsto
  filter_upwards [ht.eventually C.left,hu.eventually C.left] with x hx hx'
  change C.c (C.p (C.c (f x)) + C.p (C.c (g x))) = C.c (f x + g x)
  rw [hx,hx']

theorem GeoAddChart.rank_one [CompleteSpace E] (v : E) (L : E →L[ℝ] ℝ) :
    ∃ f : E →+ A, Continuous f ∧ HasStrictFDerivAt (C.c ∘ f) (L.smulRight v) 0 := by
  obtain ⟨γ,hc,hd⟩ := C.one_parameter v
  have hh : HasStrictFDerivAt (C.c ∘ γ) (ContinuousLinearMap.toSpanSingleton ℝ v) (L 0) := by
    rw [map_zero]
    exact hd.hasStrictFDerivAt
  let f := γ.comp L.toLinearMap.toAddMonoidHom
  exact ⟨f,(continuous_of_continuousAt_zero γ hc).comp L.continuous,
    hh.comp 0 L.hasStrictFDerivAt⟩

theorem GeoAddChart.finite_sum [CompleteSpace E] {J : Type*} (v : J → E) (L : J → E →L[ℝ] ℝ)
    (t : Finset J) :
    ∃ f : E →+ A, Continuous f ∧
      HasStrictFDerivAt (C.c ∘ f) (∑ i ∈ t, (L i).smulRight (v i)) 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨0,continuous_const,hasStrictFDerivAt_const (𝕜 := ℝ) (C.c 0) (0:E)⟩
  | @insert a t ha ih =>
    obtain ⟨f,hf,hd⟩ := C.rank_one (v a) (L a)
    obtain ⟨g,hg,hd'⟩ := ih
    rw [Finset.sum_insert ha]
    exact ⟨f+g,hf.add hg,C.add_maps hf hg hd hd'⟩

theorem GeoAddChart.exponential [FiniteDimensional ℝ E] :
    ∃ f : E →+ A, Continuous f ∧
      HasStrictFDerivAt (C.c ∘ f) (ContinuousLinearMap.id ℝ E) 0 := by
  let b := finBasis ℝ E
  let L := fun i => (b.coord i).toContinuousLinearMap
  have he : (∑ i, (L i).smulRight (b i)) = ContinuousLinearMap.id ℝ E := by
    ext x
    change ContinuousLinearMap.apply ℝ E x (∑ i, (L i).smulRight (b i)) = _
    rw [map_sum]
    exact b.sum_repr x
  rw [← he]
  exact C.finite_sum b L Finset.univ

end
end Bogomolov
