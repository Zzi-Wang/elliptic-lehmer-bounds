import Bogomolov.GeoTanManifold
import Mathlib.Geometry.Manifold.Algebra.LieGroup
/-! Analyticity of addition and negation in the actual manifold
atlas of the base-changed projective group. -/
namespace Bogomolov
open Set Filter Topology Module
open scoped Manifold ContDiff
noncomputable section

variable {I A : Type*} [Fintype I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P)

theorem geo_continuous_from_chart {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace Y] {x : Y} {e : OpenPartialHomeomorph Y E} (hx : x ∈ e.source)
    {f : Y → A} (h : GeoHolomorphic P (f ∘ e.symm) (e x)) :
    @ContinuousAt _ _ _ (geoTopology D.toKummerPresentation) f x := by
  let _ := geoTopology D.toKummerPresentation
  have hh := (h.continuousAt D.toKummerPresentation).comp (f := e) (x := x) (e.continuousAt hx)
  refine hh.congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  simp only [Function.comp_apply,e.left_inv hy]

theorem geo_lie_group :
    let _ := geoTopology D.toKummerPresentation
    ∃ a : ChartedSpace (geoLie D.toKummerPresentation) A, let _ := a
      LieAddGroup 𝓘(ℂ,geoLie D.toKummerPresentation) ω A ∧
      ∀ e ∈ atlas (geoLie D.toKummerPresentation) A, GeoPatch P e := by
  let _ := geoTopology D.toKummerPresentation
  let E := geoLie D.toKummerPresentation
  obtain ⟨a,hM,hP⟩ := geo_ambient_atlas D
  let _ := a
  have ha (x : A) : GeoPatch P (chartAt E x) := hP _ (chart_mem_atlas E x)
  have hx (x : A) : x ∈ (chartAt E x).source := mem_chart_source E x
  have hi (x : A) : GeoHolomorphic P (chartAt E x).symm (chartAt E x x) :=
    (ha x).2 _ ((chartAt E x).map_source (hx x))
  refine ⟨a,{toIsManifold := hM, contMDiff_add := ?_, contMDiff_neg := ?_},hP⟩
  · intro x
    let e : OpenPartialHomeomorph (A × A) (E × E) := chartAt (ModelProd E E) x
    let f := fun z : A × A => z.1 + z.2
    have h₁ : GeoHolomorphic P (fun z : E × E => (chartAt E x.1).symm z.1) (e x) :=
      (hi x.1).comp (h := Prod.fst) analyticAt_fst
    have h₂ : GeoHolomorphic P (fun z : E × E => (chartAt E x.2).symm z.2) (e x) :=
      (hi x.2).comp (h := Prod.snd) analyticAt_snd
    have hf : GeoHolomorphic P (f ∘ e.symm) (e x) := h₁.add D.toKummerPresentation h₂
    have he : x ∈ e.source := mem_chart_source (ModelProd E E) x
    rw [contMDiffAt_iff]
    refine ⟨geo_continuous_from_chart D (e := e) he hf,?_⟩
    have hmem : (f ∘ e.symm) (e x) ∈ (chartAt E (f x)).source := by
      rw [Function.comp_apply,e.left_inv he]
      exact hx _
    exact ((ha _).apply hf hmem).contDiffAt.contDiffWithinAt
  · intro x
    let e := chartAt E x
    let f := fun z : A => -z
    have hf : GeoHolomorphic P (f ∘ e.symm) (e x) := by
      have hh := (geo_holomorphic_const P 0 (e x)).sub D.toKummerPresentation (hi x)
      simp only [zero_sub] at hh
      exact hh
    rw [contMDiffAt_iff]
    refine ⟨geo_continuous_from_chart D (hx x) hf,?_⟩
    have hmem : (f ∘ e.symm) (e x) ∈ (chartAt E (f x)).source := by
      rw [Function.comp_apply,e.left_inv (hx x)]
      exact hx _
    exact ((ha _).apply hf hmem).contDiffAt.contDiffWithinAt

theorem geo_topological_group :
    let _ := geoTopology D.toKummerPresentation
    IsTopologicalAddGroup A := by
  let _ := geoTopology D.toKummerPresentation
  obtain ⟨a,h,_⟩ := geo_lie_group D
  let _ := a
  exact { continuous_add := h.contMDiff_add.continuous, continuous_neg := h.contMDiff_neg.continuous }

end
end Bogomolov
