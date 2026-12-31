import Bogomolov.GeoTanHolomorphic
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Analytic atlas from local lifts into homogeneous coordinates.
Each coordinate function is a linear map after pivot normalization.
The transition maps are holomorphic wherever their charts overlap. -/
namespace Bogomolov
open Set Filter Topology Module
open scoped Manifold ContDiff
noncomputable section
variable {I X E B : Type*} [Fintype I] [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup B] [NormedSpace ℂ B]
    {P : X → I → ℂ} {e : OpenPartialHomeomorph X E}

def GeoPatch (P : X → I → ℂ) (e : OpenPartialHomeomorph X E) : Prop :=
  (∃ (i : I) (a : ℂ) (L : (I → ℂ) →L[ℂ] E), (∀ x ∈ e.source, P x i ≠ 0) ∧
    (⇑e) = L ∘ geoScale i a ∘ P) ∧
  (∀ z ∈ e.target, GeoHolomorphic P e.symm z)

theorem GeoPatch.apply (he : GeoPatch P e) {f : B → X} {b : B}
    (hf : GeoHolomorphic P f b) (hb : f b ∈ e.source) :
    AnalyticAt ℂ (e ∘ f) b := by
  obtain ⟨⟨i,a,L,hn,he⟩,_⟩ := he
  rw [he]
  exact (L.analyticAt _).comp (hf.normalized a (hn _ hb))

theorem GeoPatch.transition (he : GeoPatch P e) {g : OpenPartialHomeomorph X E}
    (hg : GeoPatch P g) {v : E} (hv : v ∈ (e.symm.trans g).source) :
    AnalyticAt ℂ (e.symm.trans g) v :=
  hg.apply (he.2 v hv.1) hv.2

theorem GeoPatch.linear (he : GeoPatch P e) (L : E ≃L[ℂ] B) :
    GeoPatch P (e.trans L.toHomeomorph.toOpenPartialHomeomorph) := by
  obtain ⟨⟨i,a,M,hn,hM⟩,ha⟩ := he
  constructor
  · refine ⟨i,a,L.toContinuousLinearMap.comp M,fun x hx => hn x hx.1,?_⟩
    funext x
    rw [OpenPartialHomeomorph.trans_apply,hM]
    rfl
  · intro z hz
    exact (ha (L.symm z) hz.2).comp (L.symm.analyticAt z)

theorem geoPatch_of_lift {i : I} {a : ℂ} (ha : a ≠ 0) (L : (I → ℂ) →L[ℂ] E)
    (hn : ∀ x ∈ e.source, P x i ≠ 0) (he : (⇑e) = L ∘ geoScale i a ∘ P)
    {φ : E → I → ℂ}
    (hφ : ∀ z ∈ e.target, AnalyticAt ℂ φ z ∧ geoScale i a (P (e.symm z)) = φ z) :
    GeoPatch P e := by
  refine ⟨⟨i,a,L,hn,he⟩,fun z hz => ⟨φ,(hφ z hz).1,?_⟩⟩
  filter_upwards [e.open_target.mem_nhds hz] with w hw
  exact ⟨_,div_ne_zero ha (hn _ (e.map_target hw)),(hφ w hw).2.symm⟩

theorem geo_atlas [CompleteSpace E]
    (h : ∀ x : X, ∃ e : OpenPartialHomeomorph X E, x ∈ e.source ∧ GeoPatch P e) :
    ∃ a : ChartedSpace E X, let _ := a
      IsManifold 𝓘(ℂ,E) ω X ∧ ∀ e ∈ atlas E X, GeoPatch P e := by
  choose c hc hp using h
  let a : ChartedSpace E X := {
    atlas := range c
    chartAt := c
    mem_chart_source := hc
    chart_mem_atlas := fun x => mem_range_self x }
  let _ := a
  have he : ∀ e ∈ atlas E X, GeoPatch P e := by
    rintro _ ⟨x,rfl⟩
    exact hp x
  refine ⟨a,?_,he⟩
  apply isManifold_of_contDiffOn
  intro e g he' hg' v hv
  exact ((he e he').transition (he g hg') hv.1).contDiffAt.contDiffWithinAt

end
end Bogomolov
