import Bogomolov.GeoTanAtlas

/-! The complex group and the dense regular locus of an integral
subvariety carry genuine complex manifold structures of the dimensions
computed by the projective Hilbert function. -/
namespace Bogomolov
open Set Filter Topology Module
open scoped ContDiff Manifold
noncomputable section

variable {I A : Type*} [Fintype I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P) {S T : Set A}

theorem geo_ambient_atlas :
    let _ := geoTopology D.toKummerPresentation
    ∃ a : ChartedSpace (geoLie D.toKummerPresentation) A, let _ := a
      IsManifold 𝓘(ℂ,geoLie D.toKummerPresentation) ω A ∧
      ∀ e ∈ atlas (geoLie D.toKummerPresentation) A, GeoPatch P e := by
  classical
  let _ := geoTopology D.toKummerPresentation
  apply geo_atlas
  intro x
  let C := geoAmbientChart D x
  obtain ⟨e,he,hf,hi,hn,hg⟩ := C.ambient_homeomorph D
  have hp : GeoPatch P e := by
    refine geoPatch_of_lift (D.entry_ne x) C.coord.toContinuousLinearMap hn hf
      (φ := C.param) ?_
    rw [hi]
    exact hg
  let L : geoTangent D.toKummerPresentation univ x ≃L[ℂ] geoLie D.toKummerPresentation :=
    (LinearEquiv.ofEq _ _ (geoTangent_univ _ x)).toContinuousLinearEquiv
  exact ⟨e.trans L.toHomeomorph.toOpenPartialHomeomorph,⟨he,mem_univ _⟩,hp.linear L⟩

theorem geo_subvariety_atlas (hs : IntegralProper P S)
    (ht : T ⊆ geoRegular P S)
    (ho : ∀ x ∈ T, ∀ᶠ y in @nhds _ (geoTopology D.toKummerPresentation) x, y ∈ S → y ∈ T) :
    let _ := geoTopology D.toKummerPresentation
    ∃ a : ChartedSpace (Fin (dimension P S) → ℂ) T, let _ := a
      IsManifold 𝓘(ℂ,Fin (dimension P S) → ℂ) ω T ∧
      ∀ e ∈ atlas (Fin (dimension P S) → ℂ) T, GeoPatch (P ∘ Subtype.val) e := by
  classical
  let _ := geoTopology D.toKummerPresentation
  apply geo_atlas
  intro x
  let C := geoRegularChart D hs (ht x.prop)
  obtain ⟨e,he,hf,_,hn,hg⟩ := C.homeomorph D hs.closed x.prop (fun _ h => (ht h).1)
    (ho _ x.prop)
  have hp : GeoPatch (P ∘ Subtype.val) e :=
    geoPatch_of_lift (D.entry_ne x) C.coord.toContinuousLinearMap hn hf (φ := C.param) hg
  let V := geoTangent D.toKummerPresentation S x.val
  have hv : finrank ℂ V = finrank ℂ (Fin (dimension P S) → ℂ) := by
    rw [finrank_pi,Fintype.card_fin]
    exact geoTangent_regular _ (ht x.prop)
  let L := (LinearEquiv.ofFinrankEq _ _ hv).toContinuousLinearEquiv
  exact ⟨e.trans L.toHomeomorph.toOpenPartialHomeomorph,⟨he,mem_univ _⟩,hp.linear L⟩

theorem geo_regular_atlas (hs : IntegralProper P S) :
    let _ := geoTopology D.toKummerPresentation
    ∃ a : ChartedSpace (Fin (dimension P S) → ℂ) (geoRegularOpen P S), let _ := a
      IsManifold 𝓘(ℂ,Fin (dimension P S) → ℂ) ω (geoRegularOpen P S) ∧
      ∀ e ∈ atlas (Fin (dimension P S) → ℂ) (geoRegularOpen P S),
        GeoPatch (P ∘ Subtype.val) e := by
  let _ := geoTopology D.toKummerPresentation
  refine geo_subvariety_atlas D hs (geoRegularOpen_subset P S) ?_
  intro x hx
  have hu := geo_closed D.toKummerPresentation
    (show @IsClosed _ (zariski P) (@closure _ (zariski P) (S \ geoRegular P S)) from
      @isClosed_closure _ (zariski P) _)
  filter_upwards [hu.isOpen_compl.mem_nhds hx.2] with y hy
  exact fun h => ⟨h,hy⟩

end
end Bogomolov
