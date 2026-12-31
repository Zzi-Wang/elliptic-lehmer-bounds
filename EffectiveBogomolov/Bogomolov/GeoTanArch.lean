import Bogomolov.GeoTanEuclidean

/-! Archimedean realization directly from the original projective
model and a field embedding. No Lie group, lattice or analytic atlas
is supplied by the caller. -/
namespace Bogomolov
open Set Filter Topology Module
open scoped ContDiff Manifold
noncomputable section

variable {I A F : Type*} [Field F] [IsAlgClosed F] [Fintype I] [AddCommGroup A]
    {P : A → I → F} (D : PolarizedModel P) (σ : F →+* ℂ)

theorem geo_archimedean_group :
    let B := geoExtension σ
    let H := D.toKummerPresentation
    let _ := geoTopology (B.kummer H)
    CompactSpace (B.points H) ∧ ConnectedSpace (B.points H) ∧ T2Space (B.points H) ∧
      SecondCountableTopology (B.points H) ∧
      finrank ℂ (geoLie (B.kummer H)) = ambientDim P ∧
      ∃ a : ChartedSpace (geoLie (B.kummer H)) (B.points H), let _ := a
        LieAddGroup 𝓘(ℂ,geoLie (B.kummer H)) ω (B.points H) ∧
        ∀ e ∈ atlas (geoLie (B.kummer H)) (B.points H), GeoPatch (B.coords H) e := by
  let B := geoExtension σ
  let D' := B.polarized D
  exact ⟨geo_compact D',geo_connected D',geo_hausdorff D',geo_second_countable D',
    (geoLie_rank D').trans (B.ambientDim_eq _),geo_lie_group D'⟩

theorem geo_archimedean_cover [DecidableEq I] :
    let B := geoExtension σ
    let H := D.toKummerPresentation
    let _ := geoTopology (B.kummer H)
    ∃ f : geoLie (B.kummer H) →+ B.points H,
      Function.Surjective f ∧ IsCoveringMap f ∧ (∀ v, GeoHolomorphic (B.coords H) f v) ∧
      DiscreteTopology f.ker ∧
      ∃ b : Basis (Fin (2 * ambientDim P)) ℝ (geoLie (B.kummer H)),
        f.ker = (Submodule.span ℤ (range b)).toAddSubgroup := by
  let B := geoExtension σ
  let D' := B.polarized D
  let _ := geoTopology D'.toKummerPresentation
  refine ⟨geoExp D',geoExp_surjective D',geoExp_covering D',
    geoExp_holomorphic D',geoExp_discrete D',?_⟩
  rw [← B.ambientDim_eq D.toKummerPresentation]
  exact geoExp_lattice D'

theorem geo_archimedean_regular {S : Set A} (hs : IntegralProper P S) (ht : transverse P S) :
    let B := geoExtension σ
    let H := D.toKummerPresentation
    let P' := B.coords H
    let S' := B.subvar H S
    let T := geoRegularOpen P' S'
    let _ := geoTopology (B.kummer H)
    dimension P' S' = dimension P S ∧ projectiveDegree P' S' = projectiveDegree P S ∧
      S' ⊆ @closure _ (zariski P') T ∧
      (⨆ x : T, geoTangent (B.kummer H) S' x.val) = geoLie (B.kummer H) ∧
      ∃ a : ChartedSpace (Fin (dimension P S) → ℂ) T, let _ := a
        IsManifold 𝓘(ℂ,Fin (dimension P S) → ℂ) ω T ∧
        ∀ e ∈ atlas (Fin (dimension P S) → ℂ) T, GeoPatch (P' ∘ Subtype.val) e := by
  let B := geoExtension σ
  let D' := B.polarized D
  let H := D.toKummerPresentation
  have hs' := B.proper H hs
  have ht' := B.transverse H ht
  refine ⟨B.dimension_eq H S,B.projectiveDegree_eq H S,
    geoRegularOpen_dense D'.closed D'.nonzero hs'.integral hs'.closed,
    geo_regular_tangent_sup D' hs' ht',?_⟩
  rw [← B.dimension_eq H S]
  exact geo_regular_atlas D' hs'

end
end Bogomolov
