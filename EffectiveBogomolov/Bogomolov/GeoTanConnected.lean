import Bogomolov.GeoTanDivisible
import Bogomolov.GeoTanCompact
import Mathlib.Topology.Algebra.OpenSubgroup

/-! Divisibility and compactness rule out proper open subgroups.
Since the group is locally connected this proves analytic connectedness
without invoking a comparison theorem for connected components. -/
namespace Bogomolov
open Set Topology
noncomputable section
variable {I A : Type*} [Fintype I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P)

theorem geo_open_subgroup (U : AddSubgroup A)
    (hU : @IsOpen A (geoTopology D.toKummerPresentation) (U : Set A)) : U = ⊤ := by
  let _ := geoTopology D.toKummerPresentation
  have _ := geo_topological_group D
  have _ := geo_compact D
  have _ : DiscreteTopology (A ⧸ U) := QuotientAddGroup.discreteTopology hU
  have _ : Finite (A ⧸ U) := finite_of_compact_of_discrete
  have _ : U.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := geo_power_surjective D (AddSubgroup.index_pos (H := U)) x
  exact U.nsmul_index_mem y

theorem geo_connected :
    let _ := geoTopology D.toKummerPresentation
    ConnectedSpace A := by
  let _ := geoTopology D.toKummerPresentation
  have _ := geo_topological_group D
  obtain ⟨a,_,_⟩ := geo_ambient_atlas D
  let _ := a
  have _ := ChartedSpace.locallyConnectedSpace (geoLie D.toKummerPresentation) A
  have h := geo_open_subgroup D (AddSubgroup.connectedComponentOfZero A) isOpen_connectedComponent
  apply connectedSpace_iff_connectedComponent.mpr
  refine ⟨0,?_⟩
  change (AddSubgroup.connectedComponentOfZero A : Set A) = univ
  rw [h,AddSubgroup.coe_top]

theorem geo_surjective_of_nhds {V : Type*} [AddGroup V] (f : V →+ A)
    (hf : range f ∈ @nhds A (geoTopology D.toKummerPresentation) 0) :
    Function.Surjective f := by
  let _ := geoTopology D.toKummerPresentation
  have _ := geo_topological_group D
  have h := geo_open_subgroup D f.range (f.range.isOpen_of_mem_nhds hf)
  exact AddMonoidHom.range_eq_top.mp h

end
end Bogomolov
