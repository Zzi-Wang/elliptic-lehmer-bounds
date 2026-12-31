import Bogomolov.GeoTanLattice
import Bogomolov.GeoTanComplexExp

/-! Uniformization of the actual complex points of the given
projective group. The covering is holomorphic and has identity
differential in invariant coordinates. Its period lattice is obtained
from the covering, including the case of dimension zero. -/
namespace Bogomolov
open Set Filter Topology Module
noncomputable section

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P)

def geoExp : geoLie D.toKummerPresentation →+ A :=
  Classical.choose (geo_covering_exists D)

theorem geoExp_continuous :
    let _ := geoTopology D.toKummerPresentation
    Continuous (geoExp D) := (geo_covering_exists D).choose_spec.1

theorem geoExp_open :
    let _ := geoTopology D.toKummerPresentation
    IsOpenMap (geoExp D) := (geo_covering_exists D).choose_spec.2.1

theorem geoExp_surjective : Function.Surjective (geoExp D) :=
  (geo_covering_exists D).choose_spec.2.2.1

theorem geoExp_discrete : DiscreteTopology (geoExp D).ker :=
  (geo_covering_exists D).choose_spec.2.2.2.1

theorem geoExp_covering :
    let _ := geoTopology D.toKummerPresentation
    IsCoveringMap (geoExp D) := (geo_covering_exists D).choose_spec.2.2.2.2.1

theorem geoExp_strict :
    let _ := geoTopology D.toKummerPresentation
    HasStrictFDerivAt ((geoAddChart D).c ∘ geoExp D) (ContinuousLinearMap.id ℝ _) 0 :=
  (geo_covering_exists D).choose_spec.2.2.2.2.2

theorem geoExp_lattice :
    ∃ b : Basis (Fin (2 * ambientDim P)) ℝ (geoLie D.toKummerPresentation),
      (geoExp D).ker = (Submodule.span ℤ (range b)).toAddSubgroup := by
  let _ := geoTopology D.toKummerPresentation
  have _ := geo_compact D
  exact geo_period_basis (geoExp D)
    ((geoExp_open D).isQuotientMap (geoExp_continuous D) (geoExp_surjective D))
    (geoExp_discrete D) (geoLie_real_rank D)

theorem geoAddChart_complex (C : GeoChart D.toKummerPresentation univ 0) :
    let _ := geoTopology D.toKummerPresentation
    AnalyticAt ℂ (geoAddChartOf D C).sumLaw 0 := by
  obtain ⟨hf,hg⟩ := geo_holomorphic_two C.point_holomorphic
  exact C.vector_holomorphic (hf.add D.toKummerPresentation hg)
    (by change P (C.pointMap 0 + C.pointMap 0) (D.entry 0) ≠ 0
        rw [C.point_center D,add_zero]
        exact D.entry_ne _)

theorem geoExp_derivative :
    HasFDerivAt ((geoAmbientChart D 0).vectorMap ∘ geoExp D)
      (ContinuousLinearMap.id ℂ (geoLie D.toKummerPresentation)) 0 :=
  by
    let _ := geoTopology D.toKummerPresentation
    exact (geoAddChart D).complex_derivative (geoExp_strict D)

theorem geoExp_analytic :
    AnalyticAt ℂ ((geoAmbientChart D 0).vectorMap ∘ geoExp D) 0 := by
  let _ := geoTopology D.toKummerPresentation
  exact (geoAddChart D).exp_analytic (geoAddChart_complex D (geoAmbientChart D 0))
    (geoExp_continuous D) (geoExp_strict D)

theorem geoExp_holomorphic_zero : GeoHolomorphic P (geoExp D) 0 := by
  let _ := geoTopology D.toKummerPresentation
  let C := geoAmbientChart D 0
  have h : GeoHolomorphic P C.pointMap ((C.vectorMap ∘ geoExp D) 0) := by
    rw [Function.comp_apply,map_zero,C.vector_center]
    exact C.point_holomorphic
  refine (h.comp (geoExp_analytic D)).congr ?_
  have ht : Tendsto (geoExp D) (𝓝 0) (𝓝 0) := by
    simpa using ((geoExp_continuous D).continuousAt (x := 0)).tendsto
  exact (ht.eventually (C.point_vector D)).mono fun _ hv => hv (mem_univ _)

theorem geoExp_holomorphic (x : geoLie D.toKummerPresentation) :
    GeoHolomorphic P (geoExp D) x := by
  let h := fun y => y-x
  have hf : GeoHolomorphic P (geoExp D) (h x) := by
    rw [show h x = 0 from sub_self _]
    exact geoExp_holomorphic_zero D
  have ha : AnalyticAt ℂ h x := analyticAt_id.sub analyticAt_const
  have hh := (hf.comp ha).add D.toKummerPresentation (geo_holomorphic_const P (geoExp D x) x)
  refine hh.congr (Eventually.of_forall fun y => ?_)
  change geoExp D (y-x) + geoExp D x = _
  rw [map_sub,sub_add_cancel]

end
end Bogomolov
