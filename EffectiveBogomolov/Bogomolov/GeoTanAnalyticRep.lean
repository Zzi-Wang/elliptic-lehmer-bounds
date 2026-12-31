import Bogomolov.GeoTanExtendEnd
import Bogomolov.GeoTanLinearLift

/-! Analytic representation of algebraic endomorphisms. The two
projections of the graph induce linear maps on the universal covers.
The first is injective by discreteness of periods and onto by the
Hilbert dimension inequality for a dominant projection. -/
namespace Bogomolov
open Set Module Filter Topology
noncomputable section
variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P)

theorem geoExp_no_line {v : geoLie D.toKummerPresentation}
    (h : ∀ t : ℂ, geoExp D (t • v) = 0) : v = 0 := by
  have ht : Tendsto (fun t : ℂ => t • v) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_smul] using
      ((show Continuous (fun t : ℂ => t • v) by fun_prop).continuousWithinAt
        (x := (0:ℂ)) (s := {0}ᶜ)).tendsto
  obtain ⟨t,ht',he⟩ := (eventually_mem_nhdsWithin.and (ht.eventually (geoLog_exp D))).exists
  rw [h,geoLog_zero] at he
  exact (smul_eq_zero.mp he.symm).resolve_left (mem_compl_singleton_iff.mp ht')

omit [DecidableEq I] [Fintype I] [AddCommGroup A] in
theorem geo_sub_dimension {T : Set A} :
    ambientDim (fun x : T => P x) = dimension P T := by
  have h (x : T) : ∃ c : ℂ, c ≠ 0 ∧ P (Subtype.val x) = c • P x :=
    ⟨1,one_ne_zero,(one_smul _ _).symm⟩
  rw [ambientDim,dimension,dimension,← geo_reparam_locus (p := Subtype.val) (Q := P)
    (P := fun x : T => P x) h,image_univ,Subtype.range_coe]

variable (u : GeoAlgebraicEnd P)

theorem geo_end_linear :
    ∃ L : Module.End ℂ (geoLie D.toKummerPresentation), ∀ z,
      geoExp D (L z) = u.toAddMonoidHom (geoExp D z) := by
  let U := u.toAddMonoidHom
  let M := geoSubgroupModel (geoSegreModel D) U.graph u.closed u.integral
  let h := U.graph.subtype.comp (geoExp M)
  let f := (AddMonoidHom.fst A A).comp h
  let g := (AddMonoidHom.snd A A).comp h
  have he (z) : U (f z) = g z := AddMonoidHom.mem_graph.mp (geoExp M z).prop
  have hh : GeoHolomorphic (segreSquare P) (fun z => (f z,g z)) 0 :=
    geoExp_holomorphic_zero M
  obtain ⟨hf,hg⟩ := GeoHolomorphic.split D.toKummerPresentation hh
  let L := geoExpLift D f
  let N := geoExpLift D g
  have hL : Function.Injective L := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply geoExp_no_line M
    intro t
    have hf' : f (t • (x-y)) = 0 := by
      rw [← geoExpLift_spec D f hf,map_smul,map_sub,show geoExpLift D f x = _ from hxy,
        sub_self,smul_zero,map_zero]
    have hg' := (he (t • (x-y))).symm.trans ((congrArg U hf').trans (map_zero _))
    exact Subtype.ext (Prod.ext hf' hg')
  have hd : finrank ℂ (geoLie D.toKummerPresentation) ≤ finrank ℂ (geoLie M.toKummerPresentation) := by
    rw [geoLie_rank,geoLie_rank]
    refine le_trans ?_ (geo_sub_dimension (P := segreSquare P) (T := U.graph)).ge
    exact geo_projection_dimension D (fun x => ⟨U x,AddMonoidHom.mem_graph.mpr rfl⟩)
  have ha := LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L)
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hL) hd)
  let e := LinearEquiv.ofBijective L ⟨hL,ha.mp hL⟩
  refine ⟨N.comp e.symm.toLinearMap,fun z => ?_⟩
  obtain ⟨w,rfl⟩ := e.surjective z
  rw [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,e.symm_apply_apply]
  exact (geoExpLift_spec D g hg w).trans ((he w).symm.trans
    (congrArg U (geoExpLift_spec D f hf w).symm))

def geoRepEnd : Module.End ℂ (geoLie D.toKummerPresentation) :=
  geoExpLift D (u.toAddMonoidHom.comp (geoExp D))

theorem geoRepEnd_spec (z : geoLie D.toKummerPresentation) :
    geoExp D (geoRepEnd D u z) = u.toAddMonoidHom (geoExp D z) := by
  obtain ⟨L,hL⟩ := geo_end_linear D u
  rw [geoRepEnd,geoExpLift_eq D _ (T := L) hL]
  exact hL z

theorem geoRepEnd_periods (z : geoLie D.toKummerPresentation) (hz : z ∈ (geoExp D).ker) :
    geoRepEnd D u z ∈ (geoExp D).ker := by
  rw [AddMonoidHom.mem_ker,geoRepEnd_spec,AddMonoidHom.mem_ker.mp hz,map_zero]

end
end Bogomolov