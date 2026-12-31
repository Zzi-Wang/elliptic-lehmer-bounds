import Bogomolov.GeoTanAnalyticZariski
import Bogomolov.GeoTanSiegelDimension
import Bogomolov.GeoTanGraphKernel
import Bogomolov.GeoTanArch

/-! Chow's theorem for homomorphisms of the uniformized projective
group. A holomorphic graph has no extra points in its Zariski
closure. In particular a complex-linear period-preserving map gives
an algebraic graph, without an algebraicity hypothesis. -/
namespace Bogomolov
open Set Module Filter Topology
noncomputable section
variable {I A E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : A → I → ℂ}

theorem GeoHolomorphic.pair {f g : E → A} {x : E} (hf : GeoHolomorphic P f x)
    (hg : GeoHolomorphic P g x) :
    GeoHolomorphic (segreSquare P) (fun y => (f y,g y)) x := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,he'⟩ := hg
  refine ⟨fun z k => p z k.1 * q z k.2,analyticAt_pi_iff.mpr (fun k =>
    (geo_analytic_coord hp k.1).mul (geo_analytic_coord hq k.2)),?_⟩
  filter_upwards [he,he'] with z hz hz'
  obtain ⟨b,hb,hb'⟩ := hz
  obtain ⟨c,hc,hc'⟩ := hz'
  refine ⟨b*c,mul_ne_zero hb hc,?_⟩
  funext k
  simp only [hb',hc',Pi.smul_apply,smul_eq_mul,segreSquare,segre]
  ring

variable [AddCommGroup A] [DecidableEq I] (D : PolarizedModel P)

theorem geoExp_compact_cover :
    ∃ K : Set (geoLie D.toKummerPresentation), IsCompact K ∧
      ∀ x, ∃ y ∈ K, geoExp D y = geoExp D x := by
  have _ := FiniteDimensional.proper_real (geoLie D.toKummerPresentation)
  obtain ⟨b,hb⟩ := geoExp_lattice D
  refine ⟨_,(ZSpan.fundamentalDomain_isBounded b).isCompact_closure,fun x => ?_⟩
  obtain ⟨u,hu,_⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b x
  have h : geoExp D u.val = 0 := by
    apply AddMonoidHom.mem_ker.mp
    rw [hb]
    exact u.prop
  refine ⟨u.val+x,subset_closure hu,?_⟩
  rw [map_add,h,zero_add]

theorem geo_holomorphic_graph (u : A →+ A)
    (hu : ∀ z, GeoHolomorphic P (u ∘ geoExp D) z) :
    @IsClosed _ (zariski (segreSquare P)) u.graph := by
  let G := fun z => (geoExp D z,u (geoExp D z))
  have hG (z) : GeoHolomorphic (segreSquare P) G z :=
    (geoExp_holomorphic D z).pair (hu z)
  have hr : (u.graph : Set (A × A)) = range G := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨z,rfl⟩ := geoExp_surjective D x
      exact ⟨z,Prod.ext rfl (AddMonoidHom.mem_graph.mp h)⟩
    · rintro ⟨z,hz⟩
      rw [← hz]
      exact AddMonoidHom.mem_graph.mpr rfl
  obtain ⟨K,hK,h⟩ := geoExp_compact_cover D
  apply geo_graph_closed_of_dimension D u
  · rw [hr]
    exact geo_holomorphic_irreducible hG
  · rw [hr,← geoLie_rank D]
    apply geo_siegel_dimension hG (geo_segre_nonzero D.nonzero) hK
    intro x
    obtain ⟨y,hy,he⟩ := h x
    exact ⟨y,hy,Prod.ext he (congrArg u he)⟩

theorem geo_linear_torus_graph
    (L : Module.End ℂ (geoLie D.toKummerPresentation))
    (hL : ∀ v ∈ (geoExp D).ker, L v ∈ (geoExp D).ker) :
    ∃ u : A →+ A, (∀ v, u (geoExp D v) = geoExp D (L v)) ∧
      @IsClosed _ (zariski (segreSquare P)) u.graph := by
  obtain ⟨r,hr⟩ := (geoExp_surjective D).hasRightInverse
  let f := fun x => geoExp D (L (r x))
  have he (v) : f (geoExp D v) = geoExp D (L v) := by
    apply sub_eq_zero.mp
    unfold f
    rw [← map_sub,← map_sub]
    apply hL
    rw [AddMonoidHom.mem_ker,map_sub,hr _,sub_self]
  have hzero : f 0 = 0 := by simpa only [map_zero] using he 0
  have hadd (x y) : f (x+y) = f x+f y := by
    obtain ⟨a,rfl⟩ := geoExp_surjective D x
    obtain ⟨b,rfl⟩ := geoExp_surjective D y
    rw [← map_add,he,he,he,map_add,map_add]
  let u : A →+ A := ⟨⟨f,hzero⟩,hadd⟩
  refine ⟨u,he,geo_holomorphic_graph D u (fun z => ?_)⟩
  rw [show u ∘ geoExp D = geoExp D ∘ L from funext he]
  exact (geoExp_holomorphic D (L z)).comp ((LinearMap.toContinuousLinearMap L).analyticAt _)

end
end Bogomolov