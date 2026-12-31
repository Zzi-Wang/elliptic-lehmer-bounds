import Bogomolov.GeoTanTorsion

/-! The torsion points over a complex embedding already belong to
the original algebraically closed coefficient field. A holomorphic
homomorphism therefore has a dense set of graph points over that
field, with no countability assumption on the coefficients. -/
namespace Bogomolov
open Set Filter Module Topology
noncomputable section
variable {I A F L Y : Type*} [Field F] [Field L] {l : Ultrafilter Y}

theorem geo_germ_finite {x : GeoGerm l A} {T : Set A} (ht : T.Finite)
    (hx : Germ.LiftPred (· ∈ T) x) : ∃ a : A, x = Germ.const a := by
  induction x using Germ.inductionOn with
  | _ f =>
    rw [Germ.liftPred_coe] at hx
    by_contra hn
    have hv : ∀ᶠ y in (l : Filter Y), ∀ a ∈ T, f y ≠ a := by
      refine (eventually_all_finite ht).mpr (fun a _ => ?_)
      exact not_frequently.mp fun hh => hn ⟨a,Germ.coe_eq.mpr (Ultrafilter.frequently_iff_eventually.mp hh)⟩
    obtain ⟨y,hy,h⟩ := (hv.and hx).exists
    exact hy _ h rfl

variable {σ : F →+* L} (B : GeoExtension σ l)
    [AddCommGroup A] [Finite I] {P : A → I → F} (H : KummerPresentation P)

theorem GeoExtension.embed_injective : Function.Injective (B.embed H) := by
  intro x y h
  exact Germ.const_inj.mp (congrArg Subtype.val h)

def GeoExtension.embedPair (x : A × A) := (B.embed H x.1,B.embed H x.2)

theorem GeoExtension.embedPair_injective : Function.Injective (B.embedPair H) := by
  intro x y h
  exact Prod.ext (B.embed_injective H (congrArg Prod.fst h)) (B.embed_injective H (congrArg Prod.snd h))

end
noncomputable section
variable {I A F Y : Type*} [Field F] {l : Ultrafilter Y} {σ : F →+* ℂ} (B : GeoExtension σ l)
    [AddCommGroup A] [Fintype I] [DecidableEq I] {P : A → I → F} (D : PolarizedModel P)

theorem GeoExtension.torsion_lifts {x : B.points D.toKummerPresentation}
    (hx : x ∈ geoTorsion (B.points D.toKummerPresentation)) :
    ∃ a : A, B.embed D.toKummerPresentation a = x := by
  obtain ⟨n,hn,he⟩ := hx
  let H := D.toKummerPresentation
  let T := {z : A | n • z = 0}
  have hT : T.Finite := Set.Finite.of_injOn (f := B.embed H)
    (fun a ha => by change n • B.embed H a = 0; rw [← map_nsmul,show n • a = 0 from ha,map_zero])
    (B.embed_injective H).injOn (geo_torsion_finite (B.polarized D) hn)
  have h : n • x.val = 0 := congrArg Subtype.val he
  have h' : Germ.LiftPred (· ∈ T) x.val := by
    generalize x.val = v at h ⊢
    induction v using Germ.inductionOn with
    | _ f => exact Germ.liftPred_coe.mpr (Germ.coe_eq.mp h)
  obtain ⟨a,ha⟩ := geo_germ_finite hT h'
  exact ⟨a,Subtype.ext ha.symm⟩

theorem GeoExtension.graph_torsion_closure (u : B.points D.toKummerPresentation →+
    B.points D.toKummerPresentation)
    (hu : ∀ z, GeoHolomorphic (B.coords D.toKummerPresentation)
      (u ∘ geoExp (B.polarized D)) z) :
    let H := D.toKummerPresentation
    let _ := zariski (segreSquare (B.coords H))
    closure (B.embedPair H '' (B.embedPair H ⁻¹' (u.graph : Set _))) = (u.graph : Set _) := by
  let H := D.toKummerPresentation
  let _ := zariski (segreSquare (B.coords H))
  let M := B.polarized D
  let G := fun z => (geoExp M z,u (geoExp M z))
  have hc : Continuous G := geo_holomorphic_zariski fun z => (geoExp_holomorphic M z).pair (hu z)
  refine le_antisymm (closure_minimal (image_preimage_subset _ _) (geo_holomorphic_graph M u hu)) ?_
  intro p hp
  obtain ⟨z,hz⟩ := geoExp_surjective M p.1
  have he : G z = p := Prod.ext hz ((congrArg u hz).trans (AddMonoidHom.mem_graph.mp hp))
  have hsub : G '' (geoExp M ⁻¹' geoTorsion _) ⊆ B.embedPair H '' (B.embedPair H ⁻¹' (u.graph : Set _)) := by
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨x,hx⟩ := B.torsion_lifts D hw
    have h' : u (geoExp M w) ∈ geoTorsion _ := by
      obtain ⟨n,hn,hn'⟩ := hw
      exact ⟨n,hn,by rw [← map_nsmul,hn',map_zero]⟩
    obtain ⟨y,hy⟩ := B.torsion_lifts D h'
    have he' : B.embedPair H (x,y) = G w := Prod.ext hx hy
    exact ⟨_,show B.embedPair H (x,y) ∈ u.graph from
      he'.symm ▸ (show G w ∈ u.graph from AddMonoidHom.mem_graph.mpr rfl),he'⟩
  exact closure_mono hsub (image_closure_subset_closure_image hc
    ⟨z,geo_torsion_lifts_dense M z,he⟩)

end
end Bogomolov