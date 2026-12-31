import Bogomolov.GeoTanExtendPoint
import Bogomolov.GeoTanDescendGraph

/-! Extension of a closed endomorphism graph and compatibility with
its descent from holomorphic uniformization. -/
namespace Bogomolov
open Set Filter Module MvPolynomial
noncomputable section
variable {I A F L Y : Type*} [Field F] [Field L] {l : Ultrafilter Y}
    {σ : F →+* L} (B : GeoExtension σ l) [AddCommGroup A]

def geoGermEnd (l : Ultrafilter Y) (u : A →+ A) : GeoGerm l A →+ GeoGerm l A where
  toFun := Germ.map u
  map_zero' := congrArg (fun x => Germ.const (l := (l : Filter Y)) x) (map_zero u)
  map_add' x y := by
    induction x,y using Germ.inductionOn₂ with
    | _ x y =>
      apply Germ.coe_eq.mpr
      exact Eventually.of_forall (fun _ => map_add u _ _)

variable [Finite I] {P : A → I → F} (H : KummerPresentation P)

structure GeoAlgebraicEnd (P : A → I → F) extends A →+ A where
  closed : @IsClosed _ (zariski (segreSquare P)) toAddMonoidHom.graph
  integral : @IsIrreducible _ (zariski (segreSquare P)) toAddMonoidHom.graph

variable [IsAlgClosed L] (u : GeoAlgebraicEnd P)

def GeoExtension.extendEnd : B.points H →+ B.points H where
  toFun x := ⟨geoGermEnd l u.toAddMonoidHom x.val,B.map_over H u.closed x⟩
  map_zero' := Subtype.ext (map_zero (geoGermEnd l u.toAddMonoidHom))
  map_add' x y := Subtype.ext (map_add (geoGermEnd l u.toAddMonoidHom) x.val y.val)

theorem GeoExtension.extendEnd_embed (x : A) :
    B.extendEnd H u (B.embed H x) = B.embed H (u.toAddMonoidHom x) := rfl

theorem GeoExtension.extendEnd_graph :
    ((B.extendEnd H u).graph : Set _) = B.relation H u.toAddMonoidHom.graph := by
  ext ⟨x,y⟩
  rw [B.relation_graph H u.closed,SetLike.mem_coe,AddMonoidHom.mem_graph]
  exact Subtype.ext_iff

def GeoExtension.endomorphism : GeoAlgebraicEnd (B.coords H) where
  toAddMonoidHom := B.extendEnd H u
  closed := by
    let _ := zariski (segreSquare (B.coords H))
    rw [B.extendEnd_graph H u]
    exact isClosed_closure
  integral := by
    rw [B.extendEnd_graph H u]
    exact B.relation_integral _ u.integral

end
noncomputable section
variable {I A F Y : Type*} [Field F] {l : Ultrafilter Y} {σ : F →+* ℂ}
    (B : GeoExtension σ l) [AddCommGroup A] [Fintype I] [DecidableEq I]
    {P : A → I → F} (D : PolarizedModel P)

theorem GeoExtension.holomorphic_end (u : B.points D.toKummerPresentation →+
    B.points D.toKummerPresentation)
    (hu : ∀ z, GeoHolomorphic (B.coords D.toKummerPresentation)
      (u ∘ geoExp (B.polarized D)) z) :
    ∃ v : GeoAlgebraicEnd P, B.extendEnd D.toKummerPresentation v = u := by
  obtain ⟨w,_,hw,hi,he⟩ := B.descend_end D u hu
  let v : GeoAlgebraicEnd P := ⟨w,hw,hi⟩
  refine ⟨v,?_⟩
  have h := (B.extendEnd_graph D.toKummerPresentation v).trans he
  apply AddMonoidHom.ext
  intro x
  exact AddMonoidHom.mem_graph.mp (show (x,u x) ∈ (B.extendEnd D.toKummerPresentation v).graph
    from (show (x,u x) ∈ ((B.extendEnd D.toKummerPresentation v).graph : Set _) by
      rw [h]; exact AddMonoidHom.mem_graph.mpr rfl))

theorem geo_linear_holomorphic {X : Type*} [AddCommGroup X] {R : X → I → ℂ}
    (M : PolarizedModel R) {u : X →+ X} {L : Module.End ℂ (geoLie M.toKummerPresentation)}
    (h : ∀ z, u (geoExp M z) = geoExp M (L z)) (z) : GeoHolomorphic R (u ∘ geoExp M) z := by
  rw [show u ∘ geoExp M = geoExp M ∘ L from funext h]
  exact (geoExp_holomorphic M (L z)).comp ((LinearMap.toContinuousLinearMap L).analyticAt _)

theorem GeoExtension.periodic_end
    (L : Module.End ℂ (geoLie (B.kummer D.toKummerPresentation)))
    (hL : ∀ z ∈ (geoExp (B.polarized D)).ker, L z ∈ (geoExp (B.polarized D)).ker) :
    ∃ v : GeoAlgebraicEnd P, ∀ z,
      B.extendEnd D.toKummerPresentation v (geoExp (B.polarized D) z) =
        geoExp (B.polarized D) (L z) := by
  obtain ⟨u,hu,_⟩ := geo_linear_torus_graph (B.polarized D) L hL
  obtain ⟨v,hv⟩ := B.holomorphic_end D u (geo_linear_holomorphic (B.polarized D) (L := L) hu)
  refine ⟨v,?_⟩
  rw [hv]
  exact hu

end
end Bogomolov