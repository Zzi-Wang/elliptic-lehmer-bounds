import Bogomolov.GeoTanGermLocus
import Bogomolov.GeoTanTorsionDescent

/-! Extension of homogeneous relations in two projective points via
the Segre square. In particular the extension of the graph of a map
can be read directly on its coordinate germs. -/
namespace Bogomolov
open Set Filter Module MvPolynomial
noncomputable section
variable {I A F L Y : Type*} [Field F] [Field L] {l : Ultrafilter Y}
    {σ : F →+* L} (B : GeoExtension σ l) [AddCommGroup A] [Finite I]
    {P : A → I → F} (H : KummerPresentation P)

def GeoExtension.relation (T : Set (A × A)) :=
  @closure _ (zariski (segreSquare (B.coords H))) (B.embedPair H '' T)

theorem GeoExtension.embedPair_coords (x : A × A) :
    ∃ c : L, c ≠ 0 ∧ segreSquare (B.coords H) (B.embedPair H x) =
      c • (σ ∘ segreSquare P x) := by
  obtain ⟨a,ha,ha'⟩ := B.coords_embed H x.1
  obtain ⟨b,hb,hb'⟩ := B.coords_embed H x.2
  refine ⟨a*b,mul_ne_zero ha hb,?_⟩
  funext i
  simp only [segreSquare,GeoExtension.embedPair,segre,ha',hb',Pi.smul_apply,smul_eq_mul,
    Function.comp_apply,map_mul]
  ring

theorem GeoExtension.pair_over (x : B.points H × B.points H) :
    ∃ c : GeoGerm l F, c ≠ 0 ∧ B.lift ∘ segreSquare (B.coords H) x =
      c • geoPoint (segreSquare P) (Germ.map₂ Prod.mk x.1.val x.2.val) := by
  obtain ⟨a,ha,ha'⟩ := B.coords_over H x.1
  obtain ⟨b,hb,hb'⟩ := B.coords_over H x.2
  refine ⟨a*b,mul_ne_zero ha hb,?_⟩
  funext ⟨i,j⟩
  have h (y z : GeoGerm l A) :
      geoPoint (segreSquare P) (Germ.map₂ Prod.mk y z) (i,j) =
        geoPoint P y i * geoPoint P z j := by
    induction y,z using Germ.inductionOn₂
    rfl
  have hu : B.lift (B.coords H x.1 i) = a * geoPoint P x.1.val i := congrFun ha' i
  have hv : B.lift (B.coords H x.2 j) = b * geoPoint P x.2.val j := congrFun hb' j
  simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,h,segreSquare,segre,map_mul,hu,hv]
  ring

theorem GeoExtension.embedPair_continuous :
    @Continuous _ _ (zariski (segreSquare P))
      (zariski (segreSquare (B.coords H))) (B.embedPair H) := by
  let _ := σ.toAlgebra
  exact @Continuous.comp _ _ _ (zariski (segreSquare P))
    (zariski (fun x => σ ∘ segreSquare P x))
    (zariski (segreSquare (B.coords H))) id (B.embedPair H)
    (geo_reparam_continuous (B.embedPair_coords H))
    (geo_scalar_continuous (L := L) (segreSquare P))

theorem GeoExtension.relation_iff {T : Set (A × A)}
    (hT : @IsClosed _ (zariski (segreSquare P)) T) (z : B.points H × B.points H) :
    z ∈ B.relation H T ↔ Germ.LiftPred (· ∈ T) (Germ.map₂ Prod.mk z.1.val z.2.val) :=
  B.germ_closure (B.embedPair_coords H) z _ (B.pair_over H z) hT

theorem GeoExtension.relation_preimage {T : Set (A × A)}
    (hT : @IsClosed _ (zariski (segreSquare P)) T) :
    B.embedPair H ⁻¹' B.relation H T = T := by
  ext z
  rw [mem_preimage,B.relation_iff H hT]
  exact Germ.liftPred_const_iff

theorem GeoExtension.relation_graph {u : A →+ A}
    (hu : @IsClosed _ (zariski (segreSquare P)) u.graph) (x y : B.points H) :
    (x,y) ∈ B.relation H u.graph ↔ Germ.map u x.val = y.val := by
  rw [B.relation_iff H hu]
  have h (v w : GeoGerm l A) :
      Germ.LiftPred (· ∈ u.graph) (Germ.map₂ Prod.mk v w) ↔ Germ.map u v = w := by
    induction v,w using Germ.inductionOn₂
    exact Germ.liftPred_coe.trans Germ.coe_eq.symm
  exact h _ _

theorem GeoExtension.relation_integral {T : Set (A × A)}
    (hi : @IsIrreducible _ (zariski (segreSquare P)) T) :
    @IsIrreducible _ (zariski (segreSquare (B.coords H))) (B.relation H T) := by
  let _ := zariski (segreSquare P)
  let _ := zariski (segreSquare (B.coords H))
  exact (hi.image _ (B.embedPair_continuous H).continuousOn).closure

end
end Bogomolov