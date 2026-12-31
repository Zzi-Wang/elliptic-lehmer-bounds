import Bogomolov.GeoTanPairChange

/-! Descent of a holomorphic endomorphism to the original projective
model. Density of torsion in its graph gives the equations, and
specializing a graph fibre makes the descended map total. -/
namespace Bogomolov
open Set Filter Module MvPolynomial
noncomputable section
variable {I A F L Y : Type*} [Field F] [Field L] {l : Ultrafilter Y}
    {σ : F →+* L} (B : GeoExtension σ l) [AddCommGroup A] [Finite I]
    {P : A → I → F} (H : KummerPresentation P)

theorem GeoExtension.embedPair_nonzero {f : MvPolynomial (I × I) F} {n : ℕ}
    (hf : f.IsHomogeneous n) (x : A × A) :
    eval (segreSquare (B.coords H) (B.embedPair H x)) (MvPolynomial.map σ f) ≠ 0 ↔
      eval (segreSquare P x) f ≠ 0 := by
  obtain ⟨c,hc,he⟩ := B.embedPair_coords H x
  rw [he,(hf.map _).eval_smul,mul_ne_zero_iff,and_iff_right (pow_ne_zero _ hc),
    ← eval₂_eq_eval_map,← eval₂_comp, map_ne_zero_iff σ σ.injective]

theorem GeoExtension.relation_reflect_integral {T : Set (A × A)}
    (hi : @IsIrreducible _ (zariski (segreSquare (B.coords H))) (B.relation H T)) :
    @IsIrreducible _ (zariski (segreSquare P)) T := by
  let _ := zariski (segreSquare P)
  let _ := zariski (segreSquare (B.coords H))
  obtain ⟨z,hz⟩ := hi.1
  obtain ⟨_,_,x,hx,_⟩ := mem_closure_iff.mp hz univ isOpen_univ (mem_univ _)
  refine ⟨⟨x,hx⟩,?_⟩
  rintro U V hU hV ⟨a,ha,hua⟩ ⟨b,hb,hvb⟩
  obtain ⟨_,f,hf,hfa,hf'⟩ := hU _ hua
  obtain ⟨_,g,hg,hgb,hg'⟩ := hV _ hvb
  have h₁ := basic_open (segreSquare (B.coords H)) (hf.map σ)
  have h₂ := basic_open (segreSquare (B.coords H)) (hg.map σ)
  obtain ⟨w,hw,hw'⟩ := hi.2 _ _ h₁ h₂
    ⟨_,subset_closure (mem_image_of_mem _ ha),(B.embedPair_nonzero H hf a).mpr hfa⟩
    ⟨_,subset_closure (mem_image_of_mem _ hb),(B.embedPair_nonzero H hg b).mpr hgb⟩
  obtain ⟨_,⟨h₃,h₄⟩,y,hy,rfl⟩ := mem_closure_iff.mp hw _ (h₁.inter h₂) hw'
  exact ⟨y,hy,hf' _ ((B.embedPair_nonzero H hf y).mp h₃),
    hg' _ ((B.embedPair_nonzero H hg y).mp h₄)⟩

theorem GeoExtension.specialize_graph {u : B.points H →+ B.points H}
    (hc : @IsClosed _ (zariski (segreSquare (B.coords H))) u.graph)
    (he : B.relation H (B.embedPair H ⁻¹' (u.graph : Set _)) = (u.graph : Set _)) :
    ∃ v : A →+ A, (∀ x, u (B.embed H x) = B.embed H (v x)) ∧
      @IsClosed _ (zariski (segreSquare P)) v.graph ∧ B.relation H v.graph = (u.graph : Set _) := by
  let _ := zariski (segreSquare P)
  let _ := zariski (segreSquare (B.coords H))
  let T := B.embedPair H ⁻¹' (u.graph : Set _)
  have hT : IsClosed T := hc.preimage (B.embedPair_continuous H)
  have h (x) : ∃ y, u (B.embed H x) = B.embed H y := by
    let z := (B.embed H x,u (B.embed H x))
    have hm : z ∈ B.relation H T := he.symm ▸ (show z ∈ u.graph from AddMonoidHom.mem_graph.mpr rfl)
    have hg : Germ.LiftPred (· ∈ T) (Germ.map₂ Prod.mk (Germ.const x) z.2.val) :=
      (B.relation_iff H hT z).mp hm
    generalize z.2.val = w at hg
    induction w using Germ.inductionOn with
    | _ f =>
      obtain ⟨i,hi⟩ := Germ.liftPred_coe.mp hg |>.exists
      exact ⟨f i,AddMonoidHom.mem_graph.mp hi⟩
  choose v hv using h
  let g : A →+ A := {
    toFun := v
    map_zero' := B.embed_injective H (by rw [← hv,map_zero,map_zero])
    map_add' := fun x y => B.embed_injective H (by rw [← hv,map_add,map_add,map_add,← hv,← hv]) }
  have hG : (g.graph : Set _) = T := by
    ext ⟨x,y⟩
    change (v x = y) ↔ u (B.embed H x) = B.embed H y
    rw [hv,(B.embed_injective H).eq_iff]
  exact ⟨g,hv,hG.symm ▸ hT,by rw [hG]; exact he⟩

end
noncomputable section
variable {I A F Y : Type*} [Field F] {l : Ultrafilter Y} {σ : F →+* ℂ}
    (B : GeoExtension σ l) [AddCommGroup A] [Fintype I] [DecidableEq I]
    {P : A → I → F} (D : PolarizedModel P)

theorem GeoExtension.descend_end (u : B.points D.toKummerPresentation →+
    B.points D.toKummerPresentation)
    (hu : ∀ z, GeoHolomorphic (B.coords D.toKummerPresentation)
      (u ∘ geoExp (B.polarized D)) z) :
    ∃ v : A →+ A,
      (∀ x, u (B.embed D.toKummerPresentation x) = B.embed D.toKummerPresentation (v x)) ∧
      @IsClosed _ (zariski (segreSquare P)) v.graph ∧
      @IsIrreducible _ (zariski (segreSquare P)) v.graph ∧
      B.relation D.toKummerPresentation v.graph = (u.graph : Set _) := by
  let H := D.toKummerPresentation
  let M := B.polarized D
  have hc := geo_holomorphic_graph M u hu
  obtain ⟨v,hv,hc',he⟩ := B.specialize_graph H hc (B.graph_torsion_closure D u hu)
  refine ⟨v,hv,hc',B.relation_reflect_integral H ?_,he⟩
  let G := fun z => (geoExp M z,u (geoExp M z))
  have hG (z) : GeoHolomorphic (segreSquare (B.coords H)) G z :=
    (geoExp_holomorphic M z).pair (hu z)
  have hr : (u.graph : Set _) = range G := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨z,rfl⟩ := geoExp_surjective M x
      exact ⟨z,Prod.ext rfl (AddMonoidHom.mem_graph.mp h)⟩
    · rintro ⟨z,hz⟩
      rw [← hz]
      exact AddMonoidHom.mem_graph.mpr rfl
  rw [he,hr]
  exact geo_holomorphic_irreducible hG

end
end Bogomolov