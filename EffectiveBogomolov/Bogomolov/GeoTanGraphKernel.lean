import Bogomolov.GeoTanClosedGroup
import Bogomolov.GeoTanProjectionDimension

/-! If the closure of an irreducible graph of an endomorphism has
dimension no larger than its source, then its vertical kernel is
finite. Divisibility of the closure eliminates this kernel. -/
namespace Bogomolov
open Set Module MvPolynomial
noncomputable section
variable {I F A : Type*} [Field F] [IsAlgClosed F] [AddCommGroup A] [Fintype I]
    {P : A → I → F} (D : PolarizedModel P) (u : A →+ A)

include D in
theorem geo_vertical_finite (Y : AddSubgroup (A × A)) (h : u.graph ≤ Y)
    (hc : @IsClosed _ (zariski (segreSquare P)) Y)
    (hi : @IsIrreducible _ (zariski (segreSquare P)) Y)
    (hd : dimension (segreSquare P) Y ≤ ambientDim P) :
    Finite (Y.comap (AddMonoidHom.inr A A)) := by
  let _ := zariski P
  let _ := zariski (segreSquare P)
  let T := Y.comap (AddMonoidHom.inr A A)
  obtain ⟨i,h0⟩ := Function.ne_iff.mp (D.nonzero 0)
  change P 0 i ≠ 0 at h0
  let H := {x : A | P x i = 0}
  have hh : IsClosed H := by
    apply isOpen_compl_iff.mp
    simpa only [H,compl_ofPred,eval_X] using basic_open P (isHomogeneous_X F i)
  let U := (Y : Set (A × A)) ∩ Prod.snd ⁻¹' H
  have hc' : IsClosed U := hc.inter (hh.preimage (segre_snd D.nonzero))
  have hsub : U ⊂ (Y : Set (A × A)) :=
    ⟨inter_subset_left,fun h' => h0 (h' Y.zero_mem).2⟩
  by_contra hn
  have hp (x) : ∃ y, (x,y) ∈ U := by
    by_contra hy
    let S := {y | (x,y) ∈ Y}
    have hS : IsClosed S := hc.preimage (segre_slice_first P x)
    have hf := geo_chart_finite D hS (i := i) (fun y hy' h' => hy ⟨y,hy',h'⟩)
    have hm : MapsTo (fun y => u x+y) (T : Set A) S := by
      intro y hyt
      have h₁ : (x,u x) ∈ Y := h (AddMonoidHom.mem_graph.mpr rfl)
      have h₂ : ((0:A),y) ∈ Y := hyt
      simpa only [S,Set.mem_ofPred_eq,Prod.mk_add_mk,add_zero] using Y.add_mem h₁ h₂
    exact hn (Set.Finite.of_injOn hm (Equiv.addLeft (u x)).injective.injOn hf).to_subtype
  have hle := geo_projection_dimension D hp
  have hne : U.Nonempty := by obtain ⟨y,hy⟩ := hp 0; exact ⟨_,hy⟩
  exact (dimension_strict _ (geo_segre_nonzero D.nonzero) hne hc' hi hsub).not_ge (hd.trans hle)

variable [CharZero F]

include D in
theorem geo_graph_closed_of_dimension
    (hi : @IsIrreducible _ (zariski (segreSquare P)) u.graph)
    (hd : dimension (segreSquare P)
      (@closure _ (zariski (segreSquare P)) (u.graph : Set (A × A))) ≤ ambientDim P) :
    @IsClosed _ (zariski (segreSquare P)) u.graph := by
  let _ := zariski (segreSquare P)
  let Y := geoZarGroup (geoSegreModel D) u.graph
  have h : u.graph ≤ Y := subset_closure
  let T := Y.comap (AddMonoidHom.inr A A)
  have _ : Finite T := geo_vertical_finite D u Y h isClosed_closure hi.closure hd
  apply isClosed_of_closure_subset
  intro z hz
  obtain ⟨p,hp,rfl⟩ := geoZarGroup_power (geoSegreModel D) u.graph hi
    (Nat.card_pos (α := T)) z hz
  have h₁ : (p.1,u p.1) ∈ Y := h (AddMonoidHom.mem_graph.mpr rfl)
  have hm : p.2 - u p.1 ∈ T := by
    show ((0:A),p.2-u p.1) ∈ Y
    have hv := Y.sub_mem hp h₁
    rwa [show p - (p.1,u p.1) = (0,p.2-u p.1) by ext <;> simp] at hv
  have he : Nat.card T • (p.2-u p.1) = 0 :=
    congrArg (fun y : T => y.val) (card_nsmul_eq_zero' (x := (⟨_,hm⟩ : T)))
  apply AddMonoidHom.mem_graph.mpr
  rw [Prod.smul_fst,Prod.smul_snd,map_nsmul]
  exact (sub_eq_zero.mp ((smul_sub _ _ _).symm.trans he)).symm

end
end Bogomolov