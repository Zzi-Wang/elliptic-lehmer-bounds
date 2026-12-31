import Bogomolov.AffineAtlas

/-! Affine charts covering a dense regular open subset of each closed
integral subvariety, including the ambient projective group. -/
namespace Bogomolov
open Module Set Topology Filter
noncomputable section
variable {I A : Type*} [Fintype I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P) {S T : Set A}

include D in
theorem regular_affine_atlas {N : ℕ} (e : Fin (N+1) ≃ I)
    (hi : @IsIrreducible A (zariski P) S) (hs : @IsClosed A (zariski P) S)
    (ht : @IsClosed A (zariski P) T) (hlt : T ⊂ S)
    (hr : S \ T ⊆ geoRegular P S) (hp : ∀ x ∈ S \ T, P x (e 0) ≠ 0) :
    Nonempty (AffineAtlas P (S \ T) e (dimension P S)) := by
  classical
  let _ := geoTopology D.toKummerPresentation
  have := geo_second_countable D
  have ht' := geo_closed D.toKummerPresentation ht
  have hne : (S \ T).Nonempty := Set.exists_of_ssubset hlt
  apply atlas_of_local e hne hp
  intro x
  have hx := hr x.prop
  obtain ⟨C⟩ := geo_chart_exists D.toKummerPresentation hi hs hx
  have ho : ∀ᶠ y in 𝓝 (x:A), y ∈ S → y ∈ S \ T := by
    filter_upwards [ht'.isOpen_compl.mem_nhds x.prop.2] with y hy
    exact fun h => ⟨h,hy⟩
  obtain ⟨c,hc,hf,_,hn,hg⟩ := C.homeomorph D hs x.prop (fun _ h => h.1) ho
  have hch : GeoPatch (P ∘ Subtype.val) c :=
    geoPatch_of_lift (D.entry_ne x) C.coord.toContinuousLinearMap hn hf (φ := C.param) hg
  let V := geoTangent D.toKummerPresentation S x.val
  have hv : finrank ℂ V = finrank ℂ (Fin (dimension P S) → ℂ) := by
    rw [finrank_pi,Fintype.card_fin]
    exact geoTangent_regular _ hx
  let L := (LinearEquiv.ofFinrankEq _ _ hv).toContinuousLinearEquiv
  exact ⟨c.trans L.toHomeomorph.toOpenPartialHomeomorph,⟨hc,mem_univ _⟩,hch.linear L⟩

theorem pivot_equiv (i : I) : ∃ n, ∃ e : Fin (n+1) ≃ I, e 0 = i := by
  classical
  have : Nonempty I := ⟨i⟩
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let e := (Fintype.equivFinOfCardEq hn).symm
  exact ⟨n,e.trans (Equiv.swap (e 0) i),Equiv.swap_apply_left _ _⟩

include D in
theorem exists_regular_affine_atlas
    (hi : @IsIrreducible A (zariski P) S) (hs : @IsClosed A (zariski P) S) :
    ∃ (N : ℕ) (e : Fin (N+1) ≃ I) (T : Set A), @IsClosed A (zariski P) T ∧ T ⊂ S ∧
      Nonempty (AffineAtlas P (S \ T) e (dimension P S)) := by
  let _ := zariski P
  have hh := geoRegularOpen_dense D.closed D.nonzero hi hs
  have hne : (geoRegularOpen P S).Nonempty := by
    by_contra hx
    rw [Set.not_nonempty_iff_eq_empty.mp hx,closure_empty] at hh
    exact Set.not_nonempty_empty (hi.1.mono hh)
  obtain ⟨x,hx⟩ := hne
  obtain ⟨i,hi'⟩ := Function.ne_iff.mp (D.nonzero x)
  obtain ⟨N,e,he⟩ := pivot_equiv i
  let V := {y | P y i ≠ 0}
  have ho : IsOpen V := by
    simpa [V] using basic_open P (MvPolynomial.isHomogeneous_X ℂ i)
  let T := S ∩ (closure (S \ geoRegular P S) ∪ Vᶜ)
  have ht : IsClosed T := hs.inter (isClosed_closure.union ho.isClosed_compl)
  have hlt : T ⊂ S :=
    ⟨inter_subset_left,fun h => (h hx.1).2.elim hx.2 (fun h' => h' hi')⟩
  refine ⟨N,e,T,ht,hlt,regular_affine_atlas D e hi hs ht hlt ?_ ?_⟩
  · exact fun y hy => geoRegularOpen_subset P S
      ⟨hy.1,fun h => hy.2 ⟨hy.1,Or.inl h⟩⟩
  · intro y hy
    rw [he]
    exact fun h => hy.2 ⟨hy.1,Or.inr fun h' => h' h⟩

end
end Bogomolov
