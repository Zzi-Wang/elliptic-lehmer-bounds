import Bogomolov.ArithPlaceOrbit

/-! The closure of the product of two point sets in the Segre
embedding is the product of their closures. -/
namespace Bogomolov
open Set NumberField
noncomputable section

variable {A B I F : Type*} [Field F] {Q : B → I → F}

theorem arith_segre_closure (h : ∀ x, Q x ≠ 0) (S T : Set B) :
    @closure _ (zariski (segreSquare Q)) (S ×ˢ T) =
      @closure _ (zariski Q) S ×ˢ @closure _ (zariski Q) T := by
  let Z := zariski (segreSquare Q)
  let R := zariski Q
  let C := @closure _ Z (S ×ˢ T)
  have h₀ : S ×ˢ T ⊆ C := @subset_closure _ Z _
  have hc : @IsClosed _ Z C := @isClosed_closure _ Z _
  apply Set.Subset.antisymm
  · have h₁ : @IsClosed _ Z (@closure _ R S ×ˢ @closure _ R T) := by
      let _ := Z
      have hs := @IsClosed.preimage _ _ Z R Prod.fst (segre_fst h) _
        (@isClosed_closure _ R S)
      have ht := @IsClosed.preimage _ _ Z R Prod.snd (segre_snd h) _
        (@isClosed_closure _ R T)
      exact hs.inter ht
    exact @closure_minimal _ Z _ _ (Set.prod_mono (@subset_closure _ R S)
      (@subset_closure _ R T)) h₁
  · have h₁ (y : B) (hy : y ∈ T) : @closure _ R S ⊆ (fun x => (x,y)) ⁻¹' C :=
      @closure_minimal _ R _ _ (fun _ hx => h₀ ⟨hx,hy⟩)
        (@IsClosed.preimage _ _ R Z _ (segre_slice_second Q y) C hc)
    have h₂ (x : B) (hx : x ∈ @closure _ R S) :
        @closure _ R T ⊆ (fun y => (x,y)) ⁻¹' C :=
      @closure_minimal _ R _ _ (fun y hy => h₁ y hy hx)
        (@IsClosed.preimage _ _ R Z _ (segre_slice_first Q x) C hc)
    exact fun z hz => h₂ z.1 hz.1 hz.2

theorem arith_pair_image (f : A → B) (S T : Set A) :
    Prod.map f f '' (S ×ˢ T) = (f '' S) ×ˢ (f '' T) := by
  ext z
  constructor
  · rintro ⟨⟨x,y⟩,h,rfl⟩
    exact ⟨⟨x,h.1,rfl⟩,⟨y,h.2,rfl⟩⟩
  · rintro ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩
    exact ⟨(x,y),⟨hx,hy⟩,Prod.ext ex ey⟩

variable [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [AddCommGroup A] [Fintype I] [DecidableEq I] {P : A → I → F} {H : PolarizedModel P}
    {K : IntermediateField ℚ F} {τ : F →+* ℂ}
    (h : ActionField H K) (v : InfinitePlace K)
    (he : τ.comp K.val.toRingHom = v.embedding)

theorem ActionField.placeSquare_prod (S T : Set A) :
    h.placeSquare v he (S ×ˢ T) = h.placeLocus v he S ×ˢ h.placeLocus v he T := by
  have he' : (h.placePair v he : A × A → _) =
      Prod.map (h.placeMap v he) (h.placeMap v he) := rfl
  rw [placeSquare,arithFiber,he',arith_pair_image,arith_segre_closure (archFiberModel H v).nonzero]
  rfl

theorem ActionField.placeLocus_sub {S T : Set A} (hs : ConeOver (fun x : S => P x) K)
    (ht : T ⊆ S) :
    h.placeLocus v he T ⊆ (geoExtension (archFiberEmbedding v)).subvar H.toKummerPresentation S := by
  rw [← h.placeLocus_eq v he hs]
  exact arithFiber_subset _ _ ht

theorem ActionField.placeSquare_sub {S : Set A} {U : Set (A × A)}
    (hs : ConeOver (fun x : S => P x) K) (hu : U ⊆ S ×ˢ S) :
    let V := (geoExtension (archFiberEmbedding v)).subvar H.toKummerPresentation S
    h.placeSquare v he U ⊆ V ×ˢ V := by
  have h₀ : h.placeSquare v he U ⊆ h.placeSquare v he (S ×ˢ S) := arithFiber_subset _ _ hu
  rw [h.placeSquare_prod v he,h.placeLocus_eq v he hs] at h₀
  exact h₀

end
end Bogomolov
