import Bogomolov.ArithFiberProduct

/-! Dense products in the fixed geometric fibre and its conjugate
point maps. -/
namespace Bogomolov
open Set NumberField
noncomputable section

variable {A I F Y : Type*} [Field F] [AddCommGroup A] [Fintype I]
    {P : A → I → F} {σ : F →+* ℂ} {l : Ultrafilter Y}
    (B : GeoExtension σ l)

theorem GeoExtension.subvar_prod (H : KummerPresentation P) (S T : Set A) :
    B.relation H (S ×ˢ T) = B.subvar H S ×ˢ B.subvar H T := by
  have he : B.embedPair H = Prod.map (B.embed H) (B.embed H) := rfl
  rw [relation,he,arith_pair_image,arith_segre_closure (B.coords_ne H)]
  rfl

theorem GeoExtension.segre_secondary {J : Type*} [Fintype J] (H : KummerPresentation P)
    {Q : A × A → J → F} {Q' : B.points H × B.points H → J → ℂ}
    (h : @Continuous _ _ (zariski (segreSquare (B.coords H))) (zariski Q') id)
    (hq : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ Q' (B.embedPair H x) = c • (σ ∘ Q x))
    (S T : Set A) :
    projectiveDegree Q' (B.subvar H S ×ˢ B.subvar H T) =
      projectiveDegree Q (S ×ˢ T) := by
  rw [← B.subvar_prod]
  exact congrArg degreeOf (arithFiber_secondary_hilbert h hq (S ×ˢ T))

variable [DecidableEq I] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    {H : PolarizedModel P} {K : IntermediateField ℚ F} {τ : F →+* ℂ}
    (h : ActionField H K) (v : InfinitePlace K)
    (he : τ.comp K.val.toRingHom = v.embedding)

theorem ActionField.placeLocus_univ : h.placeLocus v he univ = univ := by
  let E := geoExtension (archFiberEmbedding v)
  apply eq_univ_of_forall
  intro x
  apply (arithFiber_iff (h.placeMap_scale v he) x (E.coords_ne _)).mpr
  have hz := (h.total_image v he).cone x (mem_univ _)
  exact ⟨hz.1,fun p hp => hz.2 p ⟨hp.1,fun y => hp.2 ⟨y,mem_univ _⟩⟩⟩

theorem ActionField.placeSquare_univ : h.placeSquare v he univ = univ := by
  have h₀ := h.placeSquare_prod v he univ univ
  rwa [univ_prod_univ,h.placeLocus_univ,univ_prod_univ] at h₀

end
end Bogomolov
