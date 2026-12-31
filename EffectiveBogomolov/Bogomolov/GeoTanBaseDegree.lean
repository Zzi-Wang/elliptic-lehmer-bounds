import Bogomolov.GeoTanBaseChange
import Bogomolov.HilbertRank
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-! The complete Hilbert function, hence the projective dimension
and degree, is unchanged by extension of the coefficient field. -/
namespace Bogomolov
open Filter MvPolynomial Module Set
noncomputable section
variable {I J X A Y F L : Type*} [Field F] [Field L] [Fintype I]

theorem geo_rank_le [Fintype J] (v : X → I → F) (w : X → J → L)
    (h : ∀ n (u : Fin n → X), LinearIndependent F (v ∘ u) → LinearIndependent L (w ∘ u)) :
    finrank F (Submodule.span F (range v)) ≤ finrank L (Submodule.span L (range w)) := by
  let V := Submodule.span F (range v)
  let W := Submodule.span L (range w)
  obtain ⟨b,hb⟩ := basis_from_span V v rfl
  choose u hu using hb
  have he : V.subtype ∘ b = v ∘ u := funext hu
  have hi := b.linearIndependent.map' V.subtype (LinearMap.ker_eq_bot.mpr V.subtype_injective)
  rw [he] at hi
  let y : Fin (finrank F V) → W :=
    fun i => ⟨w (u i),Submodule.subset_span (mem_range_self _)⟩
  have hy : LinearIndependent L y := LinearIndependent.of_comp W.subtype (h _ u hi)
  simpa only [Fintype.card_fin] using hy.fintype_card_le_finrank

theorem geo_rank_scalar (σ : F →+* L) (v : X → I → F) :
    finrank L (Submodule.span L (range (fun x => σ ∘ v x))) =
      finrank F (Submodule.span F (range v)) := by
  let _ := σ.toAlgebra
  refine le_antisymm (geo_rank_le _ _ ?_) (geo_rank_le _ _ ?_)
  · intro n u hu
    exact (linearIndependent_algebraMap_comp_iff (S := L) (v := v ∘ u)).mp hu
  · intro n u hu
    exact (linearIndependent_algebraMap_comp_iff (S := L) (v := v ∘ u)).mpr hu

theorem geo_scalar_hilbert (σ : F →+* L) (P : A → I → F) (S : Set A) :
    hilbert (locusIdeal (fun x => σ ∘ P x) S) = hilbert (locusIdeal P S) := by
  classical
  funext n
  rw [hilbert_rank,hilbert_rank]
  have he : (fun x : S => veronese n (σ ∘ P x)) = fun x : S => σ ∘ veronese n (P x) := by
    funext x i
    simp only [Function.comp_apply,veronese,map_prod]
  unfold evaluationSpace
  rw [he,geo_rank_scalar σ (fun x : S => veronese n (P x))]

variable {σ : F →+* L} {l : Ultrafilter Y} (E : GeoExtension σ l)
    [AddCommGroup A] {P : A → I → F} (H : KummerPresentation P)

theorem GeoExtension.hilbert_eq (S : Set A) :
    hilbert (locusIdeal (E.coords H) (E.subvar H S)) = hilbert (locusIdeal P S) := by
  let _ := σ.toAlgebra
  rw [E.locus]
  exact (congrArg hilbert (geo_scalar_locus (L := L) P S)).symm.trans (geo_scalar_hilbert σ P S)

theorem GeoExtension.dimension_eq (S : Set A) :
    dimension (E.coords H) (E.subvar H S) = dimension P S :=
  congrArg dimOf (E.hilbert_eq H S)

theorem GeoExtension.ambientDim_eq : ambientDim (E.coords H) = ambientDim P := by
  unfold ambientDim
  rw [← E.subvar_univ H,E.dimension_eq]

theorem GeoExtension.projectiveDegree_eq (S : Set A) :
    projectiveDegree (E.coords H) (E.subvar H S) = projectiveDegree P S :=
  congrArg degreeOf (E.hilbert_eq H S)

theorem GeoExtension.geomDegree_eq (m : ℕ) (S : Set A) :
    geomDegree (E.coords H) m (E.subvar H S) = geomDegree P m S := by
  rw [geomDegree,E.projectiveDegree_eq,E.dimension_eq]
  rfl

theorem GeoExtension.relativeDegree_eq (m : ℕ) (S : Set A) :
    relativeDegree (E.coords H) m (E.subvar H S) = relativeDegree P m S := by
  unfold relativeDegree
  rw [E.geomDegree_eq,← E.subvar_univ H,E.geomDegree_eq,E.ambientDim_eq,E.dimension_eq]

theorem GeoExtension.spanning_tuple [CharZero L] (D : PolarizedModel P)
    {S : Set A} (hs : IntegralProper P S) (ht : Bogomolov.transverse P S)
    {T : Set (E.points D.toKummerPresentation)}
    (hT : T ⊆ E.subvar D.toKummerPresentation S)
    (hd : E.subvar D.toKummerPresentation S ⊆ @closure _
      (zariski (E.coords D.toKummerPresentation)) T) :
    ∃ x y : Fin (ambientDim P) → E.points D.toKummerPresentation,
      (∀ i, x i ∈ T) ∧ (∀ i, y i ∈ T) ∧
      SpanningTuple (E.kummer D.toKummerPresentation) (E.subvar D.toKummerPresentation S) x y := by
  rw [← E.ambientDim_eq D.toKummerPresentation]
  exact geo_spanning_tuple (E.polarized D) (E.proper _ hs) (E.transverse _ ht) hT hd

end
end Bogomolov
