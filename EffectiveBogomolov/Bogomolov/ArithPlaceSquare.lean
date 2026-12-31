import Bogomolov.ArithPlaceMap
import Bogomolov.ArithSegreDegree

/-! Transport both factors of a square at the same extension to ℂ.
The transported curve is the closure of the actual arithmetic
points in the fixed geometric square. -/
namespace Bogomolov
open Set NumberField
noncomputable section

variable {A I F : Type*} [Field F] [Fintype I] {P : A → I → F}

theorem arith_square_curve_proper (hp : ∀ x, P x ≠ 0) {U : Set (A × A)}
    (hc : @IsClosed _ (zariski (segreSquare P)) U)
    (hi : @IsIrreducible _ (zariski (segreSquare P)) U)
    (hd : dimension (segreSquare P) U = 1) : IntegralProper (segreSquare P) U := by
  refine ⟨hc,hi,fun h => ?_⟩
  have h₀ : (univ : Set A).Nonempty := by
    obtain ⟨x,_⟩ := hi.1
    exact ⟨x.1,mem_univ _⟩
  have h₁ := (projective_outer hp hp h₀ h₀).1
  rw [Set.univ_prod_univ] at h₁
  change dimension (segreSquare P) univ = _ at h₁
  rw [h,h₁] at hd
  omega

variable [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [AddCommGroup A] [DecidableEq I] {H : PolarizedModel P}
    {K : IntermediateField ℚ F} {τ : F →+* ℂ}
    (h : ActionField H K) (v : InfinitePlace K)
    (he : τ.comp K.val.toRingHom = v.embedding)

def ActionField.placePair :=
  (h.placeMap v he).prodMap (h.placeMap v he)

def ActionField.placeSquare (U : Set (A × A)) :=
  arithFiber (segreSquare ((geoExtension (archFiberEmbedding v)).coords H.toKummerPresentation))
    (h.placePair v he) U

theorem ActionField.placePair_apply (x : A × A) :
    h.placePair v he x = (h.placeMap v he x.1,h.placeMap v he x.2) := rfl

theorem ActionField.placePair_coords (x : A × A) :
    ∃ c : ℂ, c ≠ 0 ∧ τ ∘ segreSquare P x =
      c • segreSquare ((geoExtension (archFiberEmbedding v)).coords H.toKummerPresentation)
        (h.placePair v he x) :=
  arith_mapped_pair (h.placeMap_coords v he) x.1 x.2

theorem ActionField.placePair_scale (x : A × A) :
    ∃ c : ℂ, c ≠ 0 ∧
      segreSquare ((geoExtension (archFiberEmbedding v)).coords H.toKummerPresentation)
        (h.placePair v he x) = c • (τ ∘ segreSquare P x) := by
  obtain ⟨c,hc,hx⟩ := h.placePair_coords v he x
  exact ⟨c⁻¹,inv_ne_zero hc,by rw [hx,inv_smul_smul₀ hc]⟩

theorem ActionField.placeSquare_image (U : Set (A × A)) :
    MetricFiberImage (arith_slice (segreSquare P) U) τ
      (segreSquare ((geoExtension (archFiberEmbedding v)).coords H.toKummerPresentation))
      (h.placeSquare v he U) :=
  arithFiber_image (h.placePair_scale v he) U (geo_segre_nonzero (archFiberModel H v).nonzero)

theorem ActionField.placeSquare_proper {U : Set (A × A)}
    (hu : IntegralProper (segreSquare P) U) :
    IntegralProper (segreSquare ((geoExtension (archFiberEmbedding v)).coords H.toKummerPresentation))
      (h.placeSquare v he U) := arithFiber_proper (h.placePair_scale v he) hu

theorem ActionField.placeSquare_dimension (U : Set (A × A)) :
    dimension (segreSquare ((geoExtension (archFiberEmbedding v)).coords H.toKummerPresentation))
      (h.placeSquare v he U) = dimension (segreSquare P) U :=
  arithFiber_dimension (h.placePair_scale v he) U

theorem ActionField.placeSquare_degree (U : Set (A × A)) :
    projectiveDegree (segreSquare ((geoExtension (archFiberEmbedding v)).coords H.toKummerPresentation))
      (h.placeSquare v he U) = projectiveDegree (segreSquare P) U :=
  arithFiber_degree (h.placePair_scale v he) U

theorem ActionField.placeSquare_curve {U : Set (A × A)}
    (hc : @IsClosed _ (zariski (segreSquare P)) U)
    (hi : @IsIrreducible _ (zariski (segreSquare P)) U)
    (hd : dimension (segreSquare P) U = 1) :
    let Q := segreSquare ((geoExtension (archFiberEmbedding v)).coords H.toKummerPresentation)
    IntegralProper Q (h.placeSquare v he U) ∧ dimension Q (h.placeSquare v he U) = 1 :=
  ⟨h.placeSquare_proper v he (arith_square_curve_proper H.nonzero hc hi hd),
    (h.placeSquare_dimension v he U).trans hd⟩

end
end Bogomolov
