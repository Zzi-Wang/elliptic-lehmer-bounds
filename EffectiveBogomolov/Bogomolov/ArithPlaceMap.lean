import Bogomolov.ArithFiberLocus

/-! A single prescribed projective fibre works for every complex
embedding over the chosen number-field place. -/
namespace Bogomolov
open Set NumberField
noncomputable section
variable {A I F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [AddCommGroup A] [Fintype I] [DecidableEq I] {P : A → I → F} {H : PolarizedModel P}
    {K : IntermediateField ℚ F} {τ : F →+* ℂ}
    (h : ActionField H K) (v : InfinitePlace K)
    (he : τ.comp K.val.toRingHom = v.embedding)

def ActionField.placeMap :
    A →+ (geoExtension (archFiberEmbedding v)).points H.toKummerPresentation :=
  h.fiberMap (geoExtension (archFiberEmbedding v)) (he.trans (archFiberEmbedding_over v).symm)

theorem ActionField.placeMap_coords (x : A) :
    ∃ c : ℂ, c ≠ 0 ∧ τ ∘ P x =
      c • (geoExtension (archFiberEmbedding v)).coords H.toKummerPresentation
        (h.placeMap v he x) :=
  h.fiberMap_coords _ (he.trans (archFiberEmbedding_over v).symm) x

theorem ActionField.placeMap_scale (x : A) :
    ∃ c : ℂ, c ≠ 0 ∧
      (geoExtension (archFiberEmbedding v)).coords H.toKummerPresentation (h.placeMap v he x) =
        c • (τ ∘ P x) :=
  h.fiberMap_scale _ (he.trans (archFiberEmbedding_over v).symm) x

theorem ActionField.placeMap_end (u : geoEndRing H) (x : A) :
    (geoExtension (archFiberEmbedding v)).extendEnd H.toKummerPresentation
      (geoAlgEnd H u) (h.placeMap v he x) = h.placeMap v he (u.val x) :=
  h.fiberMap_intertwines _ (he.trans (archFiberEmbedding_over v).symm) _ _

def ActionField.placeLocus (S : Set A) :=
  arithFiber ((geoExtension (archFiberEmbedding v)).coords H.toKummerPresentation)
    (h.placeMap v he) S

theorem ActionField.placeLocus_image (S : Set A) :
    MetricFiberImage (arith_slice P S) τ
      ((geoExtension (archFiberEmbedding v)).coords H.toKummerPresentation) (h.placeLocus v he S) :=
  arithFiber_image (h.placeMap_scale v he) S (archFiberModel H v).nonzero

theorem ActionField.placeLocus_eq {S : Set A} (hs : ConeOver (fun x : S => P x) K) :
    h.placeLocus v he S = (geoExtension (archFiberEmbedding v)).subvar H.toKummerPresentation S := by
  let E := geoExtension (archFiberEmbedding v)
  let Q := E.coords H.toKummerPresentation
  have hp := (archFiberModel H v).nonzero
  ext x
  rw [placeLocus,arithFiber_iff (h.placeMap_scale v he) _ hp,
    show E.subvar H.toKummerPresentation S = arithFiber Q (E.embed H.toKummerPresentation) S from rfl,
    arithFiber_iff (E.coords_embed H.toKummerPresentation) _ hp]
  rw [hs.extension_eq (he.trans (archFiberEmbedding_over v).symm)]

include h he in
theorem ActionField.fixed_image {S : Set A} (hs : ConeOver (fun x : S => P x) K) :
    MetricFiberImage (arith_slice P S) τ
      ((geoExtension (archFiberEmbedding v)).coords H.toKummerPresentation)
      ((geoExtension (archFiberEmbedding v)).subvar H.toKummerPresentation S) := by
  rw [← h.placeLocus_eq v he hs]
  exact h.placeLocus_image v he S

include h he in
theorem ActionField.total_image :
    MetricFiberImage P τ ((geoExtension (archFiberEmbedding v)).coords
      H.toKummerPresentation) univ := by
  let E := geoExtension (archFiberEmbedding v)
  refine ⟨fun x => ⟨h.placeMap v he x,mem_univ _,h.placeMap_coords v he x⟩,fun x _ => ?_⟩
  rw [h.group.extension_eq (he.trans (archFiberEmbedding_over v).symm),
    metricCone_extension]
  exact ⟨E.coords_ne _ x,fun _ hf => (E.form_zero _ hf).2 x⟩

theorem ActionField.placeLocus_proper {S : Set A} (hs : IntegralProper P S) :
    IntegralProper ((geoExtension (archFiberEmbedding v)).coords H.toKummerPresentation)
      (h.placeLocus v he S) := arithFiber_proper (h.placeMap_scale v he) hs

theorem ActionField.placeLocus_dimension (S : Set A) :
    dimension ((geoExtension (archFiberEmbedding v)).coords H.toKummerPresentation)
      (h.placeLocus v he S) = dimension P S := arithFiber_dimension (h.placeMap_scale v he) _

theorem ActionField.placeLocus_degree (S : Set A) :
    projectiveDegree ((geoExtension (archFiberEmbedding v)).coords H.toKummerPresentation)
      (h.placeLocus v he S) = projectiveDegree P S := arithFiber_degree (h.placeMap_scale v he) _

end
end Bogomolov
