import Bogomolov.MetricFamilyIsometry
import Bogomolov.ArchTransport

/-! The simultaneous models and their degree under extension to
every archimedean place of the original number field. -/

open Set Filter Module MeasureTheory NumberField
namespace Bogomolov
noncomputable section

variable {I A F Y ι κ : Type*} [Field F] [IsAlgClosed F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → F} (H : PolarizedModel P) [Fintype ι] [Fintype κ]
    (u : ι → geoEndRing H) (w : κ → geoEndRing H)
    (hu : ∃ i, u i = 1) (hw : ∃ j, w j = 1)

theorem metricFamily_regular_geo :
    ∃ d, RegularSeries P (metricFamily P (fun i => (u i).val)) d := by
  have h := metricFamily_algebraic H.toKummerPresentation (geoAlgEnd H ∘ u)
  simp only [Function.comp_apply,geoAlgEnd_eq] at h
  exact h

include hu in
theorem metricFamily_regular_inverse :
    RegularSeries (metricFamily P (fun i => (u i).val)) P 1 := by
  obtain ⟨i,hi⟩ := hu
  exact metricFamily_inverse _ H.nonzero ⟨i,by rw [hi]; rfl⟩

include hu in
theorem metricFamily_regular_pair :
    ∃ d, RegularSeries (metricFamily P (fun i => (u i).val))
      (metricFamily P (fun j => (w j).val)) d := by
  obtain ⟨d,h⟩ := metricFamily_regular_geo H w
  exact ⟨_,(metricFamily_regular_inverse H u hu).trans h⟩

def metricFamilyModel (hu : ∃ i, u i = 1) :
    PolarizedModel (metricFamily P (fun i => (u i).val)) :=
  metricFamily_model _ H (metricFamily_regular_geo H u).choose_spec
    (hu.imp fun _ hi => by rw [hi]; rfl)

include hu in
theorem metricFamily_model_dim :
    ambientDim (metricFamily P (fun i => (u i).val)) = ambientDim P := by
  classical
  exact metricFamily_dimension _ H (metricFamily_regular_geo H u).choose_spec
    (hu.imp fun _ hi => by rw [hi]; rfl)

include hu in
theorem metricFamily_model_topology :
    zariski (metricFamily P (fun i => (u i).val)) = zariski P := by
  classical
  exact metricFamily_topology _ (metricFamily_regular_geo H u).choose_spec
    (hu.imp fun _ hi => by rw [hi]; rfl) H.nonzero

variable {σ : F →+* ℂ} {l : Ultrafilter Y} (B : GeoExtension σ l)

def GeoExtension.metricEndFamily (i : ι) :=
  B.endomorphism H.toKummerPresentation (geoAlgEnd H (u i))

omit [Fintype ι] in
include hu in
theorem GeoExtension.metricEndFamily_id :
    ∃ i, (B.metricEndFamily H u i).toAddMonoidHom = AddMonoidHom.id _ := by
  obtain ⟨i,hi⟩ := hu
  refine ⟨i,AddMonoidHom.ext fun x => Subtype.ext ?_⟩
  change Germ.map (geoAlgEnd H (u i)).toAddMonoidHom x.val = x.val
  rw [geoAlgEnd_eq,hi]
  generalize x.val = y
  induction y using Germ.inductionOn
  rfl

theorem GeoExtension.metricEndFamily_embed (x : A) :
    ∃ c : ℂ, c ≠ 0 ∧
      metricFamily (B.coords H.toKummerPresentation)
        (fun i => (B.metricEndFamily H u i).toAddMonoidHom)
        (B.embed H.toKummerPresentation x) = c • (σ ∘ metricFamily P (fun i => (u i).val) x) := by
  let D := H.toKummerPresentation
  choose c hc he using fun i => B.coords_embed D ((u i).val x)
  have hp (i) : B.coords D ((B.metricEndFamily H u i).toAddMonoidHom (B.embed D x)) =
      c i • (σ ∘ P ((u i).val x)) := by
    change B.coords D (B.extendEnd D (geoAlgEnd H (u i)) (B.embed D x)) = _
    rw [B.extendEnd_embed,geoAlgEnd_eq]
    exact he i
  refine ⟨∏ i, c i,Finset.prod_ne_zero_iff.mpr (fun _ _ => hc _),?_⟩
  change metricTensorPoint (fun i => B.coords D
    ((B.metricEndFamily H u i).toAddMonoidHom (B.embed D x))) = _
  simp_rw [hp]
  rw [metricTensorPoint_smul,metricTensorPoint_map]
  rfl

include hu in
theorem GeoExtension.metricEndFamily_degree (S : Set A) :
    projectiveDegree (metricFamily (B.coords H.toKummerPresentation)
      (fun i => (B.metricEndFamily H u i).toAddMonoidHom)) (B.subvar H.toKummerPresentation S) =
      projectiveDegree (metricFamily P (fun i => (u i).val)) S := by
  classical
  let v := B.metricEndFamily H u
  have hz := metricFamily_topology _
    (metricFamily_algebraic (B.polarized H).toKummerPresentation v).choose_spec
    (B.metricEndFamily_id H u hu) (B.coords_ne H.toKummerPresentation)
  unfold projectiveDegree
  rw [GeoExtension.subvar,← hz,geo_locus_closure,geo_reparam_locus
    (B.metricEndFamily_embed H u),geo_scalar_hilbert]

end
end Bogomolov
