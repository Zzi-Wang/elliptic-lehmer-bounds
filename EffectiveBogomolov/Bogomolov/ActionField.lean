import Bogomolov.EndRingFinite
import Bogomolov.MetricEndSolution

/-! One finite coefficient field for the group law, subvariety and
graphs of a generating family of algebraic endomorphisms. -/
namespace Bogomolov
open IntermediateField NumberField MvPolynomial
noncomputable section

variable {F I J A : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]

omit [Algebra.IsAlgebraic ℚ F] in
theorem coefficient_agreement {s : Finset (MvPolynomial I F)} {K : IntermediateField ℚ F}
    (hK : fieldOfCoords (equationCoords s) ≤ K) {σ τ : F →+* ℂ}
    (he : σ.comp K.val.toRingHom = τ.comp K.val.toRingHom) {p : MvPolynomial I F} (hp : p ∈ s) :
    MvPolynomial.map σ p = MvPolynomial.map τ p := by
  have h : MvPolynomial.map K.val.toRingHom (equationOver hK ⟨p,hp⟩) = p := equationOver_map hK _
  rw [← h,MvPolynomial.map_map,MvPolynomial.map_map,he]

theorem cone_field_finite [Fintype I] [Fintype J] {Z : J → Type*} (R : ∀ j, Z j → I → F) :
    ∃ E : IntermediateField ℚ F, Nonempty (NumberField E) ∧ ∀ j, ConeOver (R j) E := by
  choose s hs using fun j => finiteConeEquations_exists (R j)
  let a := fun m : Σ j, (Σ p : s j, p.val.support) => equationCoords (s m.1) m.2
  refine ⟨fieldOfCoords a,⟨inferInstance⟩,fun j => ⟨s j,hs j,?_⟩⟩
  refine adjoin_le_iff.mpr ?_
  rintro _ ⟨m,rfl⟩
  exact (coords a ⟨j,m⟩).property

variable [Fintype I] [DecidableEq I] [AddCommGroup A] [IsAlgClosed F] {P : A → I → F}
    (H : PolarizedModel P)

open scoped Classical in
def lawCoefficients := (Finset.univ.image H.forms : Finset (MvPolynomial (I × I) F))

def generatingEnds := (endRing_generators H).choose

def EndGraphsOver (K : IntermediateField ℚ F) :=
  ∀ u ∈ generatingEnds H, ConeOver (metricEndGraph (geoAlgEnd H u)) K

theorem field_of_graphs : ∃ E : IntermediateField ℚ F, Nonempty (NumberField E) ∧
    EndGraphsOver H E ∧ fieldOfCoords (equationCoords (lawCoefficients H)) ≤ E := by
  obtain ⟨B,⟨hB⟩,h⟩ := cone_field_finite (fun u : generatingEnds H =>
    metricEndGraph (geoAlgEnd H u.val))
  let E := B ⊔ fieldOfCoords (equationCoords (lawCoefficients H))
  have : FiniteDimensional ℚ E := finiteDimensional_sup _ _
  exact ⟨E,⟨{}⟩,fun u hu => (h ⟨u,hu⟩).mono le_sup_left,le_sup_right⟩

structure ActionField (K : IntermediateField ℚ F) : Prop where
  group : ConeOver P K
  forms : fieldOfCoords (equationCoords (lawCoefficients H)) ≤ K
  ends : EndGraphsOver H K

theorem simultaneous_model (S : Set A) :
    ∃ K : IntermediateField ℚ F, Nonempty (NumberField K) ∧ IsTotallyComplex K ∧
      ActionField H K ∧ ConeOver (fun x : S => P x) K ∧
      ∃ m : ℕ, Nonempty (ProjectiveMetricModel P K m) := by
  obtain ⟨E,⟨hE⟩,h₁,h₂⟩ := field_of_graphs H
  obtain ⟨K,hK,hN,hC,hp,hs,hm⟩ := H.model_over S E
  exact ⟨K,hN,hC,⟨hp,h₂.trans hK,fun u hu => (h₁ u hu).mono hK⟩,hs,hm⟩

end
end Bogomolov

