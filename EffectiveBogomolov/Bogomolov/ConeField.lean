import Bogomolov.MetricModel
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-! A totally complex number field of definition, enlarged to contain
any prescribed finite family of coefficients. -/
namespace Bogomolov
open IntermediateField NumberField MvPolynomial
noncomputable section

theorem totallyComplex_of_square_neg_one {K : Type*} [Field K]
    (z : K) (hz : z^2 = -1) : IsTotallyComplex K := by
  constructor
  intro w
  apply InfinitePlace.not_isReal_iff_isComplex.mp
  intro hw
  have h := congrArg (InfinitePlace.embedding_of_isReal hw) hz
  rw [map_pow,map_neg,map_one] at h
  nlinarith [sq_nonneg (InfinitePlace.embedding_of_isReal hw z)]

variable {I A F T : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem complex_field_extension [IsAlgClosed F] (E : IntermediateField ℚ F)
    [FiniteDimensional ℚ E] :
    ∃ K : IntermediateField ℚ F, E ≤ K ∧ Nonempty (NumberField K) ∧ IsTotallyComplex K := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1:F) (by decide : 0 < 2)
  let t := fun _ : Unit => z
  let K := E ⊔ fieldOfCoords t
  have : FiniteDimensional ℚ K := finiteDimensional_sup _ _
  have hz' : z ∈ K := (show fieldOfCoords t ≤ K from le_sup_right) (coords t ()).property
  let i : K := ⟨z,hz'⟩
  have hi : i^2 = -1 := Subtype.ext hz
  exact ⟨K,le_sup_left,⟨{}⟩,totallyComplex_of_square_neg_one i hi⟩

def ConeOver (P : A → I → F) (K : IntermediateField ℚ F) : Prop :=
  ∃ s, finiteConeEquations P s ∧ fieldOfCoords (equationCoords s) ≤ K

variable {K K' : IntermediateField ℚ F} {P : A → I → F}

omit [Algebra.IsAlgebraic ℚ F] in
theorem ConeOver.mono (h : ConeOver P K) (hK : K ≤ K') : ConeOver P K' := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s,hs,he.trans hK⟩

omit [Algebra.IsAlgebraic ℚ F] in
theorem ConeOver.extension_eq [Fintype I] (h : ConeOver P K) {L : Type*} [Field L] {σ τ : F →+* L}
    (he : σ.comp K.val.toRingHom = τ.comp K.val.toRingHom) :
    metricCone (fun a => σ ∘ P a) = metricCone (fun a => τ ∘ P a) := by
  obtain ⟨s,hs,hK⟩ := h
  ext x
  rw [hs.extension,hs.extension]
  apply and_congr_right
  intro _
  have hf (p : MvPolynomial I F) (hp : p ∈ s) :
      MvPolynomial.map σ p = MvPolynomial.map τ p := by
    have hp' : MvPolynomial.map K.val.toRingHom (equationOver hK ⟨p,hp⟩) = p :=
      equationOver_map hK _
    rw [← hp', MvPolynomial.map_map, MvPolynomial.map_map, he]
  exact forall_congr' fun p => forall_congr' fun hp => by rw [hf p hp]

theorem cone_field [Fintype I] (P : A → I → F) :
    ∃ K : IntermediateField ℚ F, Nonempty (NumberField K) ∧ ConeOver P K := by
  obtain ⟨s,hs⟩ := finiteConeEquations_exists P
  exact ⟨fieldOfCoords (equationCoords s),⟨inferInstance⟩,s,hs,le_rfl⟩

end
end Bogomolov

