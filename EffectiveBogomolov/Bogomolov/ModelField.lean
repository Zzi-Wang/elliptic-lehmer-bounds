import Bogomolov.ConeField
import Bogomolov.MetricComplexFiber

/-! A common number field for the closed locus, projective group,
and its canonical local metrics. -/
namespace Bogomolov
open IntermediateField NumberField
noncomputable section
variable {I A F : Type*} [Field F] [CharZero F] [Fintype I] [AddCommGroup A]
    {P : A → I → F} {K E : IntermediateField ℚ F} {m : ℕ}
    (D : ProjectiveMetricModel P K m)

def ProjectiveMetricModel.enlarge (h : K ≤ E) : ProjectiveMetricModel P E m where
  lift := D.lift.map (inclusion h).toRingHom
  rigid := D.rigid
  family := D.family
  generates := D.generates
  equations p := MvPolynomial.map (inclusion h).toRingHom (D.equations p)
  descends p := by rw [MvPolynomial.map_map];exact D.descends p

theorem ProjectiveMetricModel.enlarge_lift (h : K ≤ E) (σ : E →+* ℂ) :
    (D.enlarge h).lift.map σ = D.lift.map (σ.comp (inclusion h).toRingHom) := rfl

variable [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]

theorem KummerPresentation.model_over (H : KummerPresentation P) (S : Set A)
    (E : IntermediateField ℚ F) [NumberField E] :
    ∃ (K : IntermediateField ℚ F), E ≤ K ∧ Nonempty (NumberField K) ∧
      IsTotallyComplex K ∧ ConeOver P K ∧ ConeOver (fun a : S => P a) K ∧
      ∃ m : ℕ, Nonempty (ProjectiveMetricModel P K m) := by
  obtain ⟨L,hL,n,⟨V⟩⟩ := H.projectiveMetricModel
  obtain ⟨B,⟨hB⟩,hp⟩ := cone_field P
  obtain ⟨C,⟨hC⟩,hs⟩ := cone_field (fun a : S => P a)
  let J := (E ⊔ L) ⊔ (B ⊔ C)
  have : FiniteDimensional ℚ (E ⊔ L : IntermediateField ℚ F) := finiteDimensional_sup E L
  have : FiniteDimensional ℚ (B ⊔ C : IntermediateField ℚ F) := finiteDimensional_sup B C
  have : FiniteDimensional ℚ J := finiteDimensional_sup _ _
  obtain ⟨K,hK,hk,ht⟩ := complex_field_extension J
  exact ⟨K,le_sup_left.trans (le_sup_left.trans hK),hk,ht,
    hp.mono (le_sup_left.trans (le_sup_right.trans hK)),
    hs.mono (le_sup_right.trans (le_sup_right.trans hK)),
    n,⟨V.enlarge (le_sup_right.trans (le_sup_left.trans hK))⟩⟩

end
end Bogomolov

