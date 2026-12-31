import SchemeBridge.MetricFamily
import Bogomolov.FamilyHeight
import Bogomolov.BandWeights

/-! The point height is a linear functional of the pulled-back
polarization matrix, evaluated at the original algebraic point. -/
open Bogomolov NumberField Set Module
noncomputable section
namespace SchemeBridge
variable {A I F : Type*} [AddCommGroup A] [Fintype I] [DecidableEq I] [Field F]
    [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F] {P : A → I → F}
    {K : IntermediateField ℚ F} {m : ℕ}
    (D : ProjectiveMetricModel P K m) (H : PolarizedModel P) (v : InfinitePlace K)

theorem metric_height_balance (hd : 0 < ambientDim P) (x : A) :
    FamilyBalance (fun u => polarizationGram (D.realRepresentation H v u))
      (fun u => canonical P 1 (u.val x)) := by
  classical
  intro ι κ _ _ u w hu hw h
  obtain ⟨he,h₁,h₂,_⟩ := metric_family_comparison D H v u w hu hw h hd
  exact le_antisymm (family_height_le H w u hw hu hd h₂.le he.le x)
    (family_height_le H u w hu hw hd h₁.le he.ge x)

theorem metric_height_linear (hd : 0 < ambientDim P) (x : A) :
    ∃ L : Module.End ℝ (archEuclidean P) →ₗ[ℝ] ℝ,
      (∀ u : geoEndRing H, L (polarizationGram (D.realRepresentation H v u)) =
        canonical P 1 (u.val x)) ∧ L 1 = canonical P 1 x := by
  obtain ⟨L,hL⟩ := D.period_functional H v (fun u => canonical P 1 (u.val x))
    (by intro ι κ _ _ u w; exact metric_height_balance D H v hd x u w)
  refine ⟨L,hL,?_⟩
  have h := hL 1
  rw [map_one,polarizationGram,LinearMap.adjoint_one,one_mul] at h
  exact h

end SchemeBridge
end

