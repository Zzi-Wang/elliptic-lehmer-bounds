import SchemeBridge.HorizontalIndex
import SchemeBridge.Obstruction
import Bogomolov.ModelField
import Bogomolov.CovarianceLevels

/-! The reduction to an arithmetic inequality, on the number-field metric
model of an actual polarization. Both quantities in Paper V are the
intrinsic ones on schemes. -/
open CategoryTheory AlgebraicGeometry Bogomolov Set
open scoped MonObj
noncomputable section
universe u
namespace SchemeBridge
attribute [local instance] pointGroup
variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {A : Over (Spec (.of K))} [GrpObj A] [IsAbelianVariety K A]

open NumberField
variable {L : Polarization A} (R : Realization L) [DecidableEq R.I]
    (X : Subvar A.left) (hx : SchemeBridge.proper A X) (ht : schemeTransverse A X)

include ht in
theorem Realization.bounds_at_levels {E : IntermediateField ℚ K} [NumberField E]
    {m : ℕ} (D : ProjectiveMetricModel R.P E m) (w : InfinitePlace E)
    (hc : ∀ t ∈ thresholds R.P 1 (pointsOn A X),
      PlaceCovariance (D.sample R.model (R.proper X hx)) archWeight
        (meanSpectrum D R.model (R.proper X hx) w)
        (ambientDim R.P) (dimension R.P (pointsOn A X)) t) :
    PaperVBound A L X ∧ PaperVDegreeBound A L X := by
  have h := bound_of_covariance D R.model (R.proper X hx) ((R.transverse X).mp ht) w
    (covariance_at_minimum _ _ R.model (R.proper X hx) hc) R.positive
  exact ⟨(R.bound X).mpr h.1,(R.degree_bound X).mpr h.2⟩

include ht in
theorem Realization.arithmetic_reduction (E : IntermediateField ℚ K) [NumberField E]
    (hc : ∀ (B : IntermediateField ℚ K) [NumberField B] [IsTotallyComplex B],
      E ≤ B → ConeOver R.P B → ConeOver (fun x : pointsOn A X => R.P x) B →
      ∀ m (D : ProjectiveMetricModel R.P B m) (w : InfinitePlace B)
      (t : ℝ), t ∈ thresholds R.P 1 (pointsOn A X) →
      PlaceCovariance (D.sample R.model (R.proper X hx)) archWeight
        (meanSpectrum D R.model (R.proper X hx) w)
        (ambientDim R.P) (dimension R.P (pointsOn A X)) t) :
    PaperVBound A L X ∧ PaperVDegreeBound A L X := by
  obtain ⟨B,hB,⟨hB'⟩,hB'',hP,hX,m,⟨D⟩⟩ := R.model.model_over (pointsOn A X) E
  have : Nonempty (InfinitePlace B) := by
    by_contra! hn
    have h := archWeight_sum B
    simp [Finset.univ_eq_empty] at h
  obtain ⟨w⟩ := this
  exact R.bounds_at_levels X hx ht D w (hc B hB hP hX m D w)

end SchemeBridge
end

