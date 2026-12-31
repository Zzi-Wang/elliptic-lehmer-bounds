import SchemeBridge.ArithSlices

/-! Effective Bogomolov, Paper V, Theorem 1 and its degree corollary.
All number fields, arithmetic models, spectral tests and cuts are
constructed inside the proof. -/

open CategoryTheory AlgebraicGeometry Bogomolov Set NumberField
open scoped MonObj
noncomputable section
universe u
namespace SchemeBridge
attribute [local instance] pointGroup
variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {A : Over (Spec (.of K))} [GrpObj A] [IsAbelianVariety K A]

theorem effective_bogomolov (L : Polarization A) (X : Subvar A.left)
    (hx : SchemeBridge.proper A X) (hd : 0 < dim X.val.subscheme) (ht : schemeTransverse A X) :
    PaperVBound A L X ∧ PaperVDegreeBound A L X := by
  classical
  let R := L.realization
  let S := pointsOn A X
  have hs := R.proper X hx
  have he := (R.transverse X).mp ht
  have hr : 0 < dimension R.P S := (R.dim X) ▸ hd
  obtain ⟨r,hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hd' : dimension R.P S = 1+r := hr'.trans (Nat.add_comm r 1)
  obtain ⟨B,⟨hB⟩,hc,h,hsB,m,⟨D⟩⟩ := simultaneous_model R.model S
  have : Nonempty (InfinitePlace B) := by
    by_contra! h₀
    have ha := archWeight_sum B
    simp [Finset.univ_eq_empty] at ha
  obtain ⟨w⟩ := this
  exact R.bounds_at_levels X hx ht D w fun _ hμ =>
    covariance_unconditional D R.model hs w h hsB hd' he hμ

/-- Main assertion of Paper V, uniform in the polarization and the subvariety. -/
theorem paperV (A : Over (Spec (.of K))) [GrpObj A] [IsAbelianVariety K A] : PaperV A :=
  fun L X hx hd ht => (effective_bogomolov L X hx hd ht).1

/-- Both lower bounds with the constant written out. -/
theorem paperV_explicit (L : Polarization A) (X : Subvar A.left)
    (hx : SchemeBridge.proper A X) (hd : 0 < dim X.val.subscheme) (ht : schemeTransverse A X) :
    let g := (dim A.left:ℝ)
    let c := 1/(576 * Real.pi * 512^4 * g^23)
    c / L.obstruction X ≤ schemeMinimum A X L.height ∧
    c * (L.volume / L.degree X) ^ ((↑(dim A.left - dim X.val.subscheme) : ℝ)⁻¹) ≤
      schemeMinimum A X L.height :=
  effective_bogomolov L X hx hd ht

/-- Specialization to the algebraic closure of the rational numbers. -/
theorem paperV_Qbar (A : Over (Spec (.of (AlgebraicClosure ℚ))))
    [GrpObj A] [IsAbelianVariety (AlgebraicClosure ℚ) A] : PaperV A :=
  paperV A

end SchemeBridge
end
