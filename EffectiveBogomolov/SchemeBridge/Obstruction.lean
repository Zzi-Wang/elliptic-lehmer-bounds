import SchemeBridge.RealizationGeometry

/-! Positivity, attainment of the obstruction index, and the degree
consequence of the obstruction bound. -/
open CategoryTheory AlgebraicGeometry Bogomolov Set
open scoped MonObj
noncomputable section
universe u
namespace SchemeBridge
attribute [local instance] pointGroup
variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {A : Over (Spec (.of K))} [GrpObj A] [IsAbelianVariety K A]

variable (L : Polarization A)

theorem Polarization.volume_pos : 0 < L.volume := by
  rw [L.realization.volume]
  exact L.realization.model.degree_pos L.realization.positive Set.univ_nonempty

theorem Polarization.degree_pos (Z : Subvar A.left) : 0 < L.degree Z := by
  rw [L.realization.degree Z]
  exact L.realization.model.degree_pos L.realization.positive (pointsOn_irreducible A Z).1

theorem Polarization.obstruction_pos (X : Subvar A.left) (hx : proper A X) :
    0 < L.obstruction X := by
  let R := L.realization
  rw [R.obstruction]
  exact R.model.delta_pos R.positive (R.proper X hx)

theorem Polarization.obstruction_attained (X : Subvar A.left) (hx : proper A X) :
    ∃ Z : Obstructions A X, L.obstruction X = L.obstructionRatio Z.val := by
  let R := L.realization
  obtain ⟨S,hS⟩ := R.model.delta_attained R.positive (R.proper X hx)
  obtain ⟨Z,rfl⟩ := (obstructionEquiv A R.topology X).surjective S
  refine ⟨Z,?_⟩
  rw [R.obstruction,R.ratio]
  exact hS

theorem Polarization.obstruction_le (X : Subvar A.left) (Z : Obstructions A X) :
    L.obstruction X ≤ L.obstructionRatio Z.val := by
  let R := L.realization
  rw [R.obstruction,R.ratio]
  exact R.model.delta_le R.positive (obstructionEquiv A R.topology X Z)

theorem Polarization.height_nonneg (x : Points A) : 0 ≤ L.height x := by
  rw [L.realization.height]
  exact L.realization.model.nonneg _ x

theorem Polarization.minimum_nonneg (X : Subvar A.left) (hx : proper A X) :
    0 ≤ L.minimum X := by
  let R := L.realization
  rw [R.minimum]
  exact minimumHeight_nonneg R.model _ (R.proper X hx)

theorem paperV_degree_corollary (X : Subvar A.left) (hx : proper A X)
    (h : PaperVBound A L X) : PaperVDegreeBound A L X := by
  let R := L.realization
  exact (R.degree_bound X).mpr
    (degree_corollary R.model R.positive (R.proper X hx) ((R.bound X).mp h))

end SchemeBridge
end

