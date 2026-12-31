import SchemeBridge.Realization

/-! Transport the threshold, dimension and obstruction index across
the projective realization of a polarization. -/
open CategoryTheory AlgebraicGeometry Bogomolov Set
open scoped MonObj
noncomputable section
universe u
namespace SchemeBridge
attribute [local instance] pointGroup
variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    {A : Over (Spec (.of K))} [GrpObj A] [IsAbelianVariety K A]

variable {L : Polarization A} (R : Realization L)

theorem Realization.ambient :
    dim A.left = ambientDim R.P :=
  dim_of_equal (ambient_coordinate_dimension A R.P R.model.closed R.model.nonzero R.topology)

theorem Realization.dim (Z : Subvar A.left) :
    SchemeBridge.dim Z.val.subscheme = dimension R.P (pointsOn A Z) :=
  dim_of_equal (coordinate_dimension A Z R.P R.model.closed R.model.nonzero R.topology)

theorem Realization.proper (Z : Subvar A.left) (hz : SchemeBridge.proper A Z) :
    IntegralProper R.P (pointsOn A Z) :=
  pointsOn_integral A R.topology Z hz

theorem Realization.transverse (Z : Subvar A.left) :
    schemeTransverse A Z ↔ Bogomolov.transverse R.P (pointsOn A Z) :=
  scheme_transverse_iff A R.topology Z

theorem Realization.ratio (Z : Subvar A.left) :
    L.obstructionRatio Z = relativeDegree R.P R.m (pointsOn A Z) := by
  rw [Polarization.obstructionRatio,R.volume,R.degree,R.ambient,R.dim]
  rfl

theorem Realization.obstruction (X : Subvar A.left) :
    L.obstruction X = delta R.P R.m (pointsOn A X) := by
  let e := obstructionEquiv A R.topology X
  unfold Polarization.obstruction delta iInf
  congr 1
  rw [← e.surjective.range_comp]
  congr 1
  exact funext fun Z => R.ratio Z.val

theorem Realization.minimum (X : Subvar A.left) :
    L.minimum X = minimumHeight R.P R.m (pointsOn A X) := by
  rw [Polarization.minimum,R.height]
  exact scheme_minimum_eq A R.topology X _

theorem Realization.bound (X : Subvar A.left) :
    PaperVBound A L X ↔ ObstructionBound R.P R.m (pointsOn A X) := by
  rw [PaperVBound,R.ambient,R.obstruction,R.minimum]
  rfl

theorem Realization.degree_bound (X : Subvar A.left) :
    PaperVDegreeBound A L X ↔ DegreeBound R.P R.m (pointsOn A X) := by
  rw [PaperVDegreeBound,R.ambient,R.dim,R.volume,R.degree,R.minimum]
  rfl

end SchemeBridge
end

