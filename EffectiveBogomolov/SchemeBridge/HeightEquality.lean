import SchemeBridge.Statement
import Mordell.NeronTate.Uniqueness

/-! Independence of the projective presentation and comparison of
essential minima. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Picard
open scoped MonoidalCategory MonObj
noncomputable section
universe u
namespace SchemeBridge
open CategoryTheory.CartesianMonoidalCategory
attribute [local instance] pointGroup
variable {K : Type u} [Field K] {A : Over (Spec (.of K))}
    [GrpObj A] [IsAbelianVariety K A] [IsProjectiveVariety K A.hom]
    {n : ℕ} (φ : Faltings.ProjectiveEmbedding A.hom n)

open Bogomolov
variable [IsAlgClosed K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (L : Polarization A) {k : ℕ}

omit [IsProjectiveVariety K A.hom] in
theorem Polarization.height_unique (h : Points A → ℝ)
    (hh : Faltings.IsNeronTateHeight A L.rational (h ∘ (asSection A).symm)) :
    h = L.height := by
  have he := hh.unique L.height_spec
  funext x
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrFun he (asSection A x)

theorem coord_height_eq (hk : 0 < k) (hφ : mapPic φ.hom = k • L.pic) :
    L.height = canonical (coord A φ) (k*L.denominator) :=
  (L.height_unique _ (sectionCanonical_neronTate L φ hk hφ)).symm

theorem coord_minimum_eq (hk : 0 < k) (hφ : mapPic φ.hom = k • L.pic)
    (X : Subvar A.left) :
    L.minimum X = minimumHeight (coord A φ) (k*L.denominator) (pointsOn A X) := by
  rw [Polarization.minimum,coord_height_eq φ L hk hφ]
  exact minimum_eq_coord A φ _ X

end SchemeBridge
end

