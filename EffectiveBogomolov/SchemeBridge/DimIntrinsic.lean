import SchemeBridge.Polarization
import StacksFrontier.AlgebraicGeometry.Chow.FieldSituation.Base
import StacksFrontier.AlgebraicGeometry.Chow.Setup.JacobsonDimension
import StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.Codimension

/-! Over a field the cycle dimension of an integral scheme agrees with
its topological dimension. This uses the generic point directly. -/
open CategoryTheory AlgebraicGeometry Stacks.Chow TopologicalSpace
open scoped ENat
noncomputable section
universe u
namespace SchemeBridge
variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    [LocallyOfFiniteType p] [IsIntegral X]

def dim (X : Scheme.{u}) : ℕ := ((topologicalKrullDim X).unbotD 0).toNat

theorem dim_of_equal {X : Scheme.{u}} {d : ℕ} (h : topologicalKrullDim X = d) :
    dim X = d := by
  simp [dim,h]

include p in
theorem dim_cast : topologicalKrullDim X = dim X := by
  have : JacobsonSpace (fieldChowSituation K).S := inferInstanceAs (JacobsonSpace (Spec (.of K)))
  have hd := topologicalKrullDim_eq_relativeDimension_toNat (fieldChowSituation K)
    (fun _ _ => rfl) p (𝟙 X) (genericPoint X) (genericPoint_spec X)
  rw [dim_of_equal hd]
  exact hd

theorem delta_dimension :
    schemeDeltaDimension (fieldChowSituation K) p = ((dim X:ℤ) : EInt) := by
  have : JacobsonSpace (fieldChowSituation K).S := inferInstanceAs (JacobsonSpace (Spec (.of K)))
  rw [schemeDeltaDimension_eq_genericPoint]
  have hd := topologicalKrullDim_eq_relativeDimension_toNat (fieldChowSituation K)
    (fun _ _ => rfl) p (𝟙 X) (genericPoint X) (genericPoint_spec X)
  have he : dim X = (relativeDimension (fieldChowSituation K).dimensionFunction p
      (genericPoint X)).toNat := dim_of_equal hd
  rw [he,Int.toNat_of_nonneg (relativeDimension_nonneg (fieldChowSituation K)
    (fun _ _ => rfl) p (genericPoint X))]

variable (A : Over (Spec (.of K))) [GrpObj A] [IsAbelianVariety K A]

theorem abelian_integral : AlgebraicGeometry.IsIntegral A.left :=
  (inferInstance : IsVariety K A.hom).toIsIntegral

theorem dim_ambient : topologicalKrullDim A.left = dim A.left := by
  have := abelian_integral A
  exact dim_cast A.hom

theorem dim_subscheme (Z : Subvar A.left) :
    topologicalKrullDim Z.val.subscheme = dim Z.val.subscheme := by
  have := Z.prop
  exact dim_cast (Z.val.subschemeι ≫ A.hom)

end SchemeBridge
end
