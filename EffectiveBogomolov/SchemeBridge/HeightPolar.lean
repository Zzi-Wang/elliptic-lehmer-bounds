import SchemeBridge.HeightClass
import Mordell.Algebra.Quadratic.Parallelogram
import Mordell.Algebra.Quadratic.PolarDiagonal

/-! The coordinate limit is exactly a quadratic form. -/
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

open Faltings Bogomolov

theorem polar_height_aux {G : Type*} [AddCommGroup G] {q : G → ℝ}
    (h : ∀ x y, q (x+y) + q (x-y) = 2 • q x + 2 • q y) :
    ∃ b : G →+ G →+ ℝ, (∀ x y, b x y = b y x) ∧ ∀ x, q x = b x x / 2 := by
  obtain ⟨hs,hl,hr⟩ := polar_comm_and_add_of_add_add_sub_eq_two_nsmul h
  let b : G →+ G →+ ℝ :=
    AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (QuadraticMap.polar q x) (hr x))
      (fun x y => AddMonoidHom.ext fun z => hl x y z)
  refine ⟨b,hs,fun x => ?_⟩
  change q x = QuadraticMap.polar q x x / 2
  rw [polar_self_of_add_add_sub_eq h x,two_nsmul]
  ring

variable [IsAlgClosed K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

theorem sectionCanonical_quadratic (L : Polarization A) {k : ℕ}
    (hφ : mapPic φ.hom = k • L.pic) (m : ℕ) :
    ∃ b : Points A →+ Points A →+ ℝ, (∀ x y, b x y = b y x) ∧
      ∀ x, sectionCanonical φ m (asSection A x) = b x x / 2 := by
  obtain ⟨d,hd⟩ := exists_polarized_veronese φ L hφ
  obtain ⟨hd',⟨H⟩⟩ := hd d le_rfl
  obtain ⟨b,hs,hb⟩ := polar_height_aux
    (canonical_veronese_parallelogram hd' (coord_nonzero A φ) H.toKummerPresentation m)
  exact ⟨b,hs,fun x => (sectionCanonical_asSection φ m x).trans (hb x)⟩

end SchemeBridge
end

