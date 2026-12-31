import Bogomolov.OrbitWeight

/-! The two signed systems on the self-product and their comparison
with a split tensor family. -/
namespace Bogomolov
open Set
open scoped Pointwise
noncomputable section
variable {Y F : Type*} [AddCommGroup Y] [Field F]

def SectionFamily.signed (A : SectionFamily Y F) (σ : Bool) :=
  if σ then A.plus else A.minus

theorem SectionFamily.signed_pair (A : SectionFamily Y F) (σ : Bool) :
    A.signed σ + A.signed (!σ) = A.plus + A.minus := by
  cases σ <;> simp [signed,add_comm]

def signedFamily (Q M : SectionFamily Y F) (σ : Bool) (a p : ℕ) :=
  a • M.signed σ + p • Q.split

def splitFamily (Q M : SectionFamily Y F) (a p : ℕ) :=
  a • M.split + p • Q.split

def reverseFamily (M N : SectionFamily Y F) (σ : Bool) (a b : ℕ) :=
  a • M.signed (!σ) + b • N.signed (!σ)

def horizontalFamily (Q M N : SectionFamily Y F) (a b d : ℕ) :=
  (3*a) • M + (2*b) • N + d • Q

variable {M N : SectionFamily Y F} (Q : SectionFamily Y F)
    (σ : Bool) (a b p q l : ℕ)

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem signed_comparison {C D : ℝ} (hM : M.Parallelogram C) (hN : N.Parallelogram D) :
    BoundedProjection
      (signedFamily Q M σ a p + splitFamily Q M a q + signedFamily Q N σ b l +
        reverseFamily M N σ a b).coords
      (horizontalFamily Q M N a b (p+q+l)).split.coords (a*C+b*D) := by
  let U := a • M.split + (p+q+l) • Q.split
  have h := ((BoundedProjection.smul hM a).add (BoundedProjection.smul hN b)).pad U
  have h₁ : signedFamily Q M σ a p + splitFamily Q M a q + signedFamily Q N σ b l +
      reverseFamily M N σ a b = a • (M.plus+M.minus) + b • (N.plus+N.minus) + U := by
    unfold signedFamily splitFamily reverseFamily U
    rw [← M.signed_pair σ,← N.signed_pair σ,smul_add,smul_add,add_smul,add_smul]
    abel
  have h₂ : (horizontalFamily Q M N a b (p+q+l)).split =
      a • (2 • M.split) + b • (2 • N.split) + U := by
    unfold horizontalFamily U
    simp only [SectionFamily.split_add,SectionFamily.split_smul,mul_smul,
      smul_comm a (2:ℕ),smul_comm b (2:ℕ)]
    rw [show (3:ℕ) = 2+1 by decide,add_smul,one_smul]
    abel
  rw [h₁,h₂]
  exact h

end
end Bogomolov

