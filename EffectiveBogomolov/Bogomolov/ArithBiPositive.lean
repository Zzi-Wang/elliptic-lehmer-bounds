import Bogomolov.ArithBiGrowth
import Bogomolov.ArithRingPositive

/-! Nonnegativity of the geometric mixed degrees of coordinate series. -/
namespace Bogomolov
open Filter Module MvPolynomial
noncomputable section
variable {I J F : Type*} [Field F] [Finite I] [Finite J]
variable {Y : Type*} {P : Y → I → F} {Q : Y → J → F}

omit [Finite I] [Finite J] in
theorem gridValue_nonneg {H : Grid → ℤ} (h : ∀ᶠ k in atTop, 0 ≤ H k) :
    0 ≤ gridValue H := by
  classical
  unfold gridValue
  split
  · rename_i h'
    obtain ⟨k,h₁,h₂⟩ := (h.and h'.choose_spec).exists
    exact h₁.trans_eq h₂
  · exact le_rfl

theorem biRank_positive (P : Y → I → F) (Q : Y → J → F) : GridPositive (biRank P Q) := by
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite J
  rw [← biHilbert_rank]
  exact biHilbert_positive (biIdeal_homogeneous _ _)

theorem mixedLead_nonneg (P : Y → I → F) (Q : Y → J → F) (i j : ℕ) :
    0 ≤ mixedLead (biRank P Q) i j :=
  gridValue_nonneg (biRank_positive P Q i j)

end
end Bogomolov
