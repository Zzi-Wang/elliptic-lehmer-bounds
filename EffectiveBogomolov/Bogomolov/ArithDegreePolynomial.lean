import Bogomolov.ArithRegularSeries
import Bogomolov.ArithBiMixed
import Bogomolov.ArithPolynomial

/-! The projective degree polynomial in a variable tensor power.
The extension to degree zero uses the rational map on the base. -/
namespace Bogomolov
open Set Filter Module Polynomial Finset
noncomputable section
variable {Y I J Z F : Type*} [Field F]

def sectionProjectiveDegree (U : Submodule F (Y → F)) :=
  degreeOf (fun n => (finrank F ↥(U^n : Submodule F (Y → F)):ℤ))

def degreePolynomial (P : Y → I → F) (Q : Y → J → F) (r : ℕ) : ℚ[X] :=
  ∑ i ∈ range (r+1), C ((r.choose i:ℚ) * projectiveMixed P Q i) * X^i

variable {P : Y → I → F} {Q : Y → J → F} {r : ℕ}

theorem degreePolynomial_le (P : Y → I → F) (Q : Y → J → F) (r : ℕ) :
    (degreePolynomial P Q r).degree ≤ r := by
  apply (Polynomial.degree_sum_le _ _).trans
  exact Finset.sup_le fun i hi => (Polynomial.degree_C_mul_X_pow_le i _).trans
    (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi))

theorem degreePolynomial_coeff (P : Y → I → F) (Q : Y → J → F) {i : ℕ} (hi : i ≤ r) :
    (degreePolynomial P Q r).coeff i = (r.choose i:ℚ) * projectiveMixed P Q i := by
  simp only [degreePolynomial,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow]
  exact sum_ite_eq_of_mem _ i (fun j => (r.choose j:ℚ) * projectiveMixed P Q j)
    (mem_range.mpr (by omega))

variable [Fintype I] [Fintype J]

omit [Fintype J] in
theorem sectionProjectiveDegree_eq (P : Y → I → F) :
    sectionProjectiveDegree (linearSeries P) = projectiveDegree P univ := by
  apply congrArg degreeOf
  funext n
  rw [← powerRank_hilbert,powerRank_series]

theorem degreePolynomial_positive (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ)
    (hr : dimension (diagonalSeries P Q) univ = r) {a : ℕ} (ha : 0 < a) :
    (degreePolynomial P Q r).eval (a:ℚ) =
      (sectionProjectiveDegree ((linearSeries P)^a * linearSeries Q):ℚ) := by
  have he : linearSeries (scaledDiagonal P Q a 1) = (linearSeries P)^a * linearSeries Q := by
    rw [scaledDiagonal,linearSeries_diagonal,linearSeries_pow,linearSeries_pow,pow_one]
  rw [← he,sectionProjectiveDegree_eq,scaledDiagonal_degree hp hq hi ha Nat.one_pos,hr,
    gridLead,degreePolynomial,eval_finsetSum]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul,eval_C,eval_pow,eval_X,projectiveMixed,hr]
  simp only [one_pow,mul_one]
  ring

theorem RegularSeries.degreePolynomial_eval {d : ℕ} (h : RegularSeries Q P d)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski Q) univ) (hr : dimension Q univ = r) (a : ℕ) :
    (degreePolynomial P Q r).eval (a:ℚ) =
      (sectionProjectiveDegree ((linearSeries P)^a * linearSeries Q):ℚ) := by
  have : Nonempty Y := Set.nonempty_iff_univ_nonempty.mpr hi.1
  have h' := (h.diagonal (RegularSeries.refl _)).irreducible hi
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · obtain ⟨c,hc⟩ := h.rational
    rw [Nat.cast_zero,← Polynomial.coeff_zero_eq_eval_zero,degreePolynomial_coeff _ _ (Nat.zero_le _),
      Nat.choose_zero_right,Nat.cast_one,one_mul,projectiveMixed_right hp hq h' hc,pow_zero,
      one_mul,sectionProjectiveDegree_eq]
  · exact degreePolynomial_positive hp hq h' ((h.diagonal_dimension hq hp hi).trans hr) ha

end
end Bogomolov
