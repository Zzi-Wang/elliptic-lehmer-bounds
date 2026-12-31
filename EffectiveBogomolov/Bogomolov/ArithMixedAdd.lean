import Bogomolov.ArithDegreePolynomial
import Bogomolov.ArithMixedBound

/-! Additivity of intersection against r−1 fixed powers on the
original projective variety. This also treats coincident bands. -/
namespace Bogomolov
open Finset Polynomial Set
noncomputable section
variable {Y I J Z F : Type*} [Field F] [Fintype I] [Fintype J] [Fintype Z]
    {P : Y → I → F} {Q : Y → J → F} {R : Y → Z → F} {d e r : ℕ}

theorem projectiveMixed_add (h : RegularSeries R P d) (h' : RegularSeries R Q e)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (hr : ∀ x, R x ≠ 0)
    (hi : @IsIrreducible Y (zariski R) univ) (hd : dimension R univ = r) (hr' : 0 < r) :
    projectiveMixed (diagonalSeries P Q) R 1 =
      projectiveMixed P R 1 + projectiveMixed Q R 1 := by
  let A (n : ℕ) := degreePolynomial P (diagonalSeries (seriesPower Q n) R) r
  let B (m : ℕ) := degreePolynomial Q (diagonalSeries (seriesPower P m) R) r
  let D := degreePolynomial (diagonalSeries P Q) R r
  let H (m n : ℕ) := sectionProjectiveDegree
    ((linearSeries P)^m * (linearSeries Q)^n * linearSeries R)
  have hp' (m : ℕ) (x : Y) : seriesPower P m x ≠ 0 := veronese_ne _ (hp x)
  have hq' (n : ℕ) (x : Y) : seriesPower Q n x ≠ 0 := veronese_ne _ (hq x)
  have ha (m n : ℕ) : (A n).eval (m:ℚ) = (H m n:ℚ) := by
    apply ((h.pad (hq' n)).degreePolynomial_eval hp (diagonal_nonzero (hq' n) hr)
      (((h'.power n).diagonal (RegularSeries.refl _)).irreducible hi)
      (((h'.power n).diagonal_dimension hr (hq' n) hi).trans hd) m).trans
    unfold H
    rw [linearSeries_diagonal,linearSeries_pow,mul_assoc]
  have hb (m n : ℕ) : (B m).eval (n:ℚ) = (H m n:ℚ) := by
    apply ((h'.pad (hp' m)).degreePolynomial_eval hq (diagonal_nonzero (hp' m) hr)
      (((h.power m).diagonal (RegularSeries.refl _)).irreducible hi)
      (((h.power m).diagonal_dimension hr (hp' m) hi).trans hd) n).trans
    unfold H
    rw [linearSeries_diagonal,linearSeries_pow,← mul_assoc,mul_comm ((linearSeries Q)^n)]
  have he (n : ℕ) : D.eval (n:ℚ) = (A n).eval (n:ℚ) := by
    rw [ha]
    apply ((h.diagonal h').degreePolynomial_eval (diagonal_nonzero hp hq) hr hi hd n).trans
    rw [linearSeries_diagonal,mul_pow]
  have he₁ : A 0 = degreePolynomial P R r := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
    rintro _ ⟨m,rfl⟩
    change (A 0).eval (m:ℚ) = _
    rw [ha,h.degreePolynomial_eval hp hr hi hd]
    unfold H
    rw [pow_zero,mul_one]
  have he₂ : B 0 = degreePolynomial Q R r := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
    rintro _ ⟨n,rfl⟩
    change (B 0).eval (n:ℚ) = _
    rw [hb,h'.degreePolynomial_eval hq hr hi hd]
    unfold H
    rw [pow_zero,one_mul]
  have hh := arith_diagonal_coeff A B D r (fun _ => degreePolynomial_le _ _ _)
    (fun m n => (ha m n).trans (hb m n).symm) he
  unfold D at hh
  rw [he₁,he₂,degreePolynomial_coeff _ _ hr',degreePolynomial_coeff _ _ hr',
    degreePolynomial_coeff _ _ hr',← mul_add,Nat.choose_one_right] at hh
  have he' := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hr'.ne') hh
  exact_mod_cast he'


variable [Infinite F]

def projectivePencilDegree (R : Y → Z → F) (P : Y → I → F) (Q : Y → J → F) (t : ℝ) :=
  mixedPolynomial (dimension R univ)
    (fun i => projectiveMixed (diagonalSeries P Q) R i) t

theorem projectivePencil_estimate (h : RegularSeries R P d) (h' : RegularSeries R Q e)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (hr : ∀ x, R x ≠ 0)
    (hi : @IsIrreducible Y (zariski R) univ) (hd : dimension R univ = r) (hr' : 0 < r)
    {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ projectivePencilDegree R P Q t ∧ projectivePencilDegree R P Q t ≤
      (t * (((projectiveMixed P R 1:ℝ) + projectiveMixed Q R 1) / projectiveDegree R univ) + 1)^r *
        projectiveDegree R univ := by
  have : Nonempty Y := Set.nonempty_iff_univ_nonempty.mpr hi.1
  have hu := h.diagonal h'
  have hn := diagonal_nonzero hp hq
  have hi' := (hu.diagonal (RegularSeries.refl R)).irreducible hi
  have hd' := (hu.diagonal_dimension hr hn hi).trans hd
  obtain ⟨_,hc⟩ := hu.rational
  have h₀ := projectiveMixed_right hn hr hi' hc
  have hpos := h₀.symm ▸ projectiveDegree_pos R hr hi.1
  have h₁ := projectiveMixed_majorant hn hr hi' hd' hpos ht
  rw [h₀,projectiveMixed_add h h' hp hq hr hi hd hr',Int.cast_add] at h₁
  rw [projectivePencilDegree,hd]
  refine ⟨?_,h₁⟩
  apply sum_nonneg
  intro i _
  exact mul_nonneg (by positivity) (by dsimp only;exact_mod_cast projectiveMixed_nonneg (diagonalSeries P Q) R i)

omit [Infinite F] in
theorem projectivePencil_realization (h : RegularSeries R P d) (h' : RegularSeries R Q e)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (hr : ∀ x, R x ≠ 0)
    (hi : @IsIrreducible Y (zariski R) univ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    projectivePencilDegree R P Q ((a:ℝ)/b) =
      (projectiveDegree (scaledDiagonal (diagonalSeries P Q) R a b) univ:ℝ) /
        (b:ℝ)^dimension R univ := by
  have hu := h.diagonal h'
  have hn := diagonal_nonzero hp hq
  have hi' := (hu.diagonal (RegularSeries.refl R)).irreducible hi
  rw [projectivePencilDegree,scaledDiagonal_formula hn hr hi' ha hb,
    hu.diagonal_dimension hr hn hi,mul_div_cancel_left₀ _ (by positivity)]

end
end Bogomolov
