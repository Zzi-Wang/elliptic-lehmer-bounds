import Bogomolov.ArithGaugeFamily

/-! Superadditivity of normalized means on embedded curves.
The proof uses only the already established volume index bound. -/
namespace Bogomolov
open Set
open scoped Pointwise
noncomputable section

variable {Y I F : Type*} [Field F] [Fintype I] {R : Y → I → F}
    {S : Set Y} {A B : SectionFamily Y F}

theorem SectionFamily.degree_add (ha : A.RegularOn R) (hb : B.RegularOn R)
    (hA : A.Recovers R) (hB : B.Recovers R)
    (hr : ∀ x, R x ≠ 0) (hi : @IsIrreducible Y (zariski R) S)
    (hd : dimension R S = 1) : (A+B).degree S = A.degree S + B.degree S := by
  rw [← trace_curve (ha.add hb) (hA.add B) hr hi hd,← trace_curve ha hA hr hi hd,
    ← trace_curve hb hB hr hi hd,trace_add ha hb hr hi (by omega)]

theorem SectionFamily.degree_smul (ha : A.RegularOn R) (hA : A.Recovers R)
    (hr : ∀ x, R x ≠ 0) (hi : @IsIrreducible Y (zariski R) S)
    (hd : dimension R S = 1) {n : ℕ} (hn : 0 < n) :
    (n • A).degree S = n*A.degree S := by
  rw [← trace_curve (ha.smul n) (hA.smul hn) hr hi hd,← trace_curve ha hA hr hi hd,
    trace_smul ha hr hi (by omega)]

variable [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]

theorem SectionFamily.mean_nonneg (ha : A.RegularOn R) (hi : @IsIrreducible Y (zariski R) S) :
    0 ≤ A.mean S :=
  projectiveMean_nonneg (P := arith_slice A.coords S) (fun _ => A.nonzero _)
    (arith_restrict_integral (ha.integral hi))

theorem SectionFamily.volume_eq_mean (ha : A.RegularOn R) (hA : A.Recovers R)
    (hr : ∀ x, R x ≠ 0) (hi : @IsIrreducible Y (zariski R) S)
    (hd : dimension R S = 1) : A.volume S = 2 * A.degree S * A.mean S := by
  rw [volume,locusVolume_formula A.nonzero (ha.integral hi),hA.dimension ha hr hi,hd,
    Nat.cast_one,one_add_one_eq_two]
  rfl

theorem SectionFamily.mean_add (ha : A.RegularOn R) (hb : B.RegularOn R)
    (hA : A.Recovers R) (hB : B.Recovers R)
    (hr : ∀ x, R x ≠ 0) (hi : @IsIrreducible Y (zariski R) S)
    (hd : dimension R S = 1) :
    A.mean S + B.mean S ≤ (A+B).mean S := by
  have h := index_bound ha hb hA hB hr hi hd
  rw [indexValue,volume_eq_mean ha hA hr hi hd,volume_eq_mean hb hB hr hi hd,
    volume_eq_mean (ha.add hb) (hA.add B) hr hi hd,degree_add ha hb hA hB hr hi hd,
    Int.cast_add] at h
  have hp := A.degree_pos hi.1
  have hq := B.degree_pos hi.1
  apply le_of_mul_le_mul_left _ (show 0 < (A.degree S:ℝ)+B.degree S by positivity)
  linarith

theorem SectionFamily.mean_smul (ha : A.RegularOn R) (hA : A.Recovers R)
    (hr : ∀ x, R x ≠ 0) (hi : @IsIrreducible Y (zariski R) S)
    (hd : dimension R S = 1) {n : ℕ} (hn : 0 < n) :
    (n • A).mean S = n*A.mean S := by
  have h := volume_smul (ha.integral hi) hn
  rw [hA.dimension ha hr hi,hd,volume_eq_mean (ha.smul n) (hA.smul hn) hr hi hd,
    volume_eq_mean ha hA hr hi hd,degree_smul ha hA hr hi hd hn,Int.cast_mul,
    Int.cast_natCast,show 1+1=2 by rfl] at h
  have hp := A.degree_pos hi.1
  apply mul_left_cancel₀ (show (n:ℝ)*A.degree S ≠ 0 by positivity)
  linarith

end
end Bogomolov
