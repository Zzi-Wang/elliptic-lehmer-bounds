import Bogomolov.ArithLineIndex
import Bogomolov.ArithHorizontalVolume

/-! A relative degree discrepancy is controlled by the horizontal
volume estimate itself, with no separate slope estimate on a
possibly varying family of curves. -/
namespace Bogomolov
open Set
open scoped Pointwise
noncomputable section

variable {Y I F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    [IsAlgClosed F] [Fintype I] {R : Y → I → F} {S : Set Y} {A B : SectionFamily Y F}
    {N : ℕ} {t δ W V ρ : ℝ}

theorem SectionFamily.relative_index (ha : A.RegularOn R) (hb : B.RegularOn R)
    (hA : A.Recovers R) (hB : B.Recovers R)
    (hr : ∀ x, R x ≠ 0) (hi : @IsIrreducible Y (zariski R) S)
    (hd : dimension R S = 1) (hrho : 0 ≤ ρ)
    (hρ : |(A.degree S:ℝ) - B.degree S| ≤ ρ*((A.degree S:ℝ)+B.degree S))
    (hV : (A+B).volume S ≤ V)
    (h : A.indexValue B S + t ≤ 2*N*((A.degree S:ℝ)+B.degree S)*δ +
        |(A.degree S:ℝ)-B.degree S| * (4*(A+B).mean S+2*W)) :
    t ≤ (1+2*ρ)*V + 2*N*((A.degree S:ℝ)+B.degree S)*δ +
      2*|(A.degree S:ℝ)-B.degree S| * W := by
  have h₁ := (index_floor ha hb hi).trans hV
  have h₂ := mul_le_mul_of_nonneg_left hV hrho
  rw [volume_eq_mean (ha.add hb) (hA.add B) hr hi hd,degree_add ha hb hA hB hr hi hd,
    Int.cast_add] at h₂
  have h₃ := mul_le_mul_of_nonneg_right hρ (mean_nonneg (ha.add hb) hi)
  linarith

theorem SectionFamily.relative_index_ratio (ha : A.RegularOn R) (hb : B.RegularOn R)
    (hA : A.Recovers R) (hB : B.Recovers R)
    (hr : ∀ x, R x ≠ 0) (hi : @IsIrreducible Y (zariski R) S)
    (hd : dimension R S = 1)
    (hV : (A+B).volume S ≤ V)
    (h : A.indexValue B S + t ≤ 2*N*((A.degree S:ℝ)+B.degree S)*δ +
        |(A.degree S:ℝ)-B.degree S| * (4*(A+B).mean S+2*W)) :
    t ≤ (1+2*(|(A.degree S:ℝ)-B.degree S| / ((A.degree S:ℝ)+B.degree S)))*V +
      2*N*((A.degree S:ℝ)+B.degree S)*δ + 2*|(A.degree S:ℝ)-B.degree S| * W := by
  have hp := A.degree_pos hi.1
  have hq := B.degree_pos hi.1
  apply relative_index ha hb hA hB hr hi hd (by positivity) _ hV h
  rw [div_mul_cancel₀ _ (by positivity)]

end
end Bogomolov
