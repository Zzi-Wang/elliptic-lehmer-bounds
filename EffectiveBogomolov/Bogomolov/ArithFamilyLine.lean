import Bogomolov.ArithFamilyMean
import Bogomolov.ArithTelescope

/-! The finite line of embedded curves between two systems of
sections. These computations use homogeneity of the volume. -/
namespace Bogomolov
open Set
open scoped Pointwise
noncomputable section

variable {Y I F : Type*} [Field F] [Fintype I] {R : Y → I → F}
    {S : Set Y} {A B : SectionFamily Y F} {N i : ℕ}

def SectionFamily.line (A B : SectionFamily Y F) (N i : ℕ) :=
  i • A + (2*N-i) • B

omit [Fintype I] in
theorem SectionFamily.line_regular (ha : A.RegularOn R) (hb : B.RegularOn R) (N i : ℕ) :
    (A.line B N i).RegularOn R :=
  (ha.smul _).add (hb.smul _)

omit [Fintype I] in
theorem SectionFamily.line_recovers (hA : A.Recovers R) (hB : B.Recovers R)
    (hn : 0 < N) (i : ℕ) : (A.line B N i).Recovers R := by
  unfold line
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · rw [zero_smul,zero_add]
    exact hB.smul (by omega)
  · exact (hA.smul hi).add _

theorem SectionFamily.line_complement (A B : SectionFamily Y F) (hi : i ≤ 2*N) :
    A.line B N i + A.line B N (2*N-i) = (2*N) • (A+B) := by
  unfold line
  rw [Nat.sub_sub_self hi,add_add_add_comm,← add_smul,← add_smul,
    Nat.add_sub_of_le hi,Nat.sub_add_cancel hi,smul_add]

theorem SectionFamily.line_middle (A B : SectionFamily Y F) (N : ℕ) :
    A.line B N N = N • (A+B) := by
  rw [line,two_mul,Nat.add_sub_cancel,smul_add]

theorem SectionFamily.line_triple (A B : SectionFamily Y F) (hi : i+2 ≤ 2*N) :
    A.line B N (i+2) + A.line B N i = 2 • A.line B N (i+1) := by
  unfold line
  rw [add_add_add_comm,← add_smul,← add_smul,smul_add,← mul_smul,← mul_smul]
  rw [show i+2+i = 2*(i+1) by omega,
    show 2*N-(i+2)+(2*N-i) = 2*(2*N-(i+1)) by omega]

theorem SectionFamily.line_degree (ha : A.RegularOn R) (hb : B.RegularOn R)
    (hA : A.Recovers R) (hB : B.Recovers R)
    (hr : ∀ x, R x ≠ 0) (hi : @IsIrreducible Y (zariski R) S)
    (hd : dimension R S = 1) (hn : 0 < N) (i : ℕ) :
    (A.line B N i).degree S = i*A.degree S + (2*N-i:ℕ)*B.degree S := by
  rw [← trace_curve (line_regular ha hb _ _) (line_recovers hA hB hn i) hr hi hd,
    line,trace_add (ha.smul _) (hb.smul _) hr hi (by omega),
    trace_smul ha hr hi (by omega),trace_smul hb hr hi (by omega),
    trace_curve ha hA hr hi hd,trace_curve hb hB hr hi hd]

variable [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]

theorem SectionFamily.line_mean_bound (ha : A.RegularOn R) (hb : B.RegularOn R)
    (hA : A.Recovers R) (hB : B.Recovers R)
    (hr : ∀ x, R x ≠ 0) (hi : @IsIrreducible Y (zariski R) S)
    (hd : dimension R S = 1) (hn : 0 < N) (hi' : i ≤ 2*N) :
    0 ≤ (A.line B N i).mean S ∧ (A.line B N i).mean S ≤ 2*N*(A+B).mean S := by
  have h₁ := line_regular ha hb N
  have h₂ := line_recovers hA hB hn
  have he := mean_add (h₁ i) (h₁ (2*N-i)) (h₂ i) (h₂ (2*N-i)) hr hi hd
  rw [line_complement A B hi',mean_smul (ha.add hb) (hA.add B) hr hi hd
    (show 0 < 2*N by omega),Nat.cast_mul,Nat.cast_ofNat] at he
  exact ⟨mean_nonneg (h₁ i) hi,
    (le_add_of_nonneg_right (mean_nonneg (h₁ (2*N-i)) hi)).trans he⟩

theorem SectionFamily.line_endpoint (ha : A.RegularOn R) (hb : B.RegularOn R)
    (hA : A.Recovers R) (hB : B.Recovers R)
    (hr : ∀ x, R x ≠ 0) (hi : @IsIrreducible Y (zariski R) S)
    (hd : dimension R S = 1) (hn : 0 < N) :
    2*(A.line B N (2*N)).volume S + 2*(A.line B N 0).volume S -
      4*(A.line B N N).volume S = 4*(N:ℝ)^2 * A.indexValue B S := by
  have h₁ : A.line B N (2*N) = (2*N) • A := by simp [line]
  have h₂ : A.line B N 0 = (2*N) • B := by simp [line]
  rw [h₁,h₂,line_middle,volume_smul (ha.integral hi) (show 0 < 2*N by omega),
    volume_smul (hb.integral hi) (show 0 < 2*N by omega),
    volume_smul ((ha.add hb).integral hi) hn,hA.dimension ha hr hi,
    hB.dimension hb hr hi,(hA.add B).dimension (ha.add hb) hr hi,hd,indexValue,
    Nat.cast_mul,Nat.cast_ofNat,show 1+1=2 by rfl]
  ring

theorem SectionFamily.line_value (ha : A.RegularOn R) (hb : B.RegularOn R)
    (hA : A.Recovers R) (hB : B.Recovers R)
    (hr : ∀ x, R x ≠ 0) (hi : @IsIrreducible Y (zariski R) S)
    (hd : dimension R S = 1) (hn : 0 < N) (ht : i+2 ≤ 2*N) :
    (A.line B N (i+2)).indexValue (A.line B N i) S =
      2*(A.line B N (i+2)).volume S + 2*(A.line B N i).volume S -
        4*(A.line B N (i+1)).volume S := by
  have h₁ := line_regular ha hb N (i+1)
  have h₂ := line_recovers hA hB hn (i+1)
  rw [indexValue,line_triple A B ht,volume_smul (h₁.integral hi) (show 0 < 2 by decide),
    h₂.dimension h₁ hr hi,hd]
  norm_num

end
end Bogomolov
