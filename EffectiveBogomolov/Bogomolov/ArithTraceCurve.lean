import Bogomolov.ArithFlagEstimate
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Optimizing the auxiliary power in the flag estimate, retaining
a factor of the first mixed degree. -/
namespace Bogomolov
open Set Real
noncomputable section

theorem arith_trace_power {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) :
    (x+n*x)^n ≤ 3 * ((n:ℝ)*x)^n := by
  have h₁ : (1/(n:ℝ)+1)^n ≤ 3 := by
    apply (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1/(n:ℝ))) n).trans
    rw [← Real.exp_natCast_mul,mul_div_cancel₀ _ (by positivity)]
    exact Real.exp_one_lt_three.le
  rw [show x+n*x = (1/(n:ℝ)+1)*(n*x) by field_simp,mul_pow]
  exact mul_le_mul_of_nonneg_right h₁ (by positivity)

theorem arith_trace_choose (k : ℕ) :
    2*((1+k+1).choose k:ℝ) = ((1+k:ℕ):ℝ)*(((1+k:ℕ):ℝ)+1) := by
  have h := Nat.choose_mul_succ_eq (1+k) k
  rw [Nat.add_comm 1 k,Nat.choose_succ_self_right,show k+1+1-k=2 by omega] at h
  rw [Nat.add_comm 1 k,mul_comm (2:ℝ)]
  exact_mod_cast h.symm

theorem arith_trace_optimization {k : ℕ} {m D E H K V : ℝ}
    (hm : 0 ≤ m) (hD : 0 < D) (hE : 0 < E) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (h : ((1+k+1).choose k:ℝ) * (((1+k:ℕ):ℝ)*E)^k * (D^(1+1)*V) ≤
      m * ((((1+k:ℕ):ℝ)+1) * ((D*E/D+((1+k:ℕ):ℝ)*E)^(1+k)*D) *
        (D*H+((1+k:ℕ):ℝ)*E*K))) :
    V ≤ 6*m*E*(H + ((1+k:ℕ):ℝ)*E/D*K) := by
  rw [mul_div_cancel_left₀ _ hD.ne'] at h
  have hp := arith_trace_power hE.le (show 0 < 1+k by omega)
  have h₁ := h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hp hD.le) (by positivity)) (by positivity)) hm)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ 2 by norm_num)
  rw [← mul_assoc,← mul_assoc,← mul_assoc,arith_trace_choose,
    pow_add (((1+k:ℕ):ℝ)*E) 1 k,pow_one] at h₂
  field_simp at h₂ ⊢
  apply le_of_mul_le_mul_left _ hD
  rw [show 1+1=2 by rfl,sq] at h₂
  linarith only [h₂]

variable {Y I J F : Type*} [Field F] [Fintype I] [Fintype J]
    [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    {P : Y → I → F} {Q : Y → J → F} {S T : Set Y}
    {e k m : ℕ} {c H K : ℝ} {D : Set S}

theorem SparseFlag.trace_curve (hl : SparseFlag Q S T k m c) (h : RegularSeries Q P e)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0) (hc : projectivelyClosed Q)
    (hr : dimension Q S = 1+k) (ht : dimension P T = 1)
    (hE : 0 < firstDegree P Q S)
    (hd : @Dense S (subZariski Q S) D)
    (hD : ∀ x ∈ D, absHeight (P x) ≤ H ∧ absHeight (Q x) ≤ K) :
    locusVolume P T ≤ 6*m*firstDegree P Q S *
      (H + ((1+k:ℕ):ℝ)*firstDegree P Q S/projectiveDegree Q S*(K+c)) := by
  have : Nonempty S := hl.flag.start_integral.1.to_subtype
  obtain ⟨x,hx⟩ := @Dense.nonempty S (subZariski Q S) D _ hd
  have hH := (absHeight_nonneg _).trans (hD x hx).1
  have hK := (absHeight_nonneg _).trans (hD x hx).2
  have h₀ := projectiveDegree_pos Q hq hl.flag.start_integral.1
  have h₁ := hl.trace_bound h hp hq hc hr ht (show 0 < (projectiveDegree Q S).toNat by omega)
    (Nat.mul_pos (show 0 < 1+k by omega) (show 0 < (firstDegree P Q S).toNat by omega)) hd hD
  have h₂ (x : ℤ) (hx : 0 < x) : (x.toNat:ℝ) = x := by exact_mod_cast Int.toNat_of_nonneg hx.le
  rw [Nat.cast_mul,h₂ _ h₀,h₂ _ hE] at h₁
  exact arith_trace_optimization (Nat.cast_nonneg _) (by positivity) (by positivity)
    hH (add_nonneg hK hl.cost_nonneg) h₁

end
end Bogomolov
