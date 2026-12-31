import Bogomolov.SelfProduct
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum

/-! The mixed degree and height estimates of §2. -/
namespace Bogomolov
open Real
noncomputable section

/-- Log concavity is applied to a positive perturbation of the
polarization. The numerical inequalities pass to limits afterwards. -/
theorem mixed_ratio_step {r : ℕ} (d : ℕ → ℝ)
    (pos : ∀ k, k ≤ r → 0 < d k)
    (lc : ∀ k, k+2 ≤ r → d k * d (k+2) ≤ d (k+1)^2)
    (k : ℕ) (hk : k+1 ≤ r) : d (k+1) / d k ≤ d 1 / d 0 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have h := lc k hk
    have hl : d (k+2) / d (k+1) ≤ d (k+1) / d k := by
      rw [div_le_div_iff₀ (pos _ (by omega)) (pos _ (by omega))]
      linarith
    exact hl.trans (ih (by omega))

theorem mixed_ratio_pow {r : ℕ} (d : ℕ → ℝ)
    (pos : ∀ k, k ≤ r → 0 < d k)
    (lc : ∀ k, k+2 ≤ r → d k * d (k+2) ≤ d (k+1)^2)
    (k : ℕ) (hk : k ≤ r) :
    d k ≤ (d 1 / d 0)^k * d 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mixed_ratio_step d pos lc k hk
    have h' := (div_le_iff₀ (pos k (by omega))).mp h
    rw [pow_succ',mul_assoc]
    exact h'.trans (mul_le_mul_of_nonneg_left (ih (by omega))
      (div_pos (pos 1 (by omega)) (pos 0 (by omega))).le)

def mixedPolynomial (r : ℕ) (d : ℕ → ℝ) (t : ℝ) :=
  ∑ k ∈ Finset.range (r+1), (r.choose k : ℝ) * t^k * d k

theorem mixed_polynomial_bound {r : ℕ} (hr : 0 < r) (d : ℕ → ℝ)
    (pos : ∀ k, k ≤ r → 0 < d k)
    (lc : ∀ k, k+2 ≤ r → d k * d (k+1+1) ≤ d (k+1)^2)
    {t : ℝ} (ht : 0 ≤ t) (trace : t * d 1 / d 0 ≤ 2 / r) :
    mixedPolynomial r d t ≤ Real.exp 2 * d 0 := by
  have hd := pos 0 (Nat.zero_le _)
  have he := Real.add_one_le_exp (2/(r:ℝ))
  have h1 : t * (d 1 / d 0) + 1 ≤ Real.exp (2/r) := by rw [mul_div_assoc] at trace; linarith
  calc
    _ ≤ ∑ k ∈ Finset.range (r+1),
        (r.choose k : ℝ) * t^k * ((d 1 / d 0)^k * d 0) := by
      refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
        (mixed_ratio_pow d pos lc k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))) (by positivity)
    _ = (t * (d 1 / d 0) + 1)^r * d 0 := by
      rw [add_pow,Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow,one_pow]
      ring
    _ ≤ Real.exp (2/r)^r * d 0 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (by have := pos 1 hr; positivity) h1 r) hd.le
    _ = _ := by rw [← Real.exp_natCast_mul,show (r:ℝ)*(2/r) = 2 by field_simp]

theorem mixed_height_bound {g u v D μ h H D' : ℝ} {r : ℕ}
    (hg : 1 ≤ g) (hv : 0 < v) (hv1 : v ≤ 1) (hm : 0 ≤ μ)
    (hr : (r:ℝ)+1 ≤ g) (hD : 0 < D) (hd : 0 ≤ D')
    (degree : D' ≤ Real.exp 2 * D)
    (t : u = 1/(g*v)) (low : u^2*h ≤ H)
    (fund : H ≤ ((r:ℝ)+1)*D'*(1+2*u)*μ) :
    h ≤ (24*g^3)*v*D*μ := by
  have hgp : 0 < g := by linarith
  have hu : 0 < u := by rw [t]; positivity
  have h1 : 1+2*u ≤ 3/v := by
    have hu' : u ≤ 1/v := by rw [t]; gcongr; nlinarith
    have hv' : 1 ≤ 1/v := by rw [one_le_div hv]; exact hv1
    rw [show 3/v = 3*(1/v) by ring]
    linarith
  have h2 : Real.exp 2 ≤ 8 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    have hh := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos 1]
  have hb : H ≤ g*(8*D)*(3/v)*μ := by
    apply fund.trans
    have hd' := degree.trans (mul_le_mul_of_nonneg_right h2 hD.le)
    gcongr
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hu)
  exact (low.trans hb).trans (le_of_eq (by rw [t];field_simp; ring))

end
end Bogomolov
