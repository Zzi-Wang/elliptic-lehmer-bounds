import Bogomolov.ArithHilbertAsymptotic
import Bogomolov.ArithCut
import Bogomolov.ArithCurveLimit

/-! Comparing leading coefficients under a fixed-step lower
difference estimate without assuming a polynomial expansion. -/
namespace Bogomolov
open Filter Topology
noncomputable section

theorem arith_power_step (r d : ℕ) :
    Tendsto (fun n : ℕ => (((n+d:ℕ):ℝ)^(r+1) - (n:ℝ)^(r+1)) / (n:ℝ)^r) atTop
      (𝓝 ((d:ℝ)*(r+1))) := by
  let f := fun n : ℕ => (n:ℤ)^(r+1)
  have h : ∀ᶠ n in atTop, diff r (fun n => f (n+d)-f n) n = d * ((r+1).factorial:ℤ) := by
    have h₀ := arith_cut_diff (G := fun n => f n - f (n-d))
      (arith_monomial_leading (r+1)) (d := d)
      (Eventually.of_forall fun n => by simp [f])
    filter_upwards [(tendsto_add_atTop_nat d).eventually h₀] with n hn
    rw [← diff_shift] at hn
    simpa only [Nat.add_sub_cancel] using hn
  have he := arith_numerical_asymptotic h
  have h₁ : (((d:ℤ) * ((r+1).factorial:ℤ)):ℝ) / r.factorial = d * ((r:ℝ)+1) := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  rw [Int.cast_mul,h₁] at he
  simpa only [f,Int.cast_sub,Int.cast_pow,Int.cast_natCast] using he

theorem arith_shift_growth {r : ℕ} {a : ℝ} {u : ℕ → ℝ}
    (h : Tendsto (fun n => u n / (n:ℝ)^r) atTop (𝓝 a)) (d : ℕ) :
    Tendsto (fun n => u (n+d) / (n:ℝ)^r) atTop (𝓝 a) := by
  have h₁ := (arith_const_div d).const_add (1:ℝ)
  rw [add_zero] at h₁
  have h₂ := (h.comp (tendsto_add_atTop_nat d)).mul (h₁.pow r)
  rw [one_pow,mul_one] at h₂
  apply h₂.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,Nat.cast_add]
  field_simp
  rw [div_pow]
  field_simp

theorem arith_positive_growth {r d : ℕ} {a : ℝ} {u : ℕ → ℝ}
    (h : Tendsto (fun n => u n / (n:ℝ)^(r+1)) atTop (𝓝 a))
    (hd : 0 < d) (he : ∀ᶠ n in atTop, u n ≤ u (n+d)) : 0 ≤ a := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  have h₁ (k : ℕ) : u N ≤ u (N+k*d) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact ih.trans (hN _ (by omega))
  have h₂ : Tendsto (fun n => N+n*d) atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.le_mul_of_pos_right n hd).trans (Nat.le_add_left _ _))
      tendsto_id
  have h₃ : Tendsto (fun n : ℕ => u N / (n:ℝ)^(r+1)) atTop (𝓝 0) :=
    (arith_const_div (u N)).comp (show Tendsto (fun n : ℕ => n^(r+1)) atTop atTop from
      tendsto_atTop_mono (fun n => Nat.le_self_pow (Nat.succ_ne_zero _) _) tendsto_id)
      |>.congr' (Eventually.of_forall fun n => by simp)
  exact le_of_tendsto_of_tendsto' (h₃.comp h₂) (h.comp h₂) fun n =>
    div_le_div_of_nonneg_right (h₁ n) (by positivity)

theorem arith_difference_bound {r d : ℕ} {a b : ℝ} {u v : ℕ → ℝ}
    (hu : Tendsto (fun n => u n / (n:ℝ)^(r+1)) atTop (𝓝 a))
    (hv : Tendsto (fun n => v n / (n:ℝ)^r) atTop (𝓝 b))
    (hd : 0 < d) (he : ∀ᶠ n in atTop, v n ≤ u (n+d)-u n) :
    b ≤ d*((r:ℝ)+1)*a := by
  by_contra! hl
  have h₀ : (0:ℝ) < d*((r:ℝ)+1) := by positivity
  obtain ⟨c,hc,hc'⟩ := exists_between ((lt_div_iff₀' h₀).mpr hl)
  have h₁ := ((arith_power_step r d).mul_const c).eventually_lt hv ((lt_div_iff₀' h₀).mp hc')
  have h₂ : Tendsto (fun n : ℕ => (u n - (n:ℝ)^(r+1)*c) / (n:ℝ)^(r+1)) atTop (𝓝 (a-c)) := by
    apply (hu.sub_const c).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [sub_div,mul_div_cancel_left₀ _ (by positivity)]
  apply (sub_neg.mpr hc).not_ge
  apply arith_positive_growth h₂ hd
  filter_upwards [he,h₁,eventually_gt_atTop 0] with n hn hn' hn₀
  rw [div_mul_eq_mul_div] at hn'
  have hle := (div_lt_div_iff_of_pos_right (by positivity : 0 < (n:ℝ)^r)).mp hn'
  linarith

end
end Bogomolov
