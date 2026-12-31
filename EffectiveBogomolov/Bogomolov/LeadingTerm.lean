import Bogomolov.Krull

/-! Comparison with the factorial-normalized leading term of the rational
Hilbert polynomial, in the form used by asymptotic Riemann-Roch. -/
open Module Filter Polynomial
namespace Bogomolov
noncomputable section

theorem diff_rational {h : ℕ → ℤ} {P : ℚ → ℚ}
    (hP : ∀ᶠ n in atTop, (h n : ℚ) = P n) (d : ℕ) :
    ∀ᶠ n in atTop, (diff d h n : ℚ) = ((fwdDiff (1:ℚ))^[d] P) n := by
  induction d with
  | zero => exact hP
  | succ d ih =>
    obtain ⟨N,hN⟩ := eventually_atTop.1 ih
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [diff_succ,Int.cast_sub,hN _ hn,hN (n+1) (by omega),
      Function.iterate_succ_apply',fwdDiff,Nat.cast_add,Nat.cast_one]

theorem eventual_top_difference {h : ℕ → ℤ} {d : ℕ} {D : ℤ} {P : Polynomial ℚ}
    (hp : P.degree < (d : WithBot ℕ))
    (he : ∀ᶠ n : ℕ in atTop, (h n : ℚ) =
      (D : ℚ) / d.factorial * (n:ℚ)^d + P.eval (n:ℚ)) :
    ∀ᶠ n : ℕ in atTop, diff d h n = D := by
  have hq : (fwdDiff (1:ℚ))^[d] P.eval = 0 := by
    by_cases hz : P = 0
    · subst P
      have ht : (Polynomial.eval · (0 : Polynomial ℚ)) = 0 := funext fun _ => eval_zero
      rw [ht]
      funext z
      simp [fwdDiff_iter_eq_sum_shift]
    · apply Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
      rw [Polynomial.degree_eq_natDegree hz] at hp
      exact WithBot.coe_lt_coe.mp hp
  let u : ℚ → ℚ := fun x => x^d
  let c : ℚ := (D:ℚ)/d.factorial
  have hs := diff_rational (h := h) (P := c • u + P.eval) he d
  filter_upwards [hs] with n hn
  rw [fwdDiff_iter_add,fwdDiff_iter_const_smul,hq,add_zero] at hn
  have hu : (fwdDiff (1:ℚ))^[d] u = (d.factorial : ℚ → ℚ) :=
    fwdDiff_iter_eq_factorial
  rw [hu,Pi.smul_apply,smul_eq_mul] at hn
  have hc : c * (d.factorial:ℚ) = (D:ℚ) := div_mul_cancel₀ _ (by positivity)
  change (diff d h n : ℚ) = c*(d.factorial:ℚ) at hn
  exact_mod_cast hn.trans hc

theorem projectiveDegree_of_asymptotic {A I F : Type*} [Field F] [Finite I]
    (P : A → I → F) (S : Set A) {d : ℕ} (hd : dimension P S = d)
    {D : ℤ} {f : Polynomial ℚ} (hf : f.degree < (d : WithBot ℕ))
    (he : ∀ᶠ n : ℕ in atTop, (hilbert (locusIdeal P S) n : ℚ) =
      (D:ℚ) / d.factorial * (n:ℚ)^d + f.eval (n:ℚ)) :
    projectiveDegree P S = D := by
  have h := (hilbert_numerical (locus_homogeneous P S)).degree
  unfold dimension at hd
  rw [hd] at h
  obtain ⟨n,h₁,h₂⟩ := (h.and (eventual_top_difference hf he)).exists
  exact h₁.symm.trans h₂

end
end Bogomolov
