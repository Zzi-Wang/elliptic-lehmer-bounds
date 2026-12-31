import Mathlib.LinearAlgebra.Lagrange

/-! The first coefficient on a diagonal is the sum of the two
first coefficients on the axes. Separate polynomiality suffices. -/
namespace Bogomolov
open Polynomial Finset
noncomputable section

theorem arith_linear_coeff (p q : ℚ[X]) :
    (p*q).coeff 1 = p.eval 0 * q.coeff 1 + p.coeff 1 * q.eval 0 := by
  rw [Polynomial.coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i * q.coeff j)]
  simp only [sum_range_succ,sum_range_zero,zero_add,Nat.sub_zero,Nat.sub_self,
    Polynomial.coeff_zero_eq_eval_zero]

theorem arith_diagonal_coeff (A B : ℕ → ℚ[X]) (D : ℚ[X]) (r : ℕ)
    (ha : ∀ n, (A n).degree ≤ r)
    (h : ∀ m n : ℕ, (A n).eval (m:ℚ) = (B m).eval (n:ℚ))
    (hd : ∀ n : ℕ, D.eval (n:ℚ) = (A n).eval (n:ℚ)) :
    D.coeff 1 = (A 0).coeff 1 + (B 0).coeff 1 := by
  let s := range (r+1)
  let f : ℕ → ℚ := Nat.cast
  let p := Lagrange.basis s f
  have hf : Set.InjOn f s := Nat.cast_injective.injOn
  have he (n : ℕ) : A n = ∑ m ∈ s, C ((B m).eval (n:ℚ)) * p m := by
    have h₁ : (A n).degree < s.card := (ha n).trans_lt (by
      rw [show s = range (r+1) from rfl,card_range];exact_mod_cast Nat.lt_succ_self r)
    have h₂ := Lagrange.eq_interpolate hf h₁
    rw [Lagrange.interpolate_apply] at h₂
    exact h₂.trans (sum_congr rfl fun m _ => by rw [show f m = (m:ℚ) from rfl,h])
  have he' : D = ∑ m ∈ s, B m * p m := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
    rintro _ ⟨n,rfl⟩
    change D.eval (n:ℚ) = _
    rw [hd,he,Polynomial.eval_finsetSum,Polynomial.eval_finsetSum]
    exact sum_congr rfl fun m _ => by rw [eval_mul,eval_C,eval_mul]
  have h₀ : 0 ∈ s := mem_range.mpr (Nat.succ_pos _)
  have hp : ∑ m ∈ s, (B m).coeff 1 * (p m).eval 0 = (B 0).coeff 1 := by
    rw [sum_eq_single_of_mem 0 h₀]
    · have h₁ := Lagrange.eval_basis_self hf h₀
      change (p 0).eval ((0:ℕ):ℚ) = _ at h₁
      rw [Nat.cast_zero] at h₁
      rw [h₁,mul_one]
    · intro m _ hm
      have h₁ := Lagrange.eval_basis_of_ne (v := f) hm h₀
      change (p m).eval ((0:ℕ):ℚ) = _ at h₁
      rw [Nat.cast_zero] at h₁
      rw [h₁,mul_zero]
  rw [he',he 0,Nat.cast_zero,finsetSum_coeff,finsetSum_coeff]
  simp only [arith_linear_coeff,sum_add_distrib,hp,coeff_C_mul]

end
end Bogomolov
