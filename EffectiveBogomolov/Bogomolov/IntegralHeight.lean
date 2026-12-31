import Bogomolov.ScalarHeight
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! Boundedness of heights is preserved under integral extensions. -/
namespace Bogomolov
open Polynomial
noncomputable section
variable {I F R : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    [CommRing R]

theorem bound_eval₂ (p : Polynomial (MvPolynomial I F)) (n : ℕ) (hn : p.natDegree ≤ n)
    (M : ℝ) : ∃ C : ℝ, ∀ (y : I → F) (x : F), (∀ i, scalarHeight (y i) ≤ M) →
      scalarHeight (p.eval₂ (MvPolynomial.eval y) x) ≤ C + n * scalarHeight x := by
  induction n generalizing p with
  | zero =>
    obtain ⟨B,hB⟩ := scalarHeight_eval (p.coeff 0) M
    refine ⟨B,fun y x hy => ?_⟩
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hn), eval₂_C,
      Nat.cast_zero, zero_mul, add_zero]
    exact hB y hy
  | succ n ih =>
    obtain ⟨B,hB⟩ := scalarHeight_eval (p.coeff 0) M
    obtain ⟨D,hD⟩ := ih p.divX (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)
    refine ⟨Real.log 2+D+B,fun y x hy => ?_⟩
    rw [← divX_mul_X_add p,eval₂_add,eval₂_mul,eval₂_X,eval₂_C,Nat.cast_succ]
    apply (scalarHeight_add ..).trans
    have hm := (scalarHeight_mul (p.divX.eval₂ (MvPolynomial.eval y) x) x).trans
      (add_le_add_left (hD y x hy) _)
    linarith [hB y hy]

theorem bound_monic_root (p : Polynomial (MvPolynomial I F)) (hp : p.Monic)
    (M : ℝ) : ∃ C : ℝ, ∀ (y : I → F) (x : F), (∀ i, scalarHeight (y i) ≤ M) →
      p.eval₂ (MvPolynomial.eval y) x = 0 → scalarHeight x ≤ C := by
  by_cases h : p.natDegree = 0
  · refine ⟨0,fun y x _ he => ?_⟩
    have hh : p = 1 := by
      have hh' : p.coeff 0 = 1 := by simpa [leadingCoeff,h] using hp.leadingCoeff
      exact (eq_C_of_natDegree_eq_zero h).trans (by rw [hh',map_one])
    rw [hh,eval₂_one] at he
    exact (one_ne_zero he).elim
  have hl : p.eraseLead.natDegree ≤ p.natDegree - 1 := by
    rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero p with lt | he
    · omega
    · simp [he]
  obtain ⟨C,hC⟩ := bound_eval₂ p.eraseLead _ hl M
  refine ⟨C,fun y x hy he => ?_⟩
  have eq := congrArg (fun q : Polynomial (MvPolynomial I F) =>
    q.eval₂ (MvPolynomial.eval y) x) (eraseLead_add_C_mul_X_pow p)
  simp only [eval₂_add,eval₂_pow,eval₂_X,hp.leadingCoeff,map_one,one_mul,he]
    at eq
  have hh := hC y x hy
  rw [eq_neg_of_add_eq_zero_left eq,scalarHeight_neg, scalarHeight_pow,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h), Nat.cast_one] at hh
  linarith

theorem integral_height_bound (g : MvPolynomial I F →+* R)
    {x : R} (hx : g.IsIntegralElem x) (M : ℝ) :
    ∃ C : ℝ, ∀ (y : I → F) (v : R →+* F), (∀ i, scalarHeight (y i) ≤ M) →
      v.comp g = MvPolynomial.eval y → scalarHeight (v x) ≤ C := by
  obtain ⟨p,hp,he⟩ := hx
  obtain ⟨C,hC⟩ := bound_monic_root p hp M
  refine ⟨C,fun y v hy hv => hC y (v x) hy ?_⟩
  rw [← hv,← hom_eval₂,he,map_zero]

end
end Bogomolov
