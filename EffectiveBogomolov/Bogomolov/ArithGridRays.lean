import Bogomolov.ArithGridLead
import Mathlib.Algebra.Polynomial.Roots

/-! A bivariate numerical polynomial with degree at most r along
every positive integer ray has total degree at most r. -/
namespace Bogomolov
open Filter Finset Polynomial
noncomputable section

variable {H : Grid → ℤ} {n r : ℕ}

def gridPolynomial (H : Grid → ℤ) (n : ℕ) : ℤ[X] :=
  ∑ i ∈ range (n+1), C ((n.choose i:ℤ) * mixedLead H i (n-i)) * X^i

theorem gridPolynomial_eval (H : Grid → ℤ) (n a : ℕ) :
    (gridPolynomial H n).eval (a:ℤ) = gridLead H n (a,1) := by
  rw [gridPolynomial,eval_finsetSum,gridLead]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul,eval_C,eval_pow,eval_X]
  simp only [Nat.cast_one,one_pow]
  ring

theorem gridPolynomial_coeff (H : Grid → ℤ) {i : ℕ} (hi : i ≤ n) :
    (gridPolynomial H n).coeff i = (n.choose i:ℤ) * mixedLead H i (n-i) := by
  simp only [gridPolynomial,finsetSum_coeff,coeff_C_mul_X_pow]
  exact sum_ite_eq_of_mem _ i (fun j => (n.choose j:ℤ) * mixedLead H j (n-j))
    (mem_range.mpr (by omega))

theorem mixedLead_vanish (h : ∀ a : ℕ, 0 < a → gridLead H n (a,1) = 0)
    {i j : ℕ} (he : i+j = n) : mixedLead H i j = 0 := by
  have hf : Function.Injective (fun a : ℕ => ((a+1:ℕ):ℤ)) :=
    fun _ _ h => Nat.succ.inj (Nat.cast_injective h)
  have hp : gridPolynomial H n = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective hf).mono
    rintro _ ⟨a,rfl⟩
    exact (gridPolynomial_eval H n (a+1)).trans (h _ (Nat.succ_pos _))
  have hi : i ≤ n := by omega
  have hm := gridPolynomial_coeff H hi
  rw [hp,coeff_zero,show n-i = j by omega] at hm
  exact (mul_eq_zero.mp hm.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.choose_pos hi).ne')

theorem GridOrder.lower (h : GridOrder H (n+1))
    (hr : ∀ a : ℕ, 0 < a → Dies (H ∘ gridRay (a,1)) n) : GridOrder H n := by
  have hz (a : ℕ) (ha : 0 < a) : gridLead H n (a,1) = 0 := by
    obtain ⟨_,h₁,h₂⟩ := ((h.ray (d := (a,1)) ha Nat.one_pos).and (hr a ha)).exists
    exact h₁.symm.trans h₂
  intro i j he
  rw [← mixedLead_vanish hz he]
  exact h.top he

theorem gridOrder_of_rays (hx : gridNumerical gridX H) (hy : gridNumerical gridY H)
    (hr : ∀ a : ℕ, 0 < a → Dies (H ∘ gridRay (a,1)) r) : GridOrder H r := by
  obtain ⟨n,h⟩ := gridOrder_exists hx hy
  have hm : GridOrder H (n+r) := by
    clear hr
    induction r with
    | zero => exact h
    | succ r ih => exact ih.succ
  exact Nat.decreasingInduction' (motive := GridOrder H)
    (fun k _ hk h' => h'.lower (fun a ha => (hr a ha).mono hk))
    (Nat.le_add_left r n) hm

end
end Bogomolov
