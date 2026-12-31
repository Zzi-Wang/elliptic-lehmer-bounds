import Bogomolov.VeroneseBound

/-! Comparison with the original projective height when the addition
equations are available on a Veronese embedding. -/
namespace Bogomolov
noncomputable section
variable {A I K : Type*} [AddCommGroup A] [Fintype I] [Field K]
    [IsAlgClosed K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {P : A → I → K}
    {d : ℕ} (hd : 0 < d) (hp : ∀ x, P x ≠ 0)
    (H : KummerPresentation (veronese d ∘ P))

include hd hp H

theorem canonical_veronese_error (m : ℕ) :
    ∃ C : ℝ, ∀ x, |canonical P m x - (m : ℝ)⁻¹ * absHeight (P x)| ≤ C := by
  obtain ⟨B,hB⟩ := H.approx
  let h := fun x => absHeight ((veronese d ∘ P) x)
  refine ⟨((B+|h 0|)/3) / ((d*m:ℕ):ℝ),fun x => ?_⟩
  have he : |h x - tate h x| ≤ (B+|h 0|)/3 := by
    simpa only [iterateHeight,pow_zero,one_smul,one_mul,mul_one] using tate_error hB x 0
  have hx : (m:ℝ)⁻¹ * absHeight (P x) = h x / ((d*m:ℕ):ℝ) := by
    change _ = absHeight (fun p : Fin d → I => ∏ a, P x (p a)) / _
    rw [absHeight_tensor _ (hp _),Nat.cast_mul,mul_div_mul_left _ _ (by positivity),div_eq_mul_inv,
      mul_comm]
  rw [← veronese_canonical hd hp H,hx]
  change |tate h x / _ - h x / _| ≤ _
  rw [← sub_div,abs_div,abs_of_nonneg (show 0 ≤ ((d*m:ℕ):ℝ) by positivity),abs_sub_comm]
  exact div_le_div_of_nonneg_right he (by positivity)

theorem canonical_veronese_parallelogram (m : ℕ) (x y : A) :
    canonical P m (x+y) + canonical P m (x-y) =
      2 • canonical P m x + 2 • canonical P m y := by
  rw [← veronese_canonical hd hp H,H.parallelogram,two_nsmul,two_nsmul]
  ring

end
end Bogomolov

