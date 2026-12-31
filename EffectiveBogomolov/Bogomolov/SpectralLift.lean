import Bogomolov.FamilyBalance
import Bogomolov.SpectralPolynomial

/-! Clear denominators simultaneously in all analytic representations.
There is no dependence on the choice of an eigenbasis or place. -/
namespace Bogomolov
open Module Polynomial
noncomputable section

variable {E R V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Ring R]
    {F : V → R →+* Module.End ℝ E} {Q : V → Module.End ℝ E}
    {n : ℕ} {u : R}

theorem lift_spectral_polynomial (hn : 0 < n) (hu : ∀ v, F v u = (n:ℝ) • Q v)
    {N : ℕ} (p : Fin N → ℚ) :
    ∃ (d : ℕ) (w : R), 0 < d ∧
      ∀ v, F v w = (d:ℝ) • aeval (Q v) (polyOf (castVector p)) := by
  let a := fun i : Fin N => p i / (n:ℚ)^i.val
  obtain ⟨d,z,hd,hz⟩ := vector_denominator a
  refine ⟨d,∑ i, z i • u ^ i.val,hd,fun v => ?_⟩
  rw [map_sum,polyOf,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul,map_pow,hu,smul_pow,← Int.cast_smul_eq_zsmul ℝ,hz,
    map_mul,map_pow,aeval_C,aeval_X,Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc,one_mul,smul_smul,smul_smul]
  congr 1
  unfold a castVector
  push_cast
  rw [mul_assoc,div_mul_cancel₀ _ (by positivity)]

theorem lift_spectral_actions {ι : Type*} [Fintype ι] (q : ι → ℝ)
    (b : V → OrthonormalBasis ι ℝ E) (he : ∀ v i, Q v (b v i) = q i • b v i)
    (hn : 0 < n) (hu : ∀ v, F v u = (n:ℝ) • Q v) {N : ℕ} (p : Fin N → ℚ) :
    ∃ (d : ℕ) (w : R), 0 < d ∧
      ∀ v i, F v w (b v i) = ((d:ℝ)*(polyOf (castVector p)).eval (q i)) • b v i := by
  obtain ⟨d,w,hd,hw⟩ := lift_spectral_polynomial hn hu p
  refine ⟨d,w,hd,fun v i => ?_⟩
  rw [hw,LinearMap.smul_apply,Module.End.aeval_apply_of_mem_apply_eq_smul (he v i),smul_smul]

end
end Bogomolov

