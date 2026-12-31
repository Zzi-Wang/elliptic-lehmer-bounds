import Bogomolov.BandWeights

/-! Pointwise domination and convergence of heights of normalized
pullbacks by spectral multipliers. -/
namespace Bogomolov
open Module Filter Topology
noncomputable section
variable {E ι : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (e : OrthonormalBasis ι ℝ E)
    (L : Module.End ℝ E →ₗ[ℝ] ℝ)

theorem gram_eval_self : L 1 = ∑ i, L (axisEnd e i) := by
  have h := gram_eval e L 1 (fun _ => 1) (fun _ => (one_smul _ _).symm)
  simpa only [polarizationGram,LinearMap.adjoint_one,one_mul,one_pow] using h

theorem gram_eval_factor {T : Module.End ℝ E} {a : ℝ} {μ : ι → ℝ}
    (ht : ∀ i, T (e i) = (a*μ i) • e i) :
    L (polarizationGram T) = a^2 * ∑ i, μ i ^ 2 * L (axisEnd e i) := by
  rw [gram_eval e L T _ ht,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_pow,mul_assoc]

theorem spectral_gram_bound {q : ι → ℝ} {T : Module.End ℝ E} (f : ℝ → ℝ) (a : ℝ)
    (hs : ∀ i, 0 ≤ ∑ j ∈ band q i, L (axisEnd e j))
    (hf : ∀ i, (f (q i))^2 ≤ 1) (ht : ∀ i, T (e i) = (a*f (q i)) • e i) :
    L (polarizationGram T) ≤ a^2 * L 1 := by
  rw [gram_eval_factor e L (μ := fun i => f (q i)) ht,gram_eval_self e L]
  exact mul_le_mul_of_nonneg_left (band_sum_le hs (fun x => f x ^ 2) hf) (sq_nonneg a)

theorem spectral_gram_limit {q : ι → ℝ} {T : ℕ → Module.End ℝ E} (a : ℕ → ℝ)
    (f : ℕ → ι → ℝ) (ha : ∀ k, a k ≠ 0)
    (ht : ∀ k i, T k (e i) = (a k*f k i) • e i)
    {i : ι} (hf : ∀ j, Tendsto (fun k => f k j) atTop
      (𝓝 (if q j = q i then (1:ℝ) else 0))) :
    Tendsto (fun k => L (polarizationGram (T k)) / (a k)^2)
      atTop (𝓝 (∑ j ∈ band q i, L (axisEnd e j))) := by
  refine (weight_band_limit (a := f) (fun j => L (axisEnd e j)) hf).congr' ?_
  refine Eventually.of_forall fun k => ?_
  dsimp only
  rw [gram_eval_factor e L (ht k),mul_div_cancel_left₀ _ (pow_ne_zero 2 (ha k))]

end
end Bogomolov

