import Bogomolov.MomentAxes

/-! Limits of the two traces on an arbitrary, possibly non-diagonal,
weighted projection. -/
open Set Module LinearMap MeasureTheory Topology Filter
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E ι : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (b : OrthonormalBasis ι ℝ E)

variable {q : ι → ℝ} {U V : ℕ → Module.End ℝ E} {x y : ℕ → ℝ}
    (f g : ℕ → ι → ℝ) (hx : ∀ n, x n ≠ 0) (hy : ∀ n, y n ≠ 0)
    (hu : ∀ n i, U n (b i) = (x n * f n i) • b i)
    (hv : ∀ n i, V n (b i) = (y n * g n i) • b i)
    {i j : ι}
    (hf : ∀ k, Tendsto (fun n => f n k) atTop (𝓝 (if q k = q i then (1:ℝ) else 0)))
    (hg : ∀ k, Tendsto (fun n => g n k) atTop (𝓝 (if q k = q j then (1:ℝ) else 0)))

include hx hu hf in
theorem momentAxis_limit (R : Module.End ℝ E) :
    Tendsto (fun n => trace ℝ E (R * polarizationGram (U n)) / (x n)^2)
      atTop (𝓝 (momentAxis b R (band q i))) := by
  let L : Module.End ℝ E →ₗ[ℝ] ℝ := (trace ℝ E).comp (LinearMap.mulLeft ℝ R)
  have h := spectral_gram_limit b L x f hx hu hf
  have he (a : ι) : L (axisEnd b a) = ⟪b a,R (b a)⟫ := trace_axis b R a
  simp only [he] at h
  exact h

include hx hy hu hv hf hg in
theorem momentBand_limit {Q : Module.End ℝ E} (hQ : Q.IsSymmetric) :
    Tendsto (fun n => trace ℝ E (Q * polarizationGram (U n) * Q * polarizationGram (V n)) /
        ((x n)^2 * (y n)^2))
      atTop (𝓝 (momentBand b Q (band q i) (band q j))) := by
  let R := fun a c => ⟪b a,Q (b c)⟫^2
  have h (a : ι) := weight_band_limit (R a) hg
  have he := tendsto_finsetSum Finset.univ (fun a _ => ((hf a).pow 2).mul (h a))
  simp only [ite_pow,one_pow,zero_pow (by decide : 2 ≠ 0),ite_mul,one_mul,zero_mul,
    ← Finset.sum_filter] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [moment_trace_gram b hQ (hu n) (hv n),Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro c _
  unfold R
  have := hx n
  have := hy n
  field_simp

end
end Bogomolov
