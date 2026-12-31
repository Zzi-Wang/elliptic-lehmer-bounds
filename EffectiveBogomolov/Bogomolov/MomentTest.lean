import Bogomolov.MomentScale

/-! The normalized variation converges to the required moment polynomial. -/
open Set Module LinearMap MeasureTheory Topology Filter
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E ι : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (b : OrthonormalBasis ι ℝ E)

variable {q : ι → ℝ} {U V : ℕ → Module.End ℝ E} {x y s : ℕ → ℝ}
    {i j : ι} (f g : ℕ → ι → ℝ)
    (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n)
    (hu : ∀ n i, U n (b i) = (x n * f n i) • b i)
    (hv : ∀ n i, V n (b i) = (y n * g n i) • b i)
    (hf : ∀ k, Tendsto (fun n => f n k) atTop (𝓝 (if q k = q i then (1:ℝ) else 0)))
    (hg : ∀ k, Tendsto (fun n => g n k) atTop (𝓝 (if q k = q j then (1:ℝ) else 0)))
    {W : ℕ → SquareWeights} {α γ z : ℝ}

include hx hy hu hv hf hg in
theorem momentTest_limit
    (hw : WeightLimits (fun n => (x n)^2) (fun n => (y n)^2) α γ z W s)
    (hγ : γ ≠ 0) {Q : E →L[ℝ] E} (hQ : Q.toLinearMap.IsSymmetric)
    (R : E →L[ℝ] E) (ε D r t : ℝ) :
    Tendsto (fun n => momentTest Q R ε (U n) (V n) (W n) ((x n)^2) ((y n)^2) D r t)
      atTop (𝓝 (momentPolynomial D r (momentBand b Q.toLinearMap (band q i) (band q j))
        (ε * momentAxis b R.toLinearMap (band q j)) t)) := by
  have hL := momentBand_limit b f g (fun n => (hx n).ne') (fun n => (hy n).ne') hu hv hf hg hQ
  have hE := momentAxis_limit b g (fun n => (hy n).ne') hv hg R.toLinearMap
  have h₁ := (hE.add ((hw.pad hγ).mul_const (trace ℝ E R.toLinearMap))).const_mul ε
  rw [zero_mul,add_zero] at h₁
  have h₂ := (hL.const_mul (-2*t*(D^2/r^2))).add
    (h₁.const_mul (t^2/(2*Real.pi)*(D^2/r^2)))
  refine h₂.congr' (Eventually.of_forall fun n => ?_)
  exact (momentTest_eq Q R ε _ _ _ (sq_pos_of_pos (hx n)) (sq_pos_of_pos (hy n)) D r t).symm

end
end Bogomolov
