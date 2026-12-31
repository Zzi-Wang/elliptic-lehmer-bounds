import Bogomolov.GaussianAxes

/-! Uniform bounds for the real Hessian and all its first derivatives.
The three equal steps allow repetitions of any of the three indices. -/
open MeasureTheory ProbabilityTheory Module Real
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {Γ : AddSubgroup E} {f : E → ℝ} {q : ι → ℝ} {R s : ℝ}

theorem third_bound (hf : Trig Γ f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (hq : ∀ i, 0 < q i) (hR : 0 < R) (hs : 0 ≤ s) (i : ι) (x : E) :
    |direction (b i) (blur (thirdAxes b q R s) f) x| ≤ B / width q R s i :=
  blur_direction_bound hf hb _ (b.norm_eq_one i) (width_pos hR hs hq i) (axes_basis b _ i) x

theorem hessian_bound (hf : Trig Γ f) (hb : ∀ x, |f x| ≤ 1)
    (hq : ∀ i, 0 < q i) (hR : 0 < R) (hs : 0 ≤ s) (i j : ι) (x : E) :
    |direction (b j) (direction (b i) (evolve b q R s f)) x| ≤
      1/(width q R s i * width q R s j) := by
  let M := thirdAxes b q R s
  have h₁ := third_bound b (hf.blur M) (blur_bound hf hb M) hq hR hs i
  have h₂ := third_bound b (((hf.blur M).blur M).direction (b i)) h₁ hq hR hs j x
  rw [evolve,blur_thirds hf _ M (thirds_norm b q R s),
    ← blur_direction ((hf.blur M).blur M) M (b i),div_mul_eq_div_div]
  exact h₂

theorem third_derivative_bound (hf : Trig Γ f) (hb : ∀ x, |f x| ≤ 1)
    (hq : ∀ i, 0 < q i) (hR : 0 < R) (hs : 0 ≤ s) (i j k : ι) (x : E) :
    |direction (b k) (direction (b j) (direction (b i) (evolve b q R s f))) x| ≤
      1/(width q R s i * width q R s j * width q R s k) := by
  let M := thirdAxes b q R s
  have h₁ := third_bound b hf hb hq hR hs i
  have hg := (hf.blur M).direction (b i)
  have h₂ := third_bound b hg h₁ hq hR hs j
  have h₃ := third_bound b ((hg.blur M).direction (b j)) h₂ hq hR hs k x
  rw [evolve,blur_thirds hf _ M (thirds_norm b q R s),
    ← blur_direction ((hf.blur M).blur M) M (b i),
    ← blur_direction (hf.blur M) M (b i),
    ← blur_direction (hg.blur M) M (b j),div_mul_eq_div_div,div_mul_eq_div_div]
  exact h₃

end
end Bogomolov
