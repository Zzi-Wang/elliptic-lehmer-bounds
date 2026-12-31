import Bogomolov.ArithSurfaceDegrees
import Bogomolov.IntegralWeights

/-! The normalized cut degrees have the same positive limit.
Consequently their relative difference tends to zero independently
of the graph power and all geometric multiplicities. -/
namespace Bogomolov
open Filter Topology
noncomputable section

variable {x y X Y Z s : ℕ → ℝ} {α γ β A B : ℝ} {W : ℕ → SquareWeights}

theorem WeightLimits.first_product (h : WeightLimits x y α γ (α*β) W s)
    (hx : ∀ n, 0 < x n) (hX : Tendsto (fun n => X n/x n) atTop (𝓝 A)) :
    Tendsto (fun n => ((W n).a*X n)/s n) atTop (𝓝 (α*A)) := by
  apply (h.left.mul hX).congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [div_mul_div_comm,mul_right_comm,mul_div_mul_right _ _ (hx n).ne']

theorem WeightLimits.second_product (h : WeightLimits x y α γ (α*β) W s)
    (hy : ∀ n, 0 < y n) (hY : Tendsto (fun n => Y n/y n) atTop (𝓝 B)) :
    Tendsto (fun n => ((W n).b*Y n)/s n) atTop (𝓝 (γ*B)) := by
  apply (h.right.mul hY).congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [div_mul_div_comm,mul_right_comm,mul_div_mul_right _ _ (hy n).ne']

theorem WeightLimits.mixed_product (h : WeightLimits x y α γ (α*β) W s)
    (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n)
    (hZ : Tendsto (fun n => Z n/(x n*y n)) atTop (𝓝 (β*B))) :
    Tendsto (fun n => (W n).a*(W n).b*Z n/(s n)^2)
      atTop (𝓝 (α*γ*(β*B))) := by
  apply ((h.left.mul h.right).mul hZ).congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  have h₁ := hx n
  have h₂ := hy n
  have h₃ := h.positive n
  field_simp

theorem WeightLimits.signedMass (h : WeightLimits x y α γ (α*β) W s)
    (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n)
    (hX : Tendsto (fun n => X n/x n) atTop (𝓝 A))
    (hY : Tendsto (fun n => Y n/y n) atTop (𝓝 B))
    (hZ : Tendsto (fun n => Z n/(x n*y n)) atTop (𝓝 (β*B))) :
    Tendsto (fun n => (W n).signedMass (X n) (Y n) (Z n)/(s n)^2)
      atTop (𝓝 (α*A*(γ*B))) := by
  have h₀ := (((h.first_product hx hX).add h.correction).mul
    ((h.second_product hy hY).add h.last)).sub (h.mixed_product hx hy hZ)
  rw [add_zero,show (α*A + α*β)*(γ*B)-α*γ*(β*B)=α*A*(γ*B) by ring] at h₀
  apply h₀.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only [SquareWeights.signedMass]
  rw [← add_div,← add_div,div_mul_div_comm,← sq,sub_div]

theorem WeightLimits.splitMass (h : WeightLimits x y α γ (α*β) W s)
    (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n)
    (hX : Tendsto (fun n => X n/x n) atTop (𝓝 A))
    (hY : Tendsto (fun n => Y n/y n) atTop (𝓝 B)) :
    Tendsto (fun n => (W n).splitMass (X n) (Y n)/(s n)^2)
      atTop (𝓝 (α*A*(γ*B))) := by
  have h₀ := ((h.first_product hx hX).add h.lower).mul ((h.second_product hy hY).add h.last)
  rw [add_zero,add_zero] at h₀
  apply h₀.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only [SquareWeights.splitMass]
  rw [← add_div,← add_div,div_mul_div_comm,sq]

theorem arith_relative_tendsto {u v s : ℕ → ℝ} {a : ℝ} (ha : 0 < a)
    (hs : ∀ n, 0 < s n)
    (hu : Tendsto (fun n => u n/s n) atTop (𝓝 a))
    (hv : Tendsto (fun n => v n/s n) atTop (𝓝 a)) :
    Tendsto (fun n => |u n-v n| / (u n+v n)) atTop (𝓝 0) := by
  have he := (hu.sub hv).abs.div (hu.add hv) (by positivity)
  rw [sub_self,abs_zero,zero_div] at he
  apply he.congr'
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [Pi.div_apply,← sub_div,← add_div,abs_div,abs_of_pos (hs n),div_div_div_cancel_right₀ (hs n).ne']

theorem WeightLimits.massGap (h : WeightLimits x y α γ (α*β) W s)
    (hx : ∀ n, 0 < x n) (hy : ∀ n, 0 < y n)
    (hX : Tendsto (fun n => X n/x n) atTop (𝓝 A))
    (hY : Tendsto (fun n => Y n/y n) atTop (𝓝 B))
    (hZ : Tendsto (fun n => Z n/(x n*y n)) atTop (𝓝 (β*B)))
    (hpos : 0 < α*A*(γ*B)) :
    Tendsto (fun n => (W n).massGap (X n) (Y n) (Z n)) atTop (𝓝 0) :=
  arith_relative_tendsto hpos (fun n => pow_pos (h.positive n) 2)
    (h.signedMass hx hy hX hY hZ) (h.splitMass hx hy hX hY)

end
end Bogomolov
