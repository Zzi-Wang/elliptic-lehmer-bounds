import Bogomolov.Height
import Mathlib.NumberTheory.Height.EllipticCurve
import Mathlib.NumberTheory.Height.NumberField

open Filter Topology WeierstrassCurve
namespace Bogomolov
noncomputable section

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]
variable {W : WeierstrassCurve.Affine K} [W.IsElliptic]

/-- The x-coordinate has pole divisor 2[O]. Divide by 2 and the degree
of K to use the normalization of the paper on a fixed number field. -/
def originHeight (x : W.Point) : ℝ :=
  tate (fun p : W.Point => p.naiveHeight) x / (2 * (Module.finrank ℚ K : ℝ))

theorem originHeight_limit (x : W.Point) :
    Tendsto (fun n : ℕ => (1/4:ℝ)^n * ((2^n:ℕ) • x).naiveHeight /
      (2 * (Module.finrank ℚ K : ℝ))) atTop (𝓝 (originHeight x)) := by
  obtain ⟨C, h⟩ := Affine.approx_parallelogram_law W
  exact (tate_limit (h := fun p : W.Point => p.naiveHeight) (C := C) h x).div_const _

theorem originHeight_nonneg (x : W.Point) : 0 ≤ originHeight x := by
  obtain ⟨C, h⟩ := Affine.approx_parallelogram_law W
  exact div_nonneg (tate_nonnegative (C := C) h
    (fun p => Height.logHeight_nonneg p.xRep) x) (by positivity)

theorem originHeight_nsmul (x : W.Point) (n : ℕ) :
    originHeight (n • x) = (n:ℝ)^2 * originHeight x := by
  obtain ⟨C, h⟩ := Affine.approx_parallelogram_law W
  unfold originHeight
  rw [tate_nsmul (C := C) (h := fun p : W.Point => p.naiveHeight) h, mul_div_assoc]

theorem originHeight_parallelogram (x y : W.Point) :
    originHeight (x+y) + originHeight (x-y) = 2 * (originHeight x + originHeight y) := by
  obtain ⟨C, h⟩ := Affine.approx_parallelogram_law W
  unfold originHeight
  rw [← add_div, tate_parallelogram (C := C) (h := fun p : W.Point => p.naiveHeight) h,
    mul_div_assoc, add_div]

end
end Bogomolov
