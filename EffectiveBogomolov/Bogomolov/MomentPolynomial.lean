import Bogomolov.MomentBounds
import Bogomolov.IntersectionBounds

/-! Discriminant estimate for the averaged moment polynomial. -/
open Set Module MeasureTheory Real
namespace Bogomolov
noncomputable section

variable {V : Type*} [Fintype V] (w L Z Y : V → ℝ)

theorem momentPolynomial_mean (D r a : ℝ) :
    (∑ v, w v * momentPolynomial D r (L v) (-(Z v)) (2*a)) =
      2*a * (-(2*D^2/r^2) * (∑ v, w v * L v)) -
        a^2 * (2/π*(D^2/r^2) * (∑ v, w v * Z v)) := by
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  unfold momentPolynomial
  ring

theorem momentPolynomial_bound {D r g v A G : ℝ} (hr : 1 ≤ r)
    (hZ : 0 ≤ ∑ j, w j * Z j)
    (he : (∑ j, w j * Z j) ≤ 2*g*v*A^2*G^2) :
    2/π*(D^2/r^2) * (∑ j, w j * Z j) ≤ 2*g*v*D^2*A^2*G^2 := by
  have hπ : 2 ≤ π*r^2 := (show 2 ≤ π by linarith [Real.pi_gt_three]).trans
    (le_mul_of_one_le_right Real.pi_pos.le (one_le_pow₀ hr))
  have h : 0 < r := by linarith
  calc
    _ = (2/(π*r^2)) * (D^2 * ∑ j, w j * Z j) := by field_simp
    _ ≤ D^2 * ∑ j, w j * Z j := mul_le_of_le_one_left
      (mul_nonneg (sq_nonneg _) hZ) ((div_le_one (by positivity)).mpr hπ)
    _ ≤ D^2 * (2*g*v*A^2*G^2) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = _ := by ring

theorem momentPolynomial_cov {D r g u v A G μ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hD : 0 < D) (hr : 1 ≤ r)
    (hL : ∀ i, (Y i)^2 ≤ L i) (hZ : ∀ i, 0 ≤ Z i)
    (he : (∑ j, w j * Z j) ≤ 2*g*v*A^2*G^2)
    (h : ∀ a, (∑ j, w j * momentPolynomial D r (L j) (-(Z j)) a) ≤
      432*g^4*u*v*D^2*μ) :
    (∑ j, w j * Y j)^4 ≤ 9*g^2*r^4*(24*g^3)*u*v^2*μ*A^2*G^2 := by
  have hr' : 0 < r := by linarith
  have hn := Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_nonneg (hw i) (hZ i)
  refine square_test_cov w Y hw hs (a := -(432*g^4*u*v*D^2*μ))
    (b := -(2*D^2/r^2) * ∑ j, w j * L j)
    (mul_nonneg (by positivity) hn) hD hr' ?_ ?_ ?_ (momentPolynomial_bound w Z hr hn he)
  · intro t
    have h₁ := h (2*t)
    rw [momentPolynomial_mean] at h₁
    linarith
  · exact le_of_eq (by ring)
  · rw [neg_mul,neg_neg]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hL i) (hw i)) (by positivity)

end
end Bogomolov
