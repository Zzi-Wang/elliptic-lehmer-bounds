import Bogomolov.GeoTanPrimitive

/-! A first-variation inequality for nonnegative weights satisfying
a tangential Laplacian lower bound. The two divergence terms cancel
the derivatives of the weight after integration. -/
namespace Bogomolov
open Set Filter Module Topology Metric MeasureTheory
open scoped RealInnerProductSpace Gradient
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (T : E → Fin (2*d) → E) {w : E → ℝ} {c s M : ℝ}

def geoTangentLap (w : E → ℝ) (x : E) :=
  ∑ i, fderiv ℝ (fderiv ℝ w) x (T x i) (T x i)

theorem geoDiv_smul {f : E → ℝ} {V : E → E} {x : E}
    (hf : DifferentiableAt ℝ f x) (hv : DifferentiableAt ℝ V x) :
    tangentialDiv T (f • V) x = f x * tangentialDiv T V x +
      ∑ i, fderiv ℝ f x (T x i) * ⟪T x i,V x⟫ := by
  unfold tangentialDiv
  rw [fderiv_smul hf hv,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    change ⟪T x i,f x • fderiv ℝ V x (T x i) + fderiv ℝ f x (T x i) • V x⟫ = _
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]

theorem geoDiv_gradient [CompleteSpace E] (hw : ContDiff ℝ 2 w) (x : E) :
    tangentialDiv T (∇ w) x = geoTangentLap T w x :=
  Finset.sum_congr rfl fun _ _ => geoGradient_derivative hw _ _ _

theorem geo_subsolution_field [CompleteSpace E] (z x : E) (c s : ℝ)
    (hw : ContDiff ℝ 2 w) :
    tangentialDiv T (geoRadialPrimitive z c s • ∇ w) x =
      geoRadialPrimitive z c s x * geoTangentLap T w x -
      2*s * (tangentialDiv T (w • radialField z c s) x - w x * tangentialDiv T (radialField z c s) x) := by
  rw [geoDiv_smul T ((geoRadialPrimitive_smooth _ _ _).differentiable one_ne_zero _)
      ((geoGradient_smooth hw).differentiable one_ne_zero _),
    geoDiv_gradient T hw,geoDiv_smul T (hw.differentiable (by norm_num) _)
      ((field_smooth _ _ _).differentiable one_ne_zero _),add_sub_cancel_left,
    sub_eq_add_neg,Finset.mul_sum,← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [geoRadialPrimitive_deriv,real_inner_comm (∇ w x),inner_gradient_left]
  ring

theorem geo_subsolution_rate [CompleteSpace E] (z x : E) (hc : c < 1) (hs : 0 < s)
    (hw : ContDiff ℝ 2 w) (hx : 0 ≤ w x) (ho : Orthonormal ℝ (T x))
    (hM : 0 ≤ M) (hl : -(M * w x) ≤ geoTangentLap T w x) :
    w x * radialRate d z c s x ≤
      s^d / (2*s) * tangentialDiv T (w • radialField z c s) x +
      s^d / (4*s^2) * tangentialDiv T (geoRadialPrimitive z c s • ∇ w) x +
      M / (4*s^2) * (w x * radial d z c s x) := by
  have h := mul_le_mul_of_nonneg_left (rate_le_divergence T z x hc hs ho) hx
  have hu : 0 ≤ geoRadialPrimitive z c s x ∧
      geoRadialPrimitive z c s x ≤ cutoff c (s*‖x-z‖^2) :=
    geoPrimitive_bounds hc (mul_nonneg hs.le (sq_nonneg _))
  have hl' : 0 ≤ geoRadialPrimitive z c s x * geoTangentLap T w x +
      M * w x * cutoff c (s*‖x-z‖^2) := by
    linarith [mul_le_mul_of_nonneg_left hl hu.1,
      mul_le_mul_of_nonneg_left hu.2 (mul_nonneg hM hx)]
  refine h.trans ?_
  rw [geo_subsolution_field T z x c s hw,radial]
  have hh := mul_nonneg (show 0 ≤ s^d / (4*s^2) by positivity) hl'
  field_simp at hh ⊢
  linarith

end
end Bogomolov