import Bogomolov.Primitive
import Bogomolov.TimeIntegral
open MeasureTheory Set
namespace Bogomolov
noncomputable section

private theorem fourth_root {x : ℝ} (hx : 0 ≤ x) : (x^((1:ℝ)/4))^4 = x := by
  rw [← Real.rpow_mul_natCast hx]; norm_num

private theorem sqrt_four {x : ℝ} (hx : 0 ≤ x) : (Real.sqrt x)^4 = x^2 := by
  rw [show 4 = 2*2 by rfl, pow_mul, Real.sq_sqrt hx]

/-- Comparison of one real component with the two-scale majorant of §4. -/
theorem component_bound {μ u v g r R s x A G : ℝ}
    (hm : 0 ≤ μ) (hu : 0 < u) (hv : 0 < v) (hg : 1 ≤ g)
    (hr : 0 ≤ r) (hrg : r ≤ g) (hR : 0 < R) (hs : 0 < s)
    (cov : x^4 ≤ 9*g^2*r^4*(24*g^3)*u*v^2*μ*A^2*G^2)
    (hA : A^2 ≤ 4 / ((R^2+s*u)*(R^2+s*v)))
    (hG : G^2 ≤ (2*g)^2 / (s*(R^2+s*u)*(R^2+s*v))) :
    |x| ≤ 8*g^3*μ^((1:ℝ)/4)*spectral u v R s := by
  have hgp : 0 < g := by linarith
  have hcoef : 3456 * g^7 * r^4 ≤ 4096 * g^12 := by
    calc
      _ ≤ 4096 * g^7 * g^4 := by gcongr; norm_num
      _ = 4096 * g^11 := by ring
      _ ≤ _ := by gcongr; norm_num
  unfold spectral
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : 4 ≠ 0)).mp
  rw [show |x|^4 = x^4 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
  apply cov.trans
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hA (by positivity))
    hG (by positivity) (by positivity))
  simp only [mul_pow, div_pow]
  rw [fourth_root hm, fourth_root (by positivity), fourth_root hs.le, sqrt_four (by positivity), sqrt_four (by positivity)]
  have hfactor : 0 ≤ u*v^2*μ/(s*(R^2+s*u)^2*(R^2+s*v)^2) := by positivity
  convert mul_le_mul_of_nonneg_right hcoef hfactor using 1 <;> field_simp <;> ring

/-- Integrate a component without assuming integrability of the majorant. -/
theorem integrate_component {u v R B : ℝ} (hu : 0 < u) (hv : 0 < v) (hR : 0 < R)
    (hB : 0 ≤ B) (f : ℝ → ℝ) (hf : Measurable f)
    (bound : ∀ s : ℝ, 0 < s → |f s| ≤ B * spectral u v R s) :
    IntegrableOn f (Ioi 0) volume ∧
    (∫ s in Ioi (0:ℝ), |f s|) ≤ B * (8 / Real.sqrt R) := by
  have hi := Integrable.const_mul (spectral_integrable hu hv hR) B
  have hfi : IntegrableOn f (Ioi 0) volume := by
    apply hi.mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs]
    exact bound s hs
  refine ⟨hfi, ?_⟩
  have hb := setIntegral_mono_on (Integrable.abs hfi) hi measurableSet_Ioi
    (fun s hs => bound s hs)
  rw [integral_const_mul] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (spectral_integral hu hv hR) hB)

/-- Sum the estimates for the real and imaginary parts of all matrix entries.
There are at most 2g² such entries. -/
theorem sum_components {ι : Type*} (s : Finset ι)
    {μ g R : ℝ} (hm : 0 ≤ μ) (hg : 1 ≤ g) (hR : 0 < R)
    (card : (s.card : ℝ) ≤ 2*g^2)
    (u v : ι → ℝ) (hu : ∀ i ∈ s, 0 < u i) (hv : ∀ i ∈ s, 0 < v i)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Measurable (f i))
    (bound : ∀ i ∈ s, ∀ t : ℝ, 0 < t →
      |f i t| ≤ 8*g^3*μ^((1:ℝ)/4)*spectral (u i) (v i) R t) :
    4 * (∑ i ∈ s, ∫ t in Ioi (0:ℝ), |f i t|) ≤ 512*g^5*(μ/R^2)^((1:ℝ)/4) := by
  have hgp : 0 < g := by linarith
  have hr : (R^2)^((1:ℝ)/4) = Real.sqrt R := by
    apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
    rw [fourth_root (by positivity),sqrt_four hR.le]
  have hsum := Finset.sum_le_card_nsmul s
    (fun i => ∫ t in Ioi (0:ℝ), |f i t|) (8*g^3*μ^((1:ℝ)/4)*(8 / Real.sqrt R))
    (fun i hi => (integrate_component (hu i hi) (hv i hi) hR (by positivity)
        (f i) (hf i hi) (bound i hi)).2)
  rw [nsmul_eq_mul] at hsum
  apply (mul_le_mul_of_nonneg_left (hsum.trans
    (mul_le_mul_of_nonneg_right card (by positivity))) (by norm_num : (0:ℝ) ≤ 4)).trans
  rw [Real.div_rpow hm (by positivity), hr]
  exact le_of_eq (by ring)

/-- The pointwise estimate from the two signs, the constant, linear and
quadratic intersections, and the tangential derivative bounds. -/
theorem block_from_signs {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = 1)
    {a b e D g r u v μ R t A G y : ℝ}
    (hg : 1 ≤ g) (hr : 0 < r) (hrg : r ≤ g) (hD : 0 < D) (hm : 0 ≤ μ)
    (hu : 0 < u) (hv : 0 < v) (hR : 0 < R) (ht : 0 < t)
    (odd : ℝ → ℝ)
    (plus : ∀ z, a + 2*z*b - z^2*e + odd z ≤ 0)
    (minus : ∀ z, a + 2*z*b - z^2*e - odd z ≤ 0)
    (he : 0 ≤ e)
    (ha : -a ≤ 18*(24*g^3)*g*u*v*D^2*μ)
    (hb : b = -(2*D^2/r^2)*(∑ i ∈ s, w i * x i ^2))
    (hen : e ≤ 2*g*v*D^2*A^2*G^2)
    (hA : A^2 ≤ 4 / ((R^2+t*u)*(R^2+t*v)))
    (hG : G^2 ≤ (2*g)^2 / (t*(R^2+t*u)*(R^2+t*v)))
    (hy : |y| ≤ ∑ i ∈ s, w i * x i) :
    |y| ≤ 8*g^3*μ^((1:ℝ)/4)*spectral u v R t := by
  have hh := covariance s w x hw mass he hD hr (signs odd plus minus) ha hb hen
  exact (hy.trans (le_abs_self _)).trans (component_bound hm hu hv hg hr.le hrg hR ht hh hA hG)

end
end Bogomolov
