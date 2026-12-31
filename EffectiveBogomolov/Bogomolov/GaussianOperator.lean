import Bogomolov.GaussianFourier
import Bogomolov.Waves
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Gaussian smoothing by a linear map. The lattice need not split along
the principal axes of the covariance. -/
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Γ : AddSubgroup E}
    {f g : E → ℝ}

def blur (L : E →L[ℝ] E) (f : E → ℝ) (x : E) :=
  ∫ z, f (x + L z) ∂stdGaussian E

theorem blur_mode (L : E →L[ℝ] E) (k : E) (a : ℝ) :
    blur L (wave k a) =
      fun x => Real.exp (- ‖L.adjoint k‖^2/2) * wave k a x := by
  funext x
  have h (z : E) : wave k a (x + L z) = cos (⟪z,L.adjoint k⟫ + (⟪k,x⟫+a)) := by
    rw [wave,inner_add_right, L.adjoint_inner_right, real_inner_comm (L z) k]
    congr 1
    ring
  unfold blur
  simp_rw [h]
  exact gaussian_cos _ _

theorem blur_add (L : E →L[ℝ] E) (hf : Trig Γ f) (hg : Trig Γ g) :
    blur L (fun x => f x + g x) = fun x => blur L f x + blur L g x := by
  funext x
  exact integral_add (hf.integrable_comp (by fun_prop : Measurable fun z => x + L z))
    (hg.integrable_comp (by fun_prop : Measurable fun z => x + L z))

omit [BorelSpace E] in
theorem blur_scale (L : E →L[ℝ] E) (c : ℝ) (f : E → ℝ) :
    blur L (fun x => c*f x) = fun x => c*blur L f x := by
  funext x
  exact integral_const_mul c _

theorem Trig.blur (hf : Trig Γ f) (L : E →L[ℝ] E) : Trig Γ (Bogomolov.blur L f) := by
  induction hf with
  | mode hk a => rw [blur_mode]; exact (Trig.mode hk a).scale _
  | add hf hg ih ig => rw [blur_add L hf hg]; exact ih.add ig
  | scale c hf ih => rw [blur_scale]; exact ih.scale c

theorem blur_direction (hf : Trig Γ f) (L : E →L[ℝ] E) (v : E) :
    blur L (direction v f) = direction v (blur L f) := by
  induction hf with
  | mode hk a =>
    rw [direction_wave,blur_scale,blur_mode,blur_mode,direction_scale (Trig.mode hk a),
      direction_wave]
    exact funext fun _ => mul_left_comm .. 
  | add hf hg ih ig =>
    rw [direction_add hf hg,blur_add L (hf.direction v) (hg.direction v),
      blur_add L hf hg,direction_add (hf.blur L) (hg.blur L),ih,ig]
  | scale c hf ih =>
    rw [direction_scale hf,blur_scale,blur_scale,direction_scale (hf.blur L),ih]

private theorem score_integrable (hf : Trig Γ f) (L : E →L[ℝ] E) (x v : E) :
    Integrable (fun z => ⟪v,z⟫ * f (x + L z)) (stdGaussian E) := by
  obtain ⟨B,hB⟩ := hf.bounded
  have hi : Integrable (fun z => ⟪v,z⟫) (stdGaussian E) := IsGaussian.integrable_id.const_inner v
  exact hi.mul_bdd (hf.smooth.continuous.comp
    (show Continuous fun z => x + L z by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs];exact hB (x + L z))

theorem direction_blur_score (hf : Trig Γ f) (L : E →L[ℝ] E) (v x : E) :
    direction (L v) (blur L f) x = ∫ z, ⟪v,z⟫ * f (x + L z) ∂stdGaussian E := by
  induction hf with
  | @mode k hk a =>
    have h (z : E) : wave k a (x + L z) = cos (⟪z,L.adjoint k⟫ + (⟪k,x⟫+a)) := by
      rw [wave,inner_add_right, L.adjoint_inner_right, real_inner_comm (L z) k]
      congr 1
      ring
    rw [blur_mode,direction_scale (Trig.mode hk a),direction_wave]
    simp_rw [h]
    rw [gaussian_score,L.adjoint_inner_left]
    simp only [wave,add_assoc]
    ring
  | add hf hg ih ig =>
    rw [blur_add L hf hg,direction_add (hf.blur L) (hg.blur L)]
    simp only [mul_add,ih,ig, integral_add (score_integrable hf L x v) (score_integrable hg L x v)]
  | scale c hf ih =>
    rw [blur_scale,direction_scale (hf.blur L)]
    simp only [ih,mul_left_comm (⟪v,_⟫) c,integral_const_mul]

theorem score_constant : 2 / √(2*π) ≤ √(2/3) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [Real.pi_gt_three]

theorem blur_direction_bound (hf : Trig Γ f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (L : E →L[ℝ] E) {v : E} (hv : ‖v‖ = 1) {a : ℝ} (ha : 0 < a)
    (hl : L v = (√(2/3)*a) • v) (x : E) :
    |direction v (blur L f) x| ≤ B/a := by
  have hn : 0 ≤ B := (abs_nonneg _).trans (hb x)
  have hi : Integrable (fun z => |⟪v,z⟫|) (stdGaussian E) :=
    (IsGaussian.integrable_id.const_inner v).abs
  have h := abs_integral_le_integral_abs.trans
    (integral_mono (score_integrable hf L x v).abs (hi.mul_const B)
      (fun z => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)))
  rw [← direction_blur_score hf L v x, integral_mul_const,
    gaussian_abs_inner hv] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right score_constant hn)
  rw [hl,direction,map_smul,smul_eq_mul,abs_mul,
    abs_of_pos (by positivity : 0 < √(2/3)*a), mul_assoc] at h'
  rw [le_div_iff₀ ha,mul_comm]
  exact le_of_mul_le_mul_left h' (by positivity)


theorem blur_bound (hf : Trig Γ f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (L : E →L[ℝ] E) (x : E) : |blur L f x| ≤ B := by
  have h := hf.integrable_comp (μ := stdGaussian E) (by fun_prop : Measurable fun z => x + L z)
  exact abs_integral_le_integral_abs.trans ((integral_mono h.abs (integrable_const B)
    (fun _ => hb _)).trans (by simp))

/-- Factor a Gaussian convolution into three equal covariance steps.
This is proved on Fourier modes, including the constant mode. -/
theorem blur_thirds (hf : Trig Γ f) (L M : E →L[ℝ] E)
    (h : ∀ k : E, ‖L.adjoint k‖^2 = 3*‖M.adjoint k‖^2) :
    blur L f = blur M (blur M (blur M f)) := by
  induction hf with
  | @mode k hk a =>
    simp only [blur_mode,blur_scale,h]
    funext x
    simp only [← mul_assoc,← Real.exp_add]
    ring_nf
  | add hf hg ih ig =>
    rw [blur_add L hf hg,blur_add M hf hg,blur_add M (hf.blur M) (hg.blur M),
      blur_add M ((hf.blur M).blur M) ((hg.blur M).blur M),ih,ig]
  | scale c hf ih => simp only [blur_scale,ih]

end
end Bogomolov
