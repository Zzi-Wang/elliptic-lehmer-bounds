import Bogomolov.GaussianLaw
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Gaussian convolution and differentiation on a single Fourier mode.
For higher derivatives we will use three independent pieces of the time
parameter and the sharp first absolute moment of a real normal. -/
open MeasureTheory ProbabilityTheory Module Real Set Filter Topology
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

theorem normal_abs :
    (∫ x, |x| ∂gaussianReal 0 1) = 2 / √(2*π) := by
  have h : (∫ x : ℝ in Ioi 0, x * Real.exp (-(1/2:ℝ)*x^2)) = 1 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat,Complex.ofReal_pow]
    have hb : 0 < (1/2:ℂ).re := by
      rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast; rfl,Complex.ofReal_re]
      norm_num
    rw [integral_mul_cexp_neg_mul_sq hb]
    norm_num
  have he (x : ℝ) : gaussianPDFReal 0 1 x • |x| =
      (√(2*π))⁻¹ * (|x| * Real.exp (-(1/2:ℝ)*|x|^2)) := by
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,smul_eq_mul,sq_abs]
    rw [show -(x^2) / 2 = -(1/2:ℝ)*x^2 by ring]
    ring
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [he]
  rw [integral_const_mul,integral_comp_abs (f := fun x => x*Real.exp (-(1/2:ℝ)*x^2)),h]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussian_abs_inner {v : E} (hv : ‖v‖ = 1) :
    (∫ z, |⟪v,z⟫| ∂stdGaussian E) = 2 / √(2*π) := by
  let L : StrongDual ℝ E := innerSL ℝ v
  have hn : ‖L‖ = 1 := by simpa [L] using hv
  have he := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) L
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, hn, one_pow,
    Real.toNNReal_one] at he
  rw [← normal_abs,← he,integral_map (by fun_prop) (by fun_prop)]
  rfl

theorem gaussian_cos (k : E) (a : ℝ) :
    (∫ z, Real.cos (⟪z,k⟫ + a) ∂stdGaussian E) =
      Real.exp (- ‖k‖^2/2) * Real.cos a := by
  let f (z : E) := Complex.exp (↑(⟪z,k⟫ + a) * Complex.I)
  have hi : Integrable f (stdGaussian E) := Integrable.of_bound (by unfold f; fun_prop) 1
    (Eventually.of_forall fun z => (Complex.norm_exp_ofReal_mul_I _).le)
  have he (z : E) : f z = Complex.exp (↑⟪z,k⟫ * Complex.I) *
      Complex.exp (↑a * Complex.I) := by
    unfold f
    rw [Complex.ofReal_add,add_mul,Complex.exp_add]
  have h := integral_re hi
  simp only [RCLike.re_to_complex] at h
  simp_rw [he] at h
  rw [integral_mul_const, ← charFun_apply, charFun_stdGaussian] at h
  simp only [← Complex.exp_add, ← add_mul,← Complex.ofReal_add,
    Complex.exp_ofReal_mul_I_re] at h
  convert h using 1
  rw [Complex.exp_add,show -((‖k‖:ℝ):ℂ)^2/2 = ((-‖k‖^2/2:ℝ):ℂ) by push_cast; rfl,
    ← Complex.ofReal_exp,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]

theorem gaussian_sin (k : E) (a : ℝ) :
    (∫ z, Real.sin (⟪z,k⟫ + a) ∂stdGaussian E) =
      Real.exp (- ‖k‖^2/2) * Real.sin a := by
  simpa only [← add_sub_assoc, Real.cos_sub_pi_div_two] using gaussian_cos k (a-π/2)

/-- The Gaussian score identity in one arbitrary direction, including
frequencies not aligned with that direction. -/
theorem gaussian_score (k v : E) (a : ℝ) :
    (∫ z, ⟪v,z⟫ * Real.cos (⟪z,k⟫ + a) ∂stdGaussian E) =
      ⟪k,v⟫ * (Real.exp (- ‖k‖^2/2) * Real.cos (a+π/2)) := by
  let b (t : ℝ) := k + t • v
  let F (t : ℝ) (z : E) := Real.sin (⟪z,b t⟫ + a)
  let G (t : ℝ) (z : E) := ⟪v,z⟫ * Real.cos (⟪z,b t⟫ + a)
  have db (t : ℝ) : HasDerivAt b v t := by
    simpa [b] using ((hasDerivAt_id' t).smul_const v).const_add k
  have dF (t : ℝ) (z : E) : HasDerivAt (fun s => F s z) (G t z) t := by
    have h := (((hasDerivAt_const t z).inner ℝ (db t)).add_const a).sin
    simpa [G,F,real_inner_comm z v,mul_comm] using h
  have hi : Integrable (fun z => |⟪v,z⟫|) (stdGaussian E) :=
    (IsGaussian.integrable_id.const_inner v).abs
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := stdGaussian E) (x₀ := 0) (F := F) (F' := G) (s := univ) univ_mem
    (Eventually.of_forall fun t => by unfold F; fun_prop)
    (Integrable.of_bound (by unfold F; fun_prop) 1 (Eventually.of_forall fun z =>
      by rw [Real.norm_eq_abs];exact Real.abs_sin_le_one _))
    (by unfold G; fun_prop)
    (Eventually.of_forall fun z t _ => by
      unfold G
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    hi (Eventually.of_forall fun z t _ => dF t z)).2
  have he : (fun t => ∫ z, F t z ∂stdGaussian E) =
      fun t => Real.exp (- ‖b t‖^2/2) * Real.sin a := funext fun t => gaussian_sin _ _
  rw [he] at h
  have ht := h.unique ((((db 0).norm_sq.neg.div_const 2).exp).mul_const (Real.sin a))
  simp only [G,b,Pi.neg_apply,zero_smul,add_zero] at ht
  rw [ht, Real.cos_add_pi_div_two]
  ring
end
end Bogomolov
