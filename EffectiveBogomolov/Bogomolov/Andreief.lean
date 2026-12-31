import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic

/-! A determinant second moment for products of measures. -/
namespace Bogomolov
open MeasureTheory Matrix Equiv
open scoped ComplexConjugate ENNReal
noncomputable section
variable {I E : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace E]
    (μ : Measure E) [SigmaFinite μ] (v : E → I → ℂ)

def sampleMatrix (x : I → E) : Matrix I I ℂ := Matrix.of fun i j => v (x j) i

def detSign (σ : Perm I) : ℂ := ((Perm.sign σ : ℤ) : ℂ)

theorem sign_double (σ τ : Perm I) : detSign (σ*τ) * detSign τ = detSign σ := by
  unfold detSign
  rw [← Int.cast_mul,← Units.val_mul,Perm.sign_mul,mul_assoc,Int.units_mul_self,mul_one]

theorem det_double_sum (M : Matrix I I ℂ) :
    ∑ τ : Perm I, ∑ σ : Perm I, (detSign σ * detSign τ) * (∏ i, M (σ i) (τ i)) =
      ((Fintype.card I).factorial : ℂ) * M.det := by
  have h (τ : Perm I) :
      ∑ σ : Perm I, (detSign σ * detSign τ) * (∏ i, M (σ i) (τ i)) = M.det := by
    rw [← Equiv.sum_comp (Equiv.mulRight τ) (fun σ => (detSign σ * detSign τ) *
      (∏ i, M (σ i) (τ i))),det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    change detSign (σ*τ) * detSign τ * (∏ i, M (σ (τ i)) (τ i)) =
      detSign σ * ∏ i, M (σ i) i
    rw [sign_double,Equiv.prod_comp τ (fun i => M (σ i) i)]
  simp_rw [h,Finset.sum_const,Finset.card_univ,Fintype.card_perm,nsmul_eq_mul]

variable (w : E → I → ℂ)

omit [MeasurableSpace E] in
theorem det_product_expansion (x : I → E) :
    (sampleMatrix v x).det * (sampleMatrix w x).det =
      ∑ τ : Perm I, ∑ σ : Perm I,
        (detSign σ * detSign τ) * (∏ i, v (x i) (σ i) * w (x i) (τ i)) := by
  rw [det_apply',det_apply',Finset.sum_mul_sum,Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
  simp only [sampleMatrix,Matrix.of_apply,Finset.prod_mul_distrib,detSign]
  ring

theorem det_product_integrable
    (hv : ∀ i j, Integrable (fun x => v x i * w x j) μ) :
    Integrable (fun x => (sampleMatrix v x).det * (sampleMatrix w x).det)
      (Measure.pi fun _ => μ) := by
  simp_rw [det_product_expansion]
  exact integrable_finsetSum _ fun τ _ => integrable_finsetSum _ fun σ _ =>
    (Integrable.fintype_prod (f := fun i x => v x (σ i) * w x (τ i))
      (μ := fun _ => μ) (fun i => hv _ _)).const_mul _

theorem det_product_integral
    (hv : ∀ i j, Integrable (fun x => v x i * w x j) μ) :
    (∫ x : I → E, (sampleMatrix v x).det * (sampleMatrix w x).det
      ∂Measure.pi (fun _ => μ)) =
      ((Fintype.card I).factorial : ℂ) *
        (Matrix.of fun i j => ∫ x, v x i * w x j ∂μ).det := by
  have hi (τ σ : Perm I) : Integrable (fun x : I → E =>
      (detSign σ * detSign τ) * (∏ i, v (x i) (σ i) * w (x i) (τ i)))
      (Measure.pi fun _ => μ) :=
    (Integrable.fintype_prod (f := fun i x => v x (σ i) * w x (τ i))
      (μ := fun _ => μ) (fun i => hv _ _)).const_mul _
  simp_rw [det_product_expansion]
  rw [integral_finsetSum _ (fun τ _ => integrable_finsetSum _ (fun σ _ => hi τ σ)),
    ← det_double_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [integral_finsetSum _ (fun σ _ => hi τ σ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [integral_const_mul,integral_fintype_prod_eq_prod (E := fun _ => E)
    (fun i x => v x (σ i) * w x (τ i))]
  rfl


omit [MeasurableSpace E] in
theorem sample_conj (x : I → E) :
    (sampleMatrix (fun a i => conj (v a i)) x).det = conj (sampleMatrix v x).det := by
  exact (RingHom.map_det (starRingEnd ℂ) _).symm

def secondMatrix : Matrix I I ℂ := Matrix.of fun i j => ∫ x, conj (v x i) * v x j ∂μ

theorem det_norm_moments
    (hv : ∀ i j, Integrable (fun x => conj (v x i) * v x j) μ) :
    Integrable (fun x => ‖(sampleMatrix v x).det‖^2) (Measure.pi fun _ => μ) ∧
    (∫ x : I → E, ‖(sampleMatrix v x).det‖^2 ∂Measure.pi (fun _ => μ)) =
      ((Fintype.card I).factorial : ℝ) * (secondMatrix μ v).det.re := by
  have hi := det_product_integrable μ (fun x i => conj (v x i)) v hv
  have he := det_product_integral μ (fun x i => conj (v x i)) v hv
  simp_rw [sample_conj,mul_comm (conj _) _,Complex.mul_conj,Complex.normSq_eq_norm_sq] at hi
  have hc : ∀ x : I → E, (sampleMatrix (fun x i => conj (v x i)) x).det *
        (sampleMatrix v x).det = (↑(‖(sampleMatrix v x).det‖^2) : ℂ) := by
    intro x
    rw [sample_conj,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp_rw [hc] at he
  rw [integral_complex_ofReal] at he
  have h' := congrArg Complex.re he
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul,sub_zero] at h'
  exact ⟨by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ))] using hi.norm,
    h'⟩

theorem det_norm_lintegral
    (hv : ∀ i j, Integrable (fun x => conj (v x i) * v x j) μ) :
    (∫⁻ x : I → E, ENNReal.ofReal (‖(sampleMatrix v x).det‖^2)
      ∂Measure.pi (fun _ => μ)) =
        ENNReal.ofReal (((Fintype.card I).factorial : ℝ) * (secondMatrix μ v).det.re) := by
  obtain ⟨hi,he⟩ := det_norm_moments μ v hv
  rw [← he,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]

end
end Bogomolov
