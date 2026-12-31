import Bogomolov.ChartGauss

/-! Gaussian integration on the incidence relation of complex
hyperplanes through [1:z]. The factor r! comes from Andréief's identity. -/
namespace Bogomolov
open Matrix MeasureTheory Real
open scoped ComplexConjugate ENNReal
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (z : I → ℂ) (v : J → I → ℂ)

def fsGram : Matrix J J ℂ := Matrix.of fun i j => fsPair z (v i) (v j)

def weightedEvaluation (x : I → ℂ) (j : J) :=
  ((Real.sqrt (chartWeight z x) : ℝ) : ℂ) * (x ⬝ᵥ v j)

omit [Fintype J] [DecidableEq J] in
theorem weighted_pair (x : I → ℂ) (i j : J) :
    conj (weightedEvaluation z v x i) * weightedEvaluation z v x j =
      chartMoment z (v i) (v j) x := by
  rw [weightedEvaluation,weightedEvaluation,map_mul,Complex.conj_ofReal,chartMoment]
  have h : ((Real.sqrt (chartWeight z x) : ℂ))^2 = (chartWeight z x:ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (chartWeight_pos z x).le]
  rw [← h]
  ring

omit [Fintype J] [DecidableEq J] in
theorem fsGram_second : secondMatrix volume (weightedEvaluation z v) = fsGram z v := by
  ext i j : 1
  simp only [secondMatrix,Matrix.of_apply,weighted_pair,chartMoment_integral,fsGram]

def cutMatrix (x : J → I → ℂ) : Matrix J J ℂ := Matrix.of fun i j => x i ⬝ᵥ v j

theorem weight_det (x : J → I → ℂ) :
    ‖(sampleMatrix (weightedEvaluation z v) x).det‖^2 =
      (∏ i, chartWeight z (x i)) * ‖(cutMatrix v x).det‖^2 := by
  let a : J → ℂ := fun i => Real.sqrt (chartWeight z (x i))
  have he : sampleMatrix (weightedEvaluation z v) x =
      Matrix.of (fun i j => a j * (cutMatrix v x)ᵀ i j) := rfl
  rw [he,Matrix.det_mul_row,Matrix.det_transpose,norm_mul,mul_pow,norm_prod,← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show a i = (Real.sqrt (chartWeight z (x i)) : ℂ) from rfl,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt (chartWeight_pos z _).le]

def fsDensity : ℝ := ((Fintype.card J).factorial:ℝ) * (fsGram z v).det.re

theorem chart_gram_integral :
    (∫⁻ x : J → I → ℂ, ENNReal.ofReal (∏ i, chartWeight z (x i)) *
        ENNReal.ofReal (‖(cutMatrix v x).det‖^2)) =
      ENNReal.ofReal (fsDensity z v) := by
  have hv (i j : J) :
      Integrable (fun x => conj (weightedEvaluation z v x i) * weightedEvaluation z v x j) := by
    simp_rw [weighted_pair]
    exact chartMoment_int z _ _
  have hh := det_norm_lintegral volume _ hv
  rw [fsGram_second] at hh
  have hw (x : J → I → ℂ) : 0 ≤ ∏ i, chartWeight z (x i) :=
    Finset.prod_nonneg fun _ _ => (chartWeight_pos _ _).le
  refine Eq.trans ?_ hh
  apply lintegral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [weight_det]
  exact (ENNReal.ofReal_mul (hw x)).symm

theorem fsDensity_nonneg : 0 ≤ fsDensity z v := by
  have hv (i j : J) :
      Integrable (fun x => conj (weightedEvaluation z v x i) * weightedEvaluation z v x j) := by
    simp_rw [weighted_pair]
    exact chartMoment_int z _ _
  have hh := (det_norm_moments volume _ hv).2
  rw [fsGram_second] at hh
  unfold fsDensity
  rw [← hh]
  exact integral_nonneg fun _ => sq_nonneg _

end
end Bogomolov
