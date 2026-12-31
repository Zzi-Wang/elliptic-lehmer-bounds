import Bogomolov.MetricDeterminant

/-! The integral of the determinant of a translated Hermitian form is
unchanged by adding the Levi matrix of a smooth periodic potential.
The factor 2π here is the same factor used in the canonical curvature. -/

open Matrix MeasureTheory
open scoped ContDiff
namespace Bogomolov
noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] {f g : E → ℝ} {Γ : AddSubgroup E}

def hermitianLevi (f : E → ℝ) (x u v : E) : ℂ :=
  ⟨leviPair f x u v,leviPair f x (Complex.I • u) v⟩

variable [FiniteDimensional ℝ E]

def metricComplexRow (u : E) : (E →L[ℝ] ℝ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun d => ⟨d u / (2*Real.pi),d (Complex.I • u) / (2*Real.pi)⟩
      map_add' := by
        intro a b
        apply Complex.ext
        · exact add_div _ _ _
        · exact add_div _ _ _
      map_smul' := by
        intro r a
        apply Complex.ext
        · rw [RingHom.id_apply,Complex.smul_re]
          exact mul_div_assoc r _ _
        · rw [RingHom.id_apply,Complex.smul_im]
          exact mul_div_assoc r _ _ }

def leviRow (f : E → ℝ) (u x : E) := metricComplexRow u (fderiv ℝ f x)

omit [IsScalarTower ℝ ℂ E] in
theorem leviRow_periodic (u : E) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ y ∈ Γ, ∀ x, f (y+x) = f x) : MetricPeriodic Γ (leviRow f u) := by
  refine ⟨(metricComplexRow u).contDiff.comp (hf.fderiv_right (by simp)),fun y hy x => ?_⟩
  unfold leviRow
  rw [← fderiv_comp_add_left (𝕜 := ℝ) (f := f) y,funext (hp y hy)]

omit [IsScalarTower ℝ ℂ E] in
theorem leviRow_derivative {x : E} (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    fderiv ℝ (leviRow f u) x v =
      Complex.mk (fderiv ℝ (fderiv ℝ f) x v u / (2*Real.pi))
        (fderiv ℝ (fderiv ℝ f) x v (Complex.I • u) / (2*Real.pi)) := by
  have h := (metricComplexRow u).hasFDerivAt.comp x
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  change fderiv ℝ (metricComplexRow u ∘ fderiv ℝ f) x v = _
  rw [h.fderiv]
  rfl

omit [IsScalarTower ℝ ℂ E] in
theorem leviRow_partial {x : E} (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    metricPartial v (Complex.I • v) (leviRow f u) x = hermitianLevi f x u v := by
  have hs := hf.isSymmSndFDerivAt (by simp)
  have hn (a b : E) : fderiv ℝ (fderiv ℝ f) x (-a) b = -fderiv ℝ (fderiv ℝ f) x a b := by
    rw [map_neg]; rfl
  rw [metricPartial,leviRow_derivative hf,leviRow_derivative hf]
  apply Complex.ext
  · simp only [Complex.sub_re,Complex.I_mul_re,hermitianLevi,leviPair]
    rw [hs v u,hs (Complex.I • v) (Complex.I • u)]
    ring
  · simp only [Complex.sub_im,Complex.I_mul_im,hermitianLevi,leviPair,smul_smul,
      Complex.I_mul_I,neg_smul,one_smul,hn]
    rw [hs v (Complex.I • u),hs (Complex.I • v) u]
    ring

variable [Fintype ι] [DecidableEq ι] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {S : Set E} [Countable Γ]
    (hs : Bornology.IsBounded S) (hS : IsAddFundamentalDomain Γ S μ)
    (u : ι → E) (C : Matrix ι ι ℂ)

def leviMatrix (u : ι → E) (f : E → ℝ) (x : E) : Matrix ι ι ℂ :=
  Matrix.of fun i j => hermitianLevi f x (u i) (u j)

include hs hS in
omit [IsScalarTower ℝ ℂ E] in
theorem leviMatrix_integral (hf : ContDiff ℝ ∞ f) (hp : ∀ y ∈ Γ, ∀ x, f (y+x) = f x) :
    (∫ x in S, (C + leviMatrix u f x).det ∂μ) = μ.real S • C.det := by
  have h := metric_det_integral u (fun i => Complex.I • u i) C (fun i => leviRow f (u i))
    hs hS (fun i => leviRow_periodic _ hf hp)
  refine Eq.trans (integral_congr_ae ?_) h
  refine ae_of_all _ fun x => congrArg Matrix.det ?_
  ext i j
  rw [Matrix.add_apply,leviMatrix,Matrix.of_apply,Matrix.of_apply,
    leviRow_partial (hf.contDiffAt.of_le (by simp))]

end
end Bogomolov
