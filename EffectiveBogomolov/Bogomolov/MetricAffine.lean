import Bogomolov.MetricFSRatios
import Bogomolov.ChartJacobian

/-! Complex affine coordinates for the Gaussian incidence formula.
The source uses the ordinary product of copies of ℂ, the target is
any distinguished-coordinate affine chart of the linear system. -/

open Matrix MeasureTheory Module MvPolynomial
open scoped ComplexInnerProductSpace ContDiff
namespace Bogomolov
noncomputable section

variable {I J A ι κ : Type*} [Fintype I] [DecidableEq I] [Fintype ι] [DecidableEq ι]
    [AddCommGroup A] {P : A → I → ℂ} {m d : ℕ} (H : PolarizedModel P)
    (Q : QuarticLift I ℂ m) (p : J → MvPolynomial I ℂ)
    (e : polarizationSpace H ≃ₗ[ℂ] (ι → ℂ)) (r : Option κ ≃ J)
    (hp : ∀ j, (p j).IsHomogeneous d) (hn : ∀ a, formsEval p (P a) ≠ 0)
    (hQ : Q.represents P) (he : ∀ u v, hermPair (e u) (e v) = metricHermitian H Q u v)

def fsAffineChart (x : ι → ℂ) :=
  fsRatios r (formsEval p (P (geoUniform H (e.restrictScalars ℝ) x)))

variable [Fintype J]

def fsAffinePotential (d : ℕ) (x : ι → ℂ) := fsDifference H Q p d (e.symm x)

def fsAffineMatrix (d : ℕ) (x : ι → ℂ) :=
  (d:ℂ) • (1 : Matrix ι ι ℂ) + leviMatrix (Pi.basisFun ℂ ι) (fsAffinePotential H Q p e d) x

def fsAffineDensity (d : ℕ) (x : ι → ℂ) : ℝ :=
  ((Fintype.card ι).factorial:ℝ) * (fsAffineMatrix H Q p e d x).det.re

theorem metric_hermPair_basis (i j : ι) :
    hermPair (Pi.basisFun ℂ ι i) (Pi.basisFun ℂ ι j) = if i = j then 1 else 0 := by
  simp [hermPair,Pi.basisFun_apply,Pi.single_apply,eq_comm]

omit [DecidableEq ι] in
theorem fsAffinePotential_periodic (d : ℕ) (u : ι → ℂ)
    (hu : u ∈ geoPeriods H (e.restrictScalars ℝ)) (x : ι → ℂ) :
    fsAffinePotential H Q p e d (u+x) = fsAffinePotential H Q p e d x := by
  rw [fsAffinePotential,fsAffinePotential,map_add]
  exact fsDifference_periodic H Q p d (e.symm u) hu _

variable [Fintype κ] {x : ι → ℂ}

include hp in
omit [DecidableEq ι] [Fintype J] in
theorem fsAffineChart_analytic
    (hx : eval (P (geoUniform H (e.restrictScalars ℝ) x)) (p (r none)) ≠ 0) :
    AnalyticAt ℂ (fsAffineChart H p e r) x :=
  (fsSystemChart_analytic H p r hp (x := e.symm x) hx).comp_of_eq
    (e.symm.toContinuousLinearEquiv.analyticAt x) rfl

include hp in
omit [DecidableEq ι] [Fintype J] in
theorem fsAffineChart_column
    (hx : eval (P (geoUniform H (e.restrictScalars ℝ) x)) (p (r none)) ≠ 0) (i : ι) :
    frameColumns (fsAffineChart H p e r) x i =
      fderiv ℂ (fsSystemChart H p r) (e.symm x) (e.symm (Pi.basisFun ℂ ι i)) := by
  let L := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h : DifferentiableAt ℂ (fsSystemChart H p r) (L x) :=
    (fsSystemChart_analytic H p r hp hx).differentiableAt
  change fderiv ℂ (fsSystemChart H p r ∘ L) x _ = _
  rw [fderiv_comp x h L.differentiableAt,L.fderiv]
  rfl

include hp hn hQ in
omit [DecidableEq ι] in
theorem fsAffinePotential_smooth : ContDiff ℝ ∞ (fsAffinePotential H Q p e d) :=
  (fsDifference_smooth H Q p hp hn hQ).comp
    (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).contDiff

include hp hn hQ he in
theorem fsAffineMatrix_eq
    (hx : eval (P (geoUniform H (e.restrictScalars ℝ) x)) (p (r none)) ≠ 0) :
    fsAffineMatrix H Q p e d x =
      fsGram (fsAffineChart H p e r x) (frameColumns (fsAffineChart H p e r) x) := by
  let L := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ContDiffAt ℝ 2 (fsDifference H Q p d) (L x) :=
    ((fsDifference_smooth H Q p hp hn hQ).of_le (by simp)).contDiffAt
  ext i j
  rw [fsGram,Matrix.of_apply,fsAffineChart_column H p e r hp hx i,
    fsAffineChart_column H p e r hp hx j]
  have h := systemCurvature_chart H Q p r hp hQ (x := e.symm x) hx
    (e.symm (Pi.basisFun ℂ ι i)) (e.symm (Pi.basisFun ℂ ι j))
  refine Eq.trans ?_ h
  simp only [fsAffineMatrix,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
    leviMatrix,Matrix.of_apply,systemCurvature,← he,e.apply_symm_apply,metric_hermPair_basis]
  exact congrArg (fun y : ℂ => (d:ℂ)*(if i = j then 1 else 0) + y)
    (hermitianLevi_linear L hL _ _)

include hp hn hQ he in
theorem fsAffineDensity_eq
    (hx : eval (P (geoUniform H (e.restrictScalars ℝ) x)) (p (r none)) ≠ 0) :
    fsAffineDensity H Q p e d x =
      fsDensity (fsAffineChart H p e r x) (frameColumns (fsAffineChart H p e r) x) := by
  rw [fsAffineDensity,fsAffineMatrix_eq H Q p e r hp hn hQ he hx]
  rfl


include hp hn hQ he in
theorem fsAffineDensity_nonneg (x : ι → ℂ) : 0 ≤ fsAffineDensity H Q p e d x := by
  classical
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (hn (geoUniform H (e.restrictScalars ℝ) x))
  rw [fsAffineDensity_eq H Q p e (Equiv.optionSubtypeNe j) hp hn hQ he (x := x) hj]
  exact fsDensity_nonneg _ _

include hp hn hQ

theorem fsAffineMatrix_continuous : Continuous (fsAffineMatrix H Q p e d) := by
  have hf := fsAffinePotential_smooth H Q p e hp hn hQ
  have hh : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (fsAffinePotential H Q p e d))) :=
    (hf.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
  have h (a c : ι → ℂ) :
      Continuous (fun x => leviPair (fsAffinePotential H Q p e d) x a c) :=
    (((hh.clm_apply contDiff_const).clm_apply contDiff_const).continuous.add
      ((hh.clm_apply contDiff_const).clm_apply contDiff_const).continuous).div_const _
  let b := Pi.basisFun ℂ ι
  apply continuous_const.add
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h₁ := Complex.continuous_ofReal.comp (h (b i) (b j))
  have h₂ := Complex.continuous_ofReal.comp (h (Complex.I • b i) (b j))
  exact (h₁.add (h₂.mul (continuous_const (y := Complex.I)))).congr fun y =>
    Complex.re_add_im (leviMatrix b (fsAffinePotential H Q p e d) y i j)

theorem fsAffineDensity_continuous : Continuous (fsAffineDensity H Q p e d) :=
  continuous_const.mul (Complex.continuous_re.comp
    (fsAffineMatrix_continuous H Q p e hp hn hQ).matrix_det)

theorem fsAffineMatrix_integral :
    (∫ x in geoCell H (e.restrictScalars ℝ), (fsAffineMatrix H Q p e d x).det ∂volume) =
      volume.real (geoCell H (e.restrictScalars ℝ)) • (d:ℂ)^(Fintype.card ι) := by
  have : Countable (geoPeriods H (e.restrictScalars ℝ)) := geoPeriods_countable H _
  unfold fsAffineMatrix
  rw [leviMatrix_integral (geoCell_bounded H _) (geoCell_fundamental H _ volume)
    _ _ (fsAffinePotential_smooth H Q p e hp hn hQ) (fsAffinePotential_periodic H Q p e d),
    Matrix.det_smul,Matrix.det_one,mul_one]

theorem fsAffineDensity_integral :
    (∫ x in geoCell H (e.restrictScalars ℝ), fsAffineDensity H Q p e d x ∂volume) =
      (Fintype.card ι).factorial * (d:ℝ)^(Fintype.card ι) *
      volume.real (geoCell H (e.restrictScalars ℝ)) := by
  have hi : IntegrableOn (fun x => (fsAffineMatrix H Q p e d x).det)
      (geoCell H (e.restrictScalars ℝ)) volume :=
    metric_integrable_bounded (fsAffineMatrix_continuous H Q p e hp hn hQ).matrix_det
      (geoCell_bounded H _)
  have heq := Complex.reCLM.integral_comp_comm hi
  change (∫ x in geoCell H (e.restrictScalars ℝ),
      (fsAffineMatrix H Q p e d x).det.re ∂volume) =
    (∫ x in geoCell H (e.restrictScalars ℝ), (fsAffineMatrix H Q p e d x).det ∂volume).re at heq
  unfold fsAffineDensity
  rw [integral_const_mul,heq,fsAffineMatrix_integral H Q p e hp hn hQ,Complex.smul_re,
    smul_eq_mul,← Complex.ofReal_natCast d,← Complex.ofReal_pow,Complex.ofReal_re]
  ring

include he in
theorem fsAffineDensity_lintegral :
    (∫⁻ x in geoCell H (e.restrictScalars ℝ), ENNReal.ofReal (fsAffineDensity H Q p e d x)) =
      ENNReal.ofReal ((Fintype.card ι).factorial * (d:ℝ)^(Fintype.card ι) *
        volume.real (geoCell H (e.restrictScalars ℝ))) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
      (metric_integrable_bounded (fsAffineDensity_continuous H Q p e hp hn hQ)
        (geoCell_bounded H (e.restrictScalars ℝ)))
      (ae_of_all _ (fsAffineDensity_nonneg H Q p e hp hn hQ he)),
    fsAffineDensity_integral H Q p e hp hn hQ]

end
end Bogomolov
