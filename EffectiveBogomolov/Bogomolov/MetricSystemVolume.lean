import Bogomolov.MetricSystem

/-! Integral of the actual Fubini--Study determinant on a projective
abelian group. The frame is orthonormal for the canonical metric and
the integration cell is the one constructed from the uniformization. -/

open MeasureTheory Matrix Module InnerProductSpace MvPolynomial
open scoped ComplexInnerProductSpace ContDiff
namespace Bogomolov
noncomputable section
attribute [local instance] InnerProductSpace.complexToReal

variable {I J A E ι : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    [AddCommGroup A] {P : A → I → ℂ} {d m : ℕ}
    (H : PolarizedModel P) (Q : QuarticLift I ℂ m) (p : J → MvPolynomial I ℂ)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [Fintype ι] [DecidableEq ι]
    (e : polarizationSpace H ≃ₗ[ℂ] E) (b : OrthonormalBasis ι ℂ E)
    (hp : ∀ j, (p j).IsHomogeneous d) (hn : ∀ a, formsEval p (P a) ≠ 0)
    (hQ : Q.represents P) (he : ∀ u v, ⟪e u,e v⟫_ℂ = metricHermitian H Q u v)

def fsMatrix (d : ℕ) (x : E) : Matrix ι ι ℂ :=
  Matrix.of fun i j => systemCurvature H Q p d (e.symm x) (e.symm (b i)) (e.symm (b j))

def fsPullbackPotential (d : ℕ) (x : E) := fsDifference H Q p d (e.symm x)

omit [FiniteDimensional ℂ E] in
theorem fsPullback_periodic (d : ℕ) (u : E) (hu : u ∈ geoPeriods H (e.restrictScalars ℝ))
    (x : E) : fsPullbackPotential H Q p e d (u+x) = fsPullbackPotential H Q p e d x := by
  rw [fsPullbackPotential,fsPullbackPotential,map_add]
  exact fsDifference_periodic H Q p d (e.symm u) hu _

include hp hn hQ in
theorem fsPullback_smooth : ContDiff ℝ ∞ (fsPullbackPotential H Q p e d) :=
  (fsDifference_smooth H Q p hp hn hQ).comp
    (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).contDiff

include hp hn hQ he

theorem fsMatrix_eq (x : E) :
    fsMatrix H Q p e b d x = (d:ℂ) • (1 : Matrix ι ι ℂ) +
      leviMatrix b (fsPullbackPotential H Q p e d) x := by
  let L := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hf : ContDiffAt ℝ 2 (fsDifference H Q p d) (L x) :=
    ((fsDifference_smooth H Q p hp hn hQ).of_le (by simp)).contDiffAt
  ext i j
  simp only [fsMatrix,systemCurvature,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply,smul_eq_mul,leviMatrix,← he,e.apply_symm_apply,b.inner_eq_ite]
  exact congrArg (fun y : ℂ => (d:ℂ) * (if i = j then 1 else 0) + y)
    (hermitianLevi_linear L hf (b i) (b j)).symm

variable [MeasurableSpace E] [BorelSpace E]

theorem fsMatrix_integral :
    (∫ x in geoCell H (e.restrictScalars ℝ), (fsMatrix H Q p e b d x).det ∂volume) =
      volume.real (geoCell H (e.restrictScalars ℝ)) • (d:ℂ)^(Fintype.card ι) := by
  have : Countable (geoPeriods H (e.restrictScalars ℝ)) := geoPeriods_countable H _
  simp_rw [fsMatrix_eq H Q p e b hp hn hQ he]
  rw [leviMatrix_integral (geoCell_bounded H _) (geoCell_fundamental H _ volume)
    b _ (fsPullback_smooth H Q p e hp hn hQ) (fsPullback_periodic H Q p e d),
    Matrix.det_smul,Matrix.det_one,mul_one]

omit [MeasurableSpace E] [BorelSpace E] in
theorem fsMatrix_continuous : Continuous (fsMatrix H Q p e b d) := by
  have hf := fsPullback_smooth H Q p e hp hn hQ
  have hh : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (fsPullbackPotential H Q p e d))) :=
    (hf.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
  have h (a c : E) : Continuous (fun x => leviPair (fsPullbackPotential H Q p e d) x a c) :=
    (((hh.clm_apply contDiff_const).clm_apply contDiff_const).continuous.add
      ((hh.clm_apply contDiff_const).clm_apply contDiff_const).continuous).div_const _
  rw [funext (fsMatrix_eq H Q p e b hp hn hQ he)]
  apply continuous_const.add
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h₁ := Complex.continuous_ofReal.comp (h (b i) (b j))
  have h₂ := Complex.continuous_ofReal.comp (h (Complex.I • b i) (b j))
  exact (h₁.add (h₂.mul (continuous_const (y := Complex.I)))).congr fun x =>
    Complex.re_add_im (leviMatrix b (fsPullbackPotential H Q p e d) x i j)

theorem fsMatrix_det_integrable :
    IntegrableOn (fun x => (fsMatrix H Q p e b d x).det)
      (geoCell H (e.restrictScalars ℝ)) volume :=
  metric_integrable_bounded (fsMatrix_continuous H Q p e b hp hn hQ he).matrix_det
    (geoCell_bounded H _)

end
end Bogomolov
