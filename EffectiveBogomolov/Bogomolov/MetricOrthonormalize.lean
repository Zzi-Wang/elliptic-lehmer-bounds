import Bogomolov.MetricSectionGram
import Mathlib.Analysis.Matrix.Order

/-! The orthonormalizing matrix and covariance of the integrated
section Gram matrix under every complex change of coordinates. -/

open Set Filter Topology Module MeasureTheory MvPolynomial Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder
namespace Bogomolov
noncomputable section

variable {I J A E : Type*} [Fintype J] [DecidableEq J]

theorem metricOrthonormalize {G : Matrix J J ℂ} (hG : G.PosDef) :
    ∃ Z : Matrix J J ℂ, Zᴴ * G * Z = 1 := by
  obtain ⟨Y,hy,h⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp
    hG.isStrictlyPositive
  have hY := Y.mul_nonsing_inv ((Y.isUnit_iff_isUnit_det).mp hy)
  refine ⟨Y⁻¹,?_⟩
  rw [h,star_eq_conjTranspose,← Matrix.mul_assoc,← Matrix.conjTranspose_mul,hY,
    Matrix.conjTranspose_one,one_mul,hY]

theorem metricOrthonormalize_det {G Z : Matrix J J ℂ} (h : Zᴴ * G * Z = 1) :
    (‖Z.det‖^2:ℝ) * G.det.re = 1 := by
  have hh := congrArg Matrix.det h
  rw [det_mul,det_mul,det_conjTranspose,det_one,Complex.star_def,
    mul_right_comm,mul_comm (conj Z.det),Complex.mul_conj,Complex.normSq_eq_norm_sq] at hh
  exact (Complex.re_ofReal_mul _ _).symm.trans ((congrArg Complex.re hh).trans Complex.one_re)

def metricChangeSections (p : J → MvPolynomial I ℂ) (Z : Matrix J J ℂ) (j : J) :=
  metricCoefSum p (Z.col j)

omit [DecidableEq J] in
theorem metricChangeSections_homogeneous {p : J → MvPolynomial I ℂ} {n : ℕ}
    (hp : ∀ i, (p i).IsHomogeneous n) (Z : Matrix J J ℂ) (j : J) :
    (metricChangeSections p Z j).IsHomogeneous n := metricCoefSum_homogeneous hp _

omit [DecidableEq J] in
theorem metricChangeSections_sum (p : J → MvPolynomial I ℂ) (Z : Matrix J J ℂ) (z : J → ℂ) :
    metricCoefSum (metricChangeSections p Z) z = metricCoefSum p (Z *ᵥ z) := by
  simp only [metricChangeSections,metricCoefSum,Finset.smul_sum,mulVec,dotProduct,
    Matrix.col,Matrix.transpose_apply,Finset.sum_smul,smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

variable [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P) {m : ℕ} (Q : QuarticLift I ℂ m)
    (hQ : Q.represents P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A} (hs : IntegralProper P S)
    (F : E → ℝ) (hF : ContDiff ℝ 2 F)
    (hper : ∀ g ∈ geoPeriods H e, ∀ x, F (g+x) = F x) (t : ℝ)
    {n : ℕ} {p : J → MvPolynomial I ℂ} (hp : ∀ j, (p j).IsHomogeneous n)

omit [DecidableEq J] in
include hQ hs hF hp in
theorem metricSectionGram_change (Z : Matrix J J ℂ) :
    metricSectionGram H Q e S F t n (metricChangeSections p Z) =
      Zᴴ * metricSectionGram H Q e S F t n p * Z := by
  ext i j
  have h := metricSectionGram_pair H Q hQ e hs F hF t hp (Z.col i) (Z.col j)
  rw [Matrix.mul_assoc]
  exact h.symm

include hQ hs hF hp in
theorem metricSectionGram_orthonormal (h : metricSectionGram H Q e S F t n p = 1) :
    MetricOrthonormal H Q e S F t n p := by
  refine ⟨hp,fun z => ?_⟩
  apply Complex.ofReal_injective
  rw [← metricSectionGram_sq H Q hQ e hs F hF t hp,h,Matrix.one_mulVec,
    dotProduct,Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Pi.star_apply,Complex.star_def,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,mul_comm]

include hQ hs hF hp hper in
theorem metricSectionGram_orthonormalize (h : MetricSectionIndependent P S p) :
    ∃ Z : Matrix J J ℂ, Zᴴ * metricSectionGram H Q e S F t n p * Z = 1 ∧
      MetricOrthonormal H Q e S F t n (metricChangeSections p Z) := by
  obtain ⟨Z,hZ⟩ := metricOrthonormalize (metricSectionGram_posDef H Q hQ e hs F hF hper t hp h)
  refine ⟨Z,hZ,metricSectionGram_orthonormal H Q hQ e hs F hF t
    (metricChangeSections_homogeneous hp Z) ?_⟩
  rw [metricSectionGram_change H Q hQ e hs F hF t hp,hZ]

end
end Bogomolov
