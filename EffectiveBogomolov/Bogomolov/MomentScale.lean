import Bogomolov.MomentLimit
import Bogomolov.IntegralWeights
import Bogomolov.HorizontalScale

/-! Exact cancellation of the two tensor weights and the perturbing
denominator in the normalized vertical variation. -/
open Set Module LinearMap MeasureTheory Topology Filter
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E ι : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (b : OrthonormalBasis ι ℝ E)

def momentPolynomial (D r L E t : ℝ) :=
  -2*t*(D^2/r^2)*L + t^2/(2*Real.pi)*(D^2/r^2)*E

def momentTest (Q R : E →L[ℝ] E) (ε : ℝ) (U V : Module.End ℝ E)
    (W : SquareWeights) (x y D r t : ℝ) :=
  D^2 * metricProjectedForm (r⁻¹ • Q) (r⁻¹ • R) 0 (r⁻¹*ε)
    U V W (W.a*x*t) / horizontalScale W x y

theorem momentTest_eq (Q R : E →L[ℝ] E) (ε : ℝ) (U V : Module.End ℝ E)
    (W : SquareWeights) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (D r t : ℝ) :
    momentTest Q R ε U V W x y D r t = momentPolynomial D r
      (trace ℝ E (Q.toLinearMap*polarizationGram U*Q.toLinearMap*polarizationGram V)/(x*y))
      (ε * (trace ℝ E (R.toLinearMap * polarizationGram V)/y +
        W.l/(W.b*y)*trace ℝ E R.toLinearMap)) t := by
  have h₁ := W.ha
  have h₂ := W.hb
  have hs (X : E →L[ℝ] E) : (r⁻¹ • X).toLinearMap = r⁻¹ • X.toLinearMap := rfl
  simp only [momentTest,metricProjectedForm,arithPadded,polarizationGram,horizontalScale,hs,
    momentPolynomial,mul_zero,zero_mul,mul_add,mul_one,
    smul_mul_assoc,mul_smul_comm,map_smul,map_add,smul_eq_mul]
  by_cases hr : r = 0
  · simp [hr]
  field_simp
  ring

theorem WeightLimits.pad {x y s : ℕ → ℝ} {W : ℕ → SquareWeights}
    {α γ z : ℝ} (h : WeightLimits x y α γ z W s) (hγ : γ ≠ 0) :
    Tendsto (fun n => (W n).l/((W n).b*y n)) atTop (𝓝 0) := by
  have hl := h.last.div h.right hγ
  rw [zero_div] at hl
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  exact div_div_div_cancel_right₀ (h.positive n).ne' _ _

end
end Bogomolov
