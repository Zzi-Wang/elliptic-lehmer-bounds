import Bogomolov.MetricTwist
import Bogomolov.MetricEnergy
import Bogomolov.SquareIdentities

/-! Archimedean contributions over all places of a number field. These
use the norm of the unit section of the vertical bundle, the pulled-back
curvature matrices and the product measure. The vertical factor is
trivial at all finite places. -/

open MeasureTheory NumberField Matrix Real
namespace Bogomolov
noncomputable section

variable {E X ι κ K : Type*} [Field K] [NumberField K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [Fintype ι] [Fintype κ]

def TorusSample.verticalUnit (M : TorusSample E X ι κ) (f : E → ℝ) (x y : X) (a : ℂ) :=
  verticalNorm (NormedField.toAbsoluteValue ℂ) (M.verticalWeight f f x y) a

def TorusSample.verticalLog (M : TorusSample E X ι κ) (f : E → ℝ) (x y : X) :=
  -Real.log (M.verticalUnit f x y 1)

theorem TorusSample.verticalLog_eq (M : TorusSample E X ι κ) (f : E → ℝ) :
    M.verticalLog f = M.verticalWeight f f :=
  funext fun _ => funext fun _ => verticalNorm_one _ _

theorem vertical_finite_zero (v : FinitePlace K) (μ : Measure X) (g : X → ℝ) :
    (∫ x, -Real.log (verticalNorm v.val 0 1) * g x ∂μ) = 0 := by
  simp only [verticalNorm_one,zero_mul,integral_zero]

variable [DecidableEq κ]
    (M : InfinitePlace K → TorusSample E X ι κ) (D r : ℝ)
    (A B : Finset ι) (F : InfinitePlace K → E → ℝ)

def archVertical (U V : InfinitePlace K → X → X → Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ) :=
  archMean fun v => (M v).verticalLocal D r ((M v).verticalLog (F v)) (U v) (V v)

theorem archVertical_block :
    archVertical M D r F (fun v => (M v).curvatureBlock A) (fun v => (M v).curvatureBlock B) =
      -(D^2/r^2) * ∑ v, archWeight v * blockIntegral (M v) A B (F v) := by
  unfold archVertical archMean
  simp_rw [TorusSample.verticalLog_eq,TorusSample.verticalLocal_block,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem archVertical_diagonal (hn : (Fintype.card κ:ℝ) = 2*r) (hr : 0 < r) :
    archVertical M D r F (fun _ => standardSquare X κ) (fun v => (M v).diagonalBlock B) =
      D^2/(2*r) * ∑ v, archWeight v * diagonalIntegral (M v) B (F v) := by
  unfold archVertical archMean
  simp_rw [TorusSample.verticalLog_eq,fun v =>
    (M v).verticalLocal_diagonal D r B (F v) hn hr,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem archVertical_centred (hn : (Fintype.card κ:ℝ) = 2*r) (hr : 0 < r)
    (hf : ∀ v, Trig (M v).periods (F v))
    (hc : ∀ v, (∫ x, F v ((M v).p x) ∂(M v).ρ) = 0) :
    archVertical M D r F (fun _ => standardSquare X κ) (fun v => (M v).diagonalBlock B) = 0 := by
  rw [archVertical_diagonal M D r B F hn hr]
  simp only [fun v => diagonalIntegral_zero (M v) B (hf v) (hc v),mul_zero,Finset.sum_const_zero]

theorem archVertical_skew :
    archVertical M D r F (fun v => (M v).diagonalBlock A)
      (fun v => (M v).curvatureBlock B) = 0 := by
  unfold archVertical
  simp only [TorusSample.verticalLocal_skew,archMean_const]

theorem archVertical_energy (hf : ∀ v, Trig (M v).periods (F v)) :
    -archVertical M D r F (fun v => (M v).verticalHessian (F v) (F v))
      (fun v => (M v).diagonalBlock B) =
      D^2/(4*π*r^2) * ∑ v, archWeight v * verticalIntegral (M v) B (F v) := by
  unfold archVertical archMean
  simp only [TorusSample.verticalLog_eq,← Finset.sum_neg_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_neg,(M v).verticalLocal_energy D r B (hf v),mul_left_comm]

theorem archVertical_nonpos (hf : ∀ v, Trig (M v).periods (F v)) :
    archVertical M D r F (fun v => (M v).verticalHessian (F v) (F v))
      (fun v => (M v).diagonalBlock B) ≤ 0 := by
  unfold archVertical archMean
  simp only [TorusSample.verticalLog_eq]
  exact Finset.sum_nonpos fun v _ => mul_nonpos_of_nonneg_of_nonpos (archWeight_pos v).le
    ((M v).verticalLocal_nonpos D r B (hf v))

theorem archVertical_linear_bound {i j : ι} (hi : i ∈ A) (hj : j ∈ B)
    (hD : 0 < D) (hr : 0 < r) (hf : ∀ v, Trig (M v).periods (F v)) :
    (2*D^2/r^2) * (∑ v, archWeight v *
      |pairing (M v).b (M v).ρ (M v).p (M v).T i j (F v)|^2) ≤
      -(2 * archVertical M D r F (fun v => (M v).curvatureBlock A)
        (fun v => (M v).curvatureBlock B)) :=
  arch_linear M archWeight (fun v => (archWeight_pos v).le) hD hr hf hi hj
    (archVertical_block M D r A B F)

variable [DecidableEq ι]

theorem archVertical_energy_bound (q : ι → ℝ) {g C G : ℝ} (j : ι)
    (hq : ∀ i, 0 < q i) (hQ : ∀ v, MeanDiagonal (M v).b (M v).ρ (M v).T q)
    (hn : (Fintype.card ι:ℝ) = 2*g) (hg : 1 ≤ g) (hr : 1 ≤ r)
    (hf : ∀ v, Trig (M v).periods (F v)) (hb : ∀ v y, |F v y| ≤ C)
    (hG : (∑ v, archWeight v * ∫ x, tangentSq (M v).T (M v).p (F v) x ∂(M v).ρ) ≤ G^2) :
    4 * (-archVertical M D r F (fun v => (M v).verticalHessian (F v) (F v))
      (fun v => (M v).diagonalBlock (band q j))) ≤ 2*g*q j*D^2*C^2*G^2 :=
  arch_energy M archWeight (fun v => (archWeight_pos v).le) hq hQ hg hr (hq j)
    (fun _ h => band_eq q h) (band_card q hn j) hf hb hG
    (archVertical_energy M D r (band q j) F hf)

end
end Bogomolov
