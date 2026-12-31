import Bogomolov.MomentPolynomial
import Bogomolov.CovarianceLevels

/-! Reduction of the archimedean covariance estimate to averaged
inequalities for the actual spectral test polynomials. -/
open Set Module MeasureTheory
namespace Bogomolov
noncomputable section

variable {E X ι κ V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype ι] [Fintype κ] [Fintype V] [DecidableEq ι]
    (M : V → TorusSample E X ι κ) (w : V → ℝ)
    {q : ι → ℝ} {g r D μ : ℝ}

def TorusSample.momentValue (N : TorusSample E X ι κ)
    (q : ι → ℝ) (i j : ι) (f : E → ℝ) (D r t : ℝ) :=
  momentPolynomial D r (N.linearMoment (band q i) (band q j) f)
    (-(N.energyMoment (band q j) f)) t

theorem moment_covariance
    (hw : ∀ v, 0 ≤ w v) (hs : ∑ v, w v = 1)
    (hD : 0 < D) (hr : 1 ≤ r) (hn : (Fintype.card ι : ℝ) = 2*g)
    (hq : ∀ i, 0 < q i) (hQ : ∀ v, MeanDiagonal (M v).b (M v).ρ (M v).T q)
    (h : ∀ i j, q i ≤ q j → ∀ F : V → E → ℝ, (∀ v, Trig (M v).periods (F v)) →
        (∀ v, (∫ x, F v ((M v).p x) ∂(M v).ρ) = 0) →
        ∀ A : ℝ, (∀ v x, |F v x| ≤ A) → ∀ t,
          (∑ v, w v * (M v).momentValue q i j (F v) D r t) ≤ 432*g^4*q i*q j*D^2*μ) :
    PlaceCovariance M w q g r μ := by
  have hg : 0 ≤ g := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  apply covariance_of_ordered
  intro i j hij F A G hf h0 hb hG
  have he (v : V) := (M v).energyMoment_bounds (hQ v) hn (hf v) (hb v) j (hq j).le
  refine momentPolynomial_cov w
    (fun v => (M v).linearMoment (band q i) (band q j) (F v))
    (fun v => (M v).energyMoment (band q j) (F v))
    (fun v => |pairing (M v).b (M v).ρ (M v).p (M v).T i j (F v)|)
    hw hs hD hr (fun v => (M v).linearMoment_lower (hf v) (band_self q i) (band_self q j))
      (fun v => (he v).1) ?_ (h i j hij F hf h0 A hb)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hG (by have := hq j; positivity))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [mul_left_comm _ (w v)]
  exact mul_le_mul_of_nonneg_left (he v).2 (hw v)

end
end Bogomolov
