import Bogomolov.MetricExtVariation

/-! Application to the covariance inequality. All geometric and vertical
slots are computed, leaving the horizontal nef and product identities
and the arithmetic index inequality as separate requirements. -/

open NumberField MeasureTheory
namespace Bogomolov
noncomputable section

variable {E X K ι κ L : Type*} [Field K] [NumberField K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [AddCommGroup L] [Module ℝ L]
    (M : InfinitePlace K → TorusSample E X ι κ)
    (J : InfinitePlace K → E ≃ₗᵢ[ℝ] E) (q : ι → ℝ) (D r : ℝ)
    (H : TripleForm L) (l : MetricSlot ι → L) (h₀ : ι → ℝ) (h : ι → ι → ℝ)

def squareMetricIdentities
    (hn : (Fintype.card κ:ℝ) = 2*r) (hr : 0 < r)
    (hQ : ∀ v, MeanDiagonal (M v).b (M v).ρ (M v).T q)
    (hp : ∀ v, (M v).complexPlanes (J v))
    (hS : H.nef (l .standard)) (ha : ∀ i, H.nef (l (.axis i)))
    (hplus : ∀ i, H.nef (l (.axis i) + l (.off i)))
    (hminus : ∀ i, H.nef (l (.axis i) - l (.off i)))
    (hsq : ∀ i j, H.ar (l (.axis i)) (l (.axis i)) (l (.axis j)) =
      2*(h i i*bandDegree q D r j + h i j*bandDegree q D r i + h i j*bandDegree q D r i))
    (hprod : ∀ i j, H.ar (l .standard) (l (.axis i)) (l (.axis j)) =
      2*(h₀ i*bandDegree q D r j + h₀ j*bandDegree q D r i + h i j*D)) :
    SquareIdentities M archWeight q D r (squareMetricExtension M J q D r H l) where
  S := metricHoriz .standard
  axis i := metricHoriz (.axis i)
  off i := metricHoriz (.off i)
  vertical := metricTestClass M
  h0 := h₀
  h := h
  nefS := squareMetricExtension_nef M J q D r H l hS
  nefAxis i := squareMetricExtension_nef M J q D r H l (ha i)
  plus i := squareMetricExtension_plus M J q D r H l (hplus i)
  minus i := squareMetricExtension_minus M J q D r H l (hminus i)
  diagonal j := by
    rw [squareMetricExtension_geo,squareGeometric_diagonal M q D r hn hr hQ]
  skew j := by rw [squareMetricExtension_geo,squareGeometric_skew]
  mixed i j := by rw [squareMetricExtension_geo,squareGeometric_mixed]
  block i j := by rw [squareMetricExtension_geo,squareGeometric_block]
  square i j := by rw [squareMetricExtension_horizontal,hsq]
  product i j := by rw [squareMetricExtension_horizontal,hprod]
  trivial := squareMetricExtension_trivial M J q D r H l
  diagonalVariation F hF j := by
    rw [metricTestClass_of_trig M hF,squareMetricExtension_first,
      firstVariation_diagonal M q D r _ hn hr]
  blockVariation F hF i j := by
    rw [metricTestClass_of_trig M hF,squareMetricExtension_first,firstVariation_block]
  energyVariation F hF j := by
    rw [metricTestClass_of_trig M hF,squareMetricExtension_second,
      secondVariation_energy M J q D r _ hp]

theorem squareMetricCovariance {g μ : ℝ}
    (hn : (Fintype.card κ:ℝ) = 2*r) (hr : 1 ≤ r)
    (hN : (Fintype.card ι:ℝ) = 2*g) (hg : 1 ≤ g) (hD : 0 < D) (hm : 0 ≤ μ)
    (hq : ∀ i, 0 < q i) (hQ : ∀ v, MeanDiagonal (M v).b (M v).ρ (M v).T q)
    (hp : ∀ v, (M v).complexPlanes (J v))
    (hS : H.nef (l .standard)) (ha : ∀ i, H.nef (l (.axis i)))
    (hplus : ∀ i, H.nef (l (.axis i) + l (.off i)))
    (hminus : ∀ i, H.nef (l (.axis i) - l (.off i)))
    (hsq : ∀ i j, H.ar (l (.axis i)) (l (.axis i)) (l (.axis j)) =
      2*(h i i*bandDegree q D r j + h i j*bandDegree q D r i + h i j*bandDegree q D r i))
    (hprod : ∀ i j, H.ar (l .standard) (l (.axis i)) (l (.axis j)) =
      2*(h₀ i*bandDegree q D r j + h₀ j*bandDegree q D r i + h i j*D))
    (height : ∀ i, h₀ i ≤ g*D*μ)
    (mixed : ∀ i j, q i ≤ q j → h i j ≤ (24*g^3)*q j*D*μ)
    (index : ∀ j, let R := squareMetricExtension M J q D r H l
       R.IndexAt (metricHoriz (.axis j) + metricHoriz (.off j)) ∧
       R.IndexAt (metricHoriz (.axis j) - metricHoriz (.off j))) :
    PlaceCovariance M archWeight q g r μ :=
  (squareMetricIdentities M J q D r H l h₀ h hn (zero_lt_one.trans_le hr)
    hQ hp hS ha hplus hminus hsq hprod).covariance
      (fun v => (archWeight_pos v).le) (archWeight_sum K) hq hQ hN hg hr hD hm height mixed index

end
end Bogomolov
