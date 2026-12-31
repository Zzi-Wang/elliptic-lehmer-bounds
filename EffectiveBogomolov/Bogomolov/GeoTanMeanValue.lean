import Bogomolov.GeoTanPeriodBall
import Bogomolov.GeoTanStationary

/-! Uniform pointwise control by one period integral for Laplacian
subsolutions on a stationary complex cycle. The power of n is the
complex dimension. The estimate includes all singular points. -/
namespace Bogomolov
open Set Module MeasureTheory Metric
open scoped ENNReal Gradient
noncomputable section
variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A}

omit [MeasurableSpace E] [BorelSpace E] in
theorem geo_cycle_lap {w : E → ℝ} (hw : ContDiff ℝ 2 w) {x : E}
    (hx : geoUniform D e x ∈ geoRegular P S) :
    geoTangentLap (geoCycleFrame D e S) w x =
      geoTangentialDiv D e S (∇ w) x := by
  obtain ⟨ho,hs⟩ := geoChosenFrame_spec (geoPlane_rank D.toKummerPresentation e hx)
  rw [← geoDiv_gradient _ hw,geoTangentialDiv,geoLiftPlane,geoProjTrace_orthonormal ho hs]
  rfl

theorem geo_cycle_ball_real (he : GeoHermitian D.toKummerPresentation e)
    (hs : IntegralProper P S) {z : E} (hz : z ∈ geoPeriodicLift D e S)
    (r : ℝ) (hr : 0 < r) :
    planeBall (dimension P S) r ≤ (geoCycleMeasure D e S).real (ball z r) := by
  have _ := geoCycle_finite_compacts D e hs
  have h := ENNReal.toReal_mono measure_ball_ne_top (geoCycle_ball_lower D e he hs hz hr)
  rwa [ENNReal.toReal_ofReal (show 0 ≤ planeBall (dimension P S) r by
    unfold planeBall; positivity)] at h

theorem geo_cycle_mean_value (he : GeoHermitian D.toKummerPresentation e)
    (hs : IntegralProper P S) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ w : E → ℝ, ContDiff ℝ 2 w → (∀ x, 0 ≤ w x) →
      (∀ g ∈ geoPeriods D e, ∀ x, w (g+x) = w x) →
      (∀ᵐ x ∂geoCycleMeasure D e S,
        -(M * n * w x) ≤ geoTangentialDiv D e S (∇ w) x) →
      ∀ z ∈ geoPeriodicLift D e S, w z ≤ C * (n:ℝ)^dimension P S *
        ∫ x in geoCell D e, w x ∂geoCycleMeasure D e S := by
  obtain ⟨r,hr,hi⟩ := geoUniform_injective_radius D e
  let d := dimension P S
  let k := (1:ℝ)/2 * (1/2)^d * (Real.pi^d / d.factorial)
  have hk : 0 < k := by unfold k; positivity
  let C := (Real.exp (M*r^2/4) * (1/r^2)^d) / k
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,fun n hn w hw hp hper hL z hz => ?_⟩
  have _ := geoCycle_finite_compacts D e hs
  have _ : DiscreteTopology (geoUniform D e).ker := geoPeriods_discrete D e
  have _ : Countable (geoUniform D e).ker := geoPeriods_countable D e
  have _ : VAddInvariantMeasure (geoUniform D e).ker E (geoCycleMeasure D e S) :=
    geoCycle_periodic D e S
  let s := (n:ℝ)/r^2
  have hs' : 0 < s := by unfold s; positivity
  have hsr : 1 ≤ s*r^2 := by
    unfold s
    rw [div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast hn
  have hL' : ∀ᵐ x ∂geoCycleMeasure D e S,
      -(M*n*w x) ≤ geoTangentLap (geoCycleFrame D e S) w x := by
    filter_upwards [hL,geoCycle_regular_ae D e hs] with x hx hr
    rw [geo_cycle_lap D e hw (geoRegularOpen_subset _ _ hr)]
    exact hx
  have hl := (geoCycle_stationary D e he hs).weighted_lower
    (geo_cycle_ball_real D e he hs hz) hs' hw hp (mul_nonneg hM (Nat.cast_nonneg _)) hL'
  have hu := geo_weighted_upper (σ := geoCycleMeasure D e S) d z hw.continuous hp hr hs' hsr
  have hb := geo_period_ball (geoUniform D e) (geoCycle_cell D e S)
    (geoCell_bounded D e) (hi z) hw.continuous hp hper
  have h := hl.trans (mul_le_mul_of_nonneg_left
    (hu.trans (mul_le_mul_of_nonneg_left hb (by positivity))) (Real.exp_pos _).le)
  rw [show M*n/(4*s) = M*r^2/4 by unfold s; field_simp] at h
  rw [show w z /2 * (1/2)^dimension P S * (Real.pi^dimension P S / (dimension P S).factorial) =
    w z * k by unfold k d; ring] at h
  apply (mul_le_mul_iff_of_pos_right hk).mp
  refine h.trans_eq ?_
  unfold C s d
  rw [div_pow,div_pow,one_pow]
  field_simp

end
end Bogomolov