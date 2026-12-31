import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Thickening

/-! Integral geometry with multiplicities on a period cell. -/
namespace Bogomolov
open MeasureTheory Metric Set Module
open scoped ENNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]

section
variable {Γ : AddSubgroup E} [Countable Γ] {D : Set E}
    {μ ν : Measure E} [SFinite μ] [SFinite ν]
    [VAddInvariantMeasure Γ E μ] [VAddInvariantMeasure Γ E ν]

omit [SecondCountableTopology E] in
/-- The integration domain can be transferred from the first to the second
variable without a cutoff on translates. -/
theorem cell_exchange (hμ : IsAddFundamentalDomain Γ D μ)
    (hν : IsAddFundamentalDomain Γ D ν) (K : E → E → ℝ≥0∞)
    (hK : Measurable (Function.uncurry K))
    (inv : ∀ (g : Γ) x y, K x (g +ᵥ y) = K (-g +ᵥ x) y) :
    (∫⁻ x in D, ∫⁻ y, K x y ∂ν ∂μ) = ∫⁻ y in D, ∫⁻ x, K x y ∂μ ∂ν := by
  have hm (g : Γ) : Measurable (Function.uncurry (fun x y => K x (g +ᵥ y))) :=
    hK.comp (measurable_fst.prodMk (measurable_const_vadd g |>.comp measurable_snd))
  have hn (g : Γ) : Measurable (Function.uncurry (fun x y => K (-g +ᵥ x) y)) :=
    hK.comp ((measurable_const_vadd (-g) |>.comp measurable_fst).prodMk measurable_snd)
  simp_rw [hν.lintegral_eq_tsum'' (fun y => K _ y),hμ.lintegral_eq_tsum' (fun x => K x _)]
  rw [lintegral_tsum (fun g => (hm g).lintegral_prod_right.aemeasurable),
    lintegral_tsum (fun g => (hn g).lintegral_prod_left.aemeasurable)]
  refine tsum_congr fun g => ?_
  simp_rw [inv g]
  exact lintegral_lintegral_swap (hn g).aemeasurable

theorem ball_exchange (hμ : IsAddFundamentalDomain Γ D μ)
    (hν : IsAddFundamentalDomain Γ D ν) (R : ℝ) :
    (∫⁻ x in D, ν (ball x R) ∂μ) = ∫⁻ y in D, μ (ball y R) ∂ν := by
  let K (x y : E) : ℝ≥0∞ := (ball x R).indicator (fun _ => 1) y
  have hK : Measurable (Function.uncurry K) := by
    change Measurable ({p : E × E | dist p.2 p.1 < R}.indicator (fun _ => (1 : ℝ≥0∞)))
    exact measurable_const.indicator (measurableSet_lt
      (measurable_snd.dist measurable_fst) measurable_const)
  have inv (g : Γ) (x y : E) : K x (g +ᵥ y) = K (-g +ᵥ x) y := by
    have hd : dist (g +ᵥ y) x = dist y (-g +ᵥ x) := by
      change dist ((g:E)+y) x = dist y (-(g:E)+x)
      rw [dist_eq_norm,dist_eq_norm]
      congr 1
      abel
    simp [K,indicator,mem_ball,hd]
  have sym (x y : E) : K x y = K y x := by
    simp [K,indicator,mem_ball,dist_comm]
  have he (m : Measure E) (x : E) : (∫⁻ y, K x y ∂m) = m (ball x R) :=
    lintegral_indicator_one measurableSet_ball
  calc
    _ = ∫⁻ x in D, ∫⁻ y, K x y ∂ν ∂μ := by simp_rw [he]
    _ = ∫⁻ y in D, ∫⁻ x, K x y ∂μ ∂ν := cell_exchange hμ hν K hK inv
    _ = ∫⁻ y in D, μ (ball y R) ∂ν := by
      apply lintegral_congr
      intro y
      rw [show (fun x => K x y) = K y from funext fun x => sym x y,he]

end

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

omit [SecondCountableTopology E] in
theorem periodic_ball_mean {Γ : AddSubgroup E} [Countable Γ] {D : Set E}
    {σ : Measure E} [SFinite σ] [VAddInvariantMeasure Γ E σ]
    (hD : IsAddFundamentalDomain Γ D volume)
    (hσ : IsAddFundamentalDomain Γ D σ) {g : ℕ} (dim : finrank ℝ E = 2*g) (R : ℝ) :
    (∫⁻ x in D, σ (ball x R) ∂volume) =
      ENNReal.ofReal R ^ (2*g) * ENNReal.ofReal (Real.pi^g / g.factorial) * σ D := by
  rw [ball_exchange hD hσ R]
  simp_rw [InnerProductSpace.volume_ball_of_dim_even dim,dim]
  rw [setLIntegral_const]

end
end Bogomolov
