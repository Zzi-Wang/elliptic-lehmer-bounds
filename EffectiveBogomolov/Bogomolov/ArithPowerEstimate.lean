import Bogomolov.ArithPowerNorm
import Bogomolov.GeoTanUIFatou

/-! A single measurable exceptional set works for every section
and every embedding at a fixed power. Its measure tends to zero.
The coordinate representatives themselves need not be measurable. -/
namespace Bogomolov
open Set MvPolynomial Filter MeasureTheory Topology
noncomputable section
variable {E I A F : Type*} [MeasurableSpace E] [Fintype I] [Field F] {P : A → I → F}

theorem arithPowerGood_measurable {w : E → I → ℝ} (hm : ∀ i, Measurable (fun x => w x i))
    (n : ℕ) : MeasurableSet {x | ArithPowerGood (w x) n} := by
  simp only [ArithPowerGood,ofPred_exists,ofPred_and,ofPred_forall]
  refine MeasurableSet.iUnion fun t => MeasurableSet.inter ?_ (MeasurableSet.inter
    (MeasurableSet.iInter fun i => measurableSet_le (hm i) (hm _)) ?_)
  · by_cases h : (geoPolarIndex I t).1 = (geoPolarIndex I t).2 <;> simp [h]
  · refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le
      (measurable_const.mul ((hm _).mul ((hm _).pow_const (n^2))))
      (measurable_const.mul ((hm _).pow_const (n^2+1)))

theorem arith_power_length (I : Type*) [Fintype I] :
    ∀ᶠ n : ℕ in atTop, arithPowerLength I ≤ Real.exp ((n^2+1:ℕ):ℝ) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (arithPowerLength I)
  filter_upwards [eventually_ge_atTop N] with n hn
  refine hN.le.trans (le_trans ?_ (Real.add_one_le_exp _))
  exact (Nat.cast_le.mpr (show N ≤ n^2+1 by nlinarith)).trans (le_add_of_nonneg_right zero_le_one)

theorem arith_power_estimate (σ : Measure E) [IsFiniteMeasure σ] (g : E → I → ℂ) (b : E → ℝ)
    (hb : ∀ x, 0 < b x) (hm : ∀ i, Measurable fun x => ‖g x i‖ * b x)
    {C : ℝ} (_hC : 0 ≤ C)
    (hc : ∀ x, coordNorm complexValue (g x) * b x ∈ Icc (Real.exp (-C)) (Real.exp C))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (S T : Set A) (f : ArithPowerCut P S T n) (τ : F →+* ℂ),
      ∃ U : Set E, MeasurableSet U ∧ σ.real U ≤ δ ∧
        (∀ x, ‖eval (g x) (MvPolynomial.map τ f.p)‖ * b x^(n^2+1) ≤
          Real.exp (((n^2+1:ℕ):ℝ)*(C+1))) ∧
        (∀ x ∉ U, Real.exp (-(((n^2+1:ℕ):ℝ)*(C+1))) ≤
          ‖eval (g x) (MvPolynomial.map τ f.p)‖ * b x^(n^2+1)) := by
  let w := fun x i => ‖g x i‖ * b x
  let U := fun n : ℕ => {x | ArithPowerGood (w x) n}ᶜ
  have hu (n) : MeasurableSet (U n) := (arithPowerGood_measurable (w := w) hm n).compl
  have hg : Tendsto (fun n => σ.real (U n)) atTop (𝓝 0) := by
    refine geo_bad_measure hu (ae_of_all _ fun x => ?_)
    rcases isEmpty_or_nonempty I with hI | hI
    · have h := (hc x).1
      simp [coordNorm] at h
      exact (not_le.mpr (Real.exp_pos _) h).elim
    · exact (arithPower_eventually_good (w := w x) fun _ =>
        mul_nonneg (norm_nonneg _) (hb x).le).mono fun _ h => fun he => he h
  filter_upwards [hg.eventually (gt_mem_nhds hδ),arith_power_length I] with n hn hL S T f τ
  refine ⟨U n,hu n,hn.le,fun x => ?_,fun x hx => ?_⟩
  · apply (f.upper τ (g x) (hb x).le).trans
    rw [mul_add,mul_one,add_comm _ ((n^2+1:ℕ):ℝ),Real.exp_add,Real.exp_natCast_mul _ C]
    exact mul_le_mul hL (pow_le_pow_left₀ ((Real.exp_pos _).le.trans (hc x).1) (hc x).2 _)
      (pow_nonneg ((Real.exp_pos _).le.trans (hc x).1) _) (Real.exp_pos _).le
  · apply le_trans _ (f.lower τ (g x) (hb x).le (not_not.mp hx))
    rw [← mul_neg,Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le
      ((Real.exp_monotone (neg_le_neg (le_add_of_nonneg_right zero_le_one))).trans (hc x).1) _

end
end Bogomolov
