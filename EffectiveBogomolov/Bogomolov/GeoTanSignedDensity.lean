import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! An integer-valued density for a signed integral. Absolute
mass bounds make the construction stable under countable unions
even if the projected pieces overlap. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory
open scoped ENNReal
noncomputable section
variable {W ι : Type*} [MeasurableSpace W] [TopologicalSpace W] {ν : Measure W}

def GeoIntegerDensity (ν : Measure W) (C : ℝ) (I : (W → ℝ) → ℝ) : Prop :=
  ∃ m : W → ℝ, Integrable m ν ∧ (∀ᵐ x ∂ν, ∃ n : ℤ, (n:ℝ) = m x) ∧
    (∫ x, ‖m x‖ ∂ν) ≤ C ∧
      ∀ f : W → ℝ, Continuous f → HasCompactSupport f → I f = ∫ x, m x * f x ∂ν

theorem geo_integer_tsum {a : ι → ℝ} (h : ∀ i, ∃ n : ℤ, (n:ℝ) = a i) :
    ∃ n : ℤ, (n:ℝ) = ∑' i, a i := by
  by_cases hs : Summable a
  · choose z hz using h
    refine Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto hs.hasSum
      (Eventually.of_forall fun s => ?_)
    exact ⟨∑ i ∈ s, z i,by simp [hz]⟩
  · exact ⟨0,by rw [tsum_eq_zero_of_not_summable hs,Int.cast_zero]⟩

variable [Countable ι]

omit [TopologicalSpace W] in
theorem geo_integral_series {m : ι → W → ℝ} (hm : ∀ i, Integrable (m i) ν)
    (hs : Summable fun i => ∫ x, ‖m i x‖ ∂ν) :
    Integrable (fun x => ∑' i, m i x) ν ∧
      (∫ x, ‖∑' i, m i x‖ ∂ν) ≤ ∑' i, ∫ x, ‖m i x‖ ∂ν := by
  have h₁ : (∫⁻ x, ‖∑' i, m i x‖ₑ ∂ν) ≤
      ENNReal.ofReal (∑' i, ∫ x, ‖m i x‖ ∂ν) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hs]
    simp_rw [ofReal_integral_norm_eq_lintegral_eNorm (hm _)]
    rw [← lintegral_tsum (fun i => (hm i).aestronglyMeasurable.eNorm)]
    exact lintegral_mono fun x => eNorm_tsum_le_tsum_eNorm
  have hi : Integrable (fun x => ∑' i, m i x) ν :=
    ⟨AEStronglyMeasurable.tsum (fun i => (hm i).1),h₁.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi,?_⟩
  rw [integral_norm_eq_lintegral_eNorm hi.1]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁).trans_eq (ENNReal.toReal_ofReal
    (tsum_nonneg (fun _ => integral_nonneg (fun _ => norm_nonneg _))))

variable [BorelSpace W]

theorem GeoIntegerDensity.tsum {I : ι → (W → ℝ) → ℝ} {C : ι → ℝ}
    (h : ∀ i, GeoIntegerDensity ν (C i) (I i)) (hc : Summable C) :
    GeoIntegerDensity ν (∑' i, C i) (fun f => ∑' i, I i f) := by
  choose m hm hz hb he using h
  have hs : Summable fun i => ∫ x, ‖m i x‖ ∂ν :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hb hc
  obtain ⟨hi,hle⟩ := geo_integral_series hm hs
  refine ⟨fun x => ∑' i, m i x,hi,?_,hle.trans (hs.tsum_le_tsum hb hc),fun f hf hfc => ?_⟩
  · filter_upwards [ae_all_iff.mpr hz] with x hx
    exact geo_integer_tsum hx
  · obtain ⟨B,hB⟩ := hfc.exists_bound_of_continuous hf
    have hi' (i) : Integrable (fun x => m i x * f x) ν :=
      (hm i).mul_bdd hf.measurable.aestronglyMeasurable (ae_of_all _ hB)
    have hs' : Summable (fun i => ∫ x, ‖m i x * f x‖ ∂ν) := by
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_
        (hs.mul_right B)
      intro i
      rw [← integral_mul_const]
      exact integral_mono (hi' i).norm ((hm i).norm.mul_const _) (fun x =>
        (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)))
    simp_rw [fun i => he i f hf hfc]
    rw [integral_tsum_of_summable_integral_norm hi' hs']
    simp_rw [tsum_mul_right]

end
end Bogomolov