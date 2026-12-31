import Bogomolov.ChartAssembly

/-! Incidence point counts on a countable family of affine holomorphic
charts. All measures and weights are explicitly normalized. -/
namespace Bogomolov
open Set MeasureTheory Matrix Filter
open scoped ENNReal
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (φ : ℕ → (J → ℂ) → I → ℂ) (s : ℕ → Set (J → ℂ))
    (hs : ∀ n, MeasurableSet (s n)) (hf : ∀ n x, x ∈ s n → ContDiffAt ℂ 1 (φ n) x)

def fsArea := ∑' n, ∫⁻ x in s n, ENNReal.ofReal (fsDensity (φ n x) (frameColumns (φ n) x))

def chartCounts (b : J → I → ℂ) (a : J → ℂ) :=
  ∑' n, multiplicityAt (cutValue (φ n) b) (s n) a

include hs hf

omit [DecidableEq J] in
theorem chart_count_measurable (b : J → I → ℂ) (n : ℕ) :
    AEMeasurable (multiplicityAt (cutValue (φ n) b) (s n)) volume := by
  apply multiplicity_measurable volume (hs n)
  exact fun x hx => ((cutLinear b).contDiff.contDiffAt.comp x (hf n x hx)).restrict_scalars ℝ

theorem chart_integral_measurable (n : ℕ) :
    AEMeasurable (fun b : J → I → ℂ =>
      ∫⁻ a, multiplicityAt (cutValue (φ n) b) (s n) a * affineWeight b a) volume := by
  simp_rw [fun b => cut_multiplicity (φ n) b (s n) (hs n) (hf n)]
  exact (mixedJacobian_ae (φ n) (s n) (hs n) (hf n)).lintegral_prod_right'

theorem crofton_series :
    fsArea φ s =
      ∫⁻ b : J → I → ℂ, ∫⁻ a, chartCounts φ s b a * affineWeight b a := by
  unfold fsArea
  simp_rw [fun n => (affine_crofton (φ n) (s n) (hs n) (hf n)).symm]
  rw [← lintegral_tsum (chart_integral_measurable φ s hs hf)]
  apply lintegral_congr_ae
  refine ae_of_all _ fun b => ?_
  have hm : Measurable (affineWeight b) :=
    (productWeight_continuous.measurable.mul measurable_const).ennreal_ofReal
  simp only [chartCounts,← ENNReal.tsum_mul_right]
  exact (lintegral_tsum (fun n =>
    (chart_count_measurable φ s hs hf b n).mul hm.aemeasurable)).symm

theorem fsArea_of_count {d : ℕ}
    (hcount : ∀ᵐ b, ∀ᵐ a, chartCounts φ s b a = (d : ℝ≥0∞)) :
    fsArea φ s = d := by
  rw [crofton_series φ s hs hf]
  calc
    _ = ∫⁻ b : J → I → ℂ, ∫⁻ a, (d:ℝ≥0∞) * affineWeight b a := by
      apply lintegral_congr_ae
      filter_upwards [hcount] with b hb
      apply lintegral_congr_ae
      filter_upwards [hb] with a ha
      simp only [ha]
    _ = _ := by
      simp_rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top d)]
      rw [affineWeight_mass,mul_one]

end
end Bogomolov

