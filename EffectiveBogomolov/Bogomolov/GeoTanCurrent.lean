import Bogomolov.GeoTanLocalTest
import Bogomolov.GeoTanStokes

/-! Integration of linear differential tests against a geometric
measure. Measurability and boundedness of the coefficients suffice
for localization and removal of the exceptional algebraic set. -/
namespace Bogomolov
open Set Filter Topology Metric Module MeasureTheory
open scoped ENNReal
noncomputable section
variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup W] [NormedSpace ℝ W]

structure GeoCurrent (μ : Measure E) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] where
  field : E → (E →L[ℝ] W) →ₗ[ℝ] ℝ
  bound : ℝ
  nonneg : 0 ≤ bound
  bounded : ∀ᵐ x ∂μ, ∀ L, ‖field x L‖ ≤ bound * ‖L‖
  measurable : ∀ f : E → W, ContDiff ℝ 1 f →
    AEStronglyMeasurable (fun x => field x (fderiv ℝ f x)) μ

variable {μ : Measure E} (J : GeoCurrent μ W)

def GeoCurrent.test (f : E → W) := ∫ x, J.field x (fderiv ℝ f x) ∂μ

omit [BorelSpace E] in
theorem GeoCurrent.test_zero : J.test 0 = 0 := by simp [GeoCurrent.test]

omit [BorelSpace E] in
theorem GeoCurrent.off_support {f : E → W} {x : E} (hx : x ∉ tsupport f) :
    J.field x (fderiv ℝ f x) = 0 := by rw [fderiv_of_notMem_tsupport ℝ hx,map_zero]

variable [IsFiniteMeasureOnCompacts μ]

theorem GeoCurrent.integrable {f : E → W} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Integrable (fun x => J.field x (fderiv ℝ f x)) μ := by
  have h := (hf.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport
    (μ := μ) (hc.fderiv ℝ)
  exact (h.norm.const_mul J.bound).mono' (J.measurable f hf)
    (J.bounded.mono fun _ hu => hu _)

theorem GeoCurrent.test_sub {f g : E → W} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    J.test (f-g) = J.test f - J.test g := by
  unfold GeoCurrent.test
  rw [← integral_sub (J.integrable hf hfc) (J.integrable hg hgc)]
  refine integral_congr_ae (ae_of_all μ fun x => ?_)
  dsimp only
  rw [fderiv_sub (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero _),map_sub]

theorem GeoCurrent.local_zero {f : E → W} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f)
    (h : ∀ x ∈ tsupport f, ∃ U ∈ 𝓝 x, ∀ g, ContDiff ℝ 1 g → tsupport g ⊆ U → J.test g = 0) :
    J.test f = 0 :=
  geo_test_local_vanishing _ J.test_zero (fun _ _ => J.test_sub) hf hc h

end
end Bogomolov