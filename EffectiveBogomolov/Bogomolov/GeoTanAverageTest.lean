import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-! A finite signed measure annihilating every directional derivative
of a given smooth bounded test also has constant integral under all
translations of that test, provided the same vanishing holds for
its translates. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory
noncomputable section
variable {X W ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    {μ : Measure X} {w : X → ℝ} {q : X → W} {f : W → ℝ}

theorem geo_translate_constant (b : Basis ι ℝ W)
    (hw : Integrable w μ) (hq : Measurable q)
    (hf : ContDiff ℝ 1 f) {B C : ℝ} (hb : ∀ z, ‖f z‖ ≤ B)
    (hc : ∀ z, ‖fderiv ℝ f z‖ ≤ C)
    (h : ∀ a i, ∫ x, w x * fderiv ℝ f (a + q x) (b i) ∂μ = 0)
    (a : W) :
    ∫ x, w x * f (q x) ∂μ = ∫ x, w x * f (a + q x) ∂μ := by
  borelize (W →L[ℝ] ℝ)
  let F := fun a x => w x * f (a + q x)
  let G := fun a x => w x • fderiv ℝ f (a + q x)
  have hF (a) : Integrable (F a) μ := hw.mul_bdd
    (hf.continuous.measurable.comp (measurable_const.add hq)).aestronglyMeasurable
    (ae_of_all _ fun _ => hb _)
  have hG (a) (x) : ‖G a x‖ ≤ ‖w x‖ * C := by
    rw [show G a x = _ from rfl,norm_smul]
    exact mul_le_mul_of_nonneg_left (hc _) (norm_nonneg _)
  have hG' (a) : Integrable (G a) μ := by
    refine (hw.norm.mul_const C).mono' ?_ (ae_of_all μ (hG a))
    exact hw.aestronglyMeasurable.smul (((hf.continuous_fderiv one_ne_zero).measurable.comp
      (measurable_const.add hq)).aestronglyMeasurable)
  let I := fun a => ∫ x, F a x ∂μ
  have hd (y) : HasFDerivAt I (0 : W →L[ℝ] ℝ) y := by
    have hz : (∫ x, G y x ∂μ) = 0 := by
      suffices h₀ : (∫ x, G y x ∂μ).toLinearMap = 0 from
        ContinuousLinearMap.ext fun x => LinearMap.congr_fun h₀ x
      apply b.ext
      intro i
      change (∫ x, G y x ∂μ) (b i) = 0
      rw [ContinuousLinearMap.integral_apply (hG' y)]
      exact h _ _
    rw [← hz]
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := G)
      (s := univ) univ_mem (Eventually.of_forall fun a => (hF a).aestronglyMeasurable)
      (hF y) (hG' y).aestronglyMeasurable (ae_of_all μ fun x a _ => hG _ _)
      (hw.norm.mul_const C) (ae_of_all μ fun x a _ => ?_)
    have h₁ : HasFDerivAt (fun u => u + q x) (ContinuousLinearMap.id ℝ W) a :=
      (hasFDerivAt_id (𝕜 := ℝ) a).add_const (q x)
    exact ((hf.differentiable one_ne_zero _).hasFDerivAt.comp a h₁).const_smul (w x)
  have hh := is_const_of_fderiv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).fderiv) 0 a
  simpa only [I,F,zero_add] using hh

theorem geo_translate_average [IsFiniteMeasure μ] {ν : Measure W} [IsProbabilityMeasure ν]
    (hw : Integrable w μ) (hq : Measurable q)
    (hf : Continuous f) {B : ℝ} (hb : ∀ z, ‖f z‖ ≤ B)
    (h : ∀ a, ∫ x, w x * f (q x) ∂μ = ∫ x, w x * f (a + q x) ∂μ)
    {c : ℝ} (hc : ∀ y, ∫ a, f (a+y) ∂ν = c) :
    ∫ x, w x * f (q x) ∂μ = (∫ x, w x ∂μ) * c := by
  let F := fun x a => w x * f (a + q x)
  have hi : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine (hw.comp_fst ν).mul_bdd ?_ (ae_of_all _ (fun _ => hb _))
    exact (hf.measurable.comp (measurable_snd.add (hq.comp measurable_fst))).aestronglyMeasurable
  have he := integral_integral_swap hi
  simp only [F,← h,integral_const_mul,hc,integral_mul_const,integral_const,probReal_univ,one_smul] at he
  exact he.symm

end
end Bogomolov