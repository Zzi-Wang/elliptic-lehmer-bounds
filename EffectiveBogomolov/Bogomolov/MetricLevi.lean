import Bogomolov.MetricFrameSmooth
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-! Real Levi form with ddᶜ = (i/π)∂∂̄. The restriction of the potential
to a complex line has Laplacian 2π times its value on the line. -/

open Filter Topology InnerProductSpace
open scoped ContDiff Laplacian
namespace Bogomolov
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {f : E → ℝ}

theorem metric_affine_hessian (L : ℂ →L[ℝ] E) (hf : ContDiffAt ℝ 2 f x)
    (a b : ℂ) :
    fderiv ℝ (fderiv ℝ (fun z => f (x + L z))) 0 a b =
      fderiv ℝ (fderiv ℝ f) x (L a) (L b) := by
  let p : ℂ → E := fun z => x + L z
  let T := (ContinuousLinearMap.compL ℝ ℂ E ℝ).flip L
  have h (z : ℂ) : HasFDerivAt p L z := L.hasFDerivAt.const_add x
  have hz : p 0 = x := by simp [p]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) (p 0) := by
    rw [hz]
    exact (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have ht : Tendsto p (𝓝 0) (𝓝 x) := hz ▸ (h 0).continuousAt.tendsto
  have he : fderiv ℝ (f ∘ p) =ᶠ[𝓝 0] T ∘ (fderiv ℝ f ∘ p) := by
    filter_upwards [ht.eventually (hf.eventually (by simp))] with z h'
    exact ((h'.differentiableAt (by norm_num)).hasFDerivAt.comp z (h z)).fderiv
  have hd' := T.hasFDerivAt.comp 0 (hd.hasFDerivAt.comp 0 (h 0))
  change fderiv ℝ (fderiv ℝ (f ∘ p)) 0 a b = _
  rw [(hd'.congr_of_eventuallyEq he).fderiv,hz]
  rfl

variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

def metricLine (u : E) : ℂ →L[ℝ] E :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight u).restrictScalars ℝ

theorem metricLine_apply (u : E) (z : ℂ) : metricLine u z = z • u := rfl

def leviPair (f : E → ℝ) (x u v : E) :=
  (fderiv ℝ (fderiv ℝ f) x u v +
   fderiv ℝ (fderiv ℝ f) x (Complex.I • u) (Complex.I • v)) / (2*Real.pi)

theorem leviPair_laplacian (hf : ContDiffAt ℝ 2 f x) (u : E) :
    Δ (fun z : ℂ => f (x + z • u)) 0 = 2*Real.pi * leviPair f x u u := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [iteratedFDeriv_two_apply,iteratedFDeriv_two_apply]
  change fderiv ℝ (fderiv ℝ (fun z => f (x + metricLine u z))) 0 1 1 +
    fderiv ℝ (fderiv ℝ (fun z => f (x + metricLine u z))) 0 Complex.I Complex.I = _
  rw [metric_affine_hessian _ hf,metric_affine_hessian _ hf,
    metricLine_apply,metricLine_apply,one_smul,leviPair]
  field_simp

omit [IsScalarTower ℝ ℂ E]

omit [NormedSpace ℂ E] in
private theorem metric_clm_neg (A : E →L[ℝ] ℝ) (y : E) : (-A) y = -(A y) := rfl

omit [NormedSpace ℂ E] in
private theorem metric_clm_add (A B : E →L[ℝ] ℝ) (y : E) : (A+B) y = A y + B y := rfl

theorem leviPair_symmetric (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    leviPair f x u v = leviPair f x v u := by
  have hs := hf.isSymmSndFDerivAt (by simp)
  unfold leviPair
  rw [hs u v,hs (Complex.I • u) (Complex.I • v)]

theorem leviPair_rotate (f : E → ℝ) (x u v : E) :
    leviPair f x (Complex.I • u) (Complex.I • v) = leviPair f x u v := by
  simp only [leviPair,smul_smul,Complex.I_mul_I,neg_smul,one_smul,map_neg,
    metric_clm_neg,neg_neg]
  rw [add_comm]

theorem leviPair_neg (f : E → ℝ) (x u : E) : leviPair f x (-u) (-u) = leviPair f x u u := by
  simp only [leviPair,smul_neg,map_neg,metric_clm_neg,neg_neg]

theorem leviPair_add (f : E → ℝ) (x u v w : E) :
    leviPair f x (u+v) w = leviPair f x u w + leviPair f x v w := by
  simp only [leviPair,smul_add,map_add,metric_clm_add]
  ring

theorem leviPair_polarize (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    2*leviPair f x u v =
      leviPair f x (u+v) (u+v) - leviPair f x u u - leviPair f x v v := by
  rw [leviPair_add,leviPair_symmetric hf u (u+v),leviPair_symmetric hf v (u+v),
    leviPair_add,leviPair_add,leviPair_symmetric hf v u]
  ring

end
end Bogomolov
