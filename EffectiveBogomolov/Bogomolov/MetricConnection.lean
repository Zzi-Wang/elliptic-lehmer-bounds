import Bogomolov.MetricCoordinates

/-! Connection in a nonvanishing local section. For potential
g = −log ‖s‖, the real part is −dg and the imaginary part is dg ∘ i.
A change s ↦ h s adds dh/h to this complex connection form. -/

open Filter Topology
open scoped ContDiff
namespace Bogomolov
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {x : E} {f g : E → ℝ} {h : E → ℂ}

def metricConnection (f : E → ℝ) (u x : E) : ℂ :=
  ⟨-fderiv ℝ f x u,fderiv ℝ f x (Complex.I • u)⟩

theorem metric_log_derivative (hh : AnalyticAt ℂ h x) (hn : h x ≠ 0) (u : E) :
    fderiv ℝ (fun y => Real.log ‖h y‖) x u = ((h x)⁻¹ * fderiv ℂ h x u).re := by
  let k (y : E) := (h x)⁻¹ * h y
  have hk : k x = 1 := inv_mul_cancel₀ hn
  have hd : HasFDerivAt k ((h x)⁻¹ • fderiv ℂ h x) x :=
    hh.differentiableAt.hasFDerivAt.const_mul _
  have hl := hd.clog (show k x ∈ Complex.slitPlane by rw [hk]; exact Complex.one_mem_slitPlane)
  rw [hk,inv_one,one_smul] at hl
  have hp := (Complex.reCLM.hasFDerivAt.comp x (hl.restrictScalars ℝ)).add_const
    (Real.log ‖h x‖)
  have he : (fun y => Real.log ‖h y‖) =ᶠ[𝓝 x]
      (fun y => (Complex.log (k y)).re + Real.log ‖h x‖) := by
    filter_upwards [hh.continuousAt.eventually_ne hn] with y hy
    dsimp only [k]
    rw [Complex.log_re,norm_mul,norm_inv,Real.log_mul
      (inv_ne_zero (norm_ne_zero_iff.mpr hn)) (norm_ne_zero_iff.mpr hy),Real.log_inv]
    ring
  rw [(hp.congr_of_eventuallyEq he).fderiv]
  rfl

theorem metricConnection_change (hg : DifferentiableAt ℝ g x)
    (hh : AnalyticAt ℂ h x) (hn : h x ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, f y = g y - Real.log ‖h y‖) (u : E) :
    metricConnection f u x - metricConnection g u x = (h x)⁻¹ * fderiv ℂ h x u := by
  have h₁ (v : E) : fderiv ℝ f x v =
      fderiv ℝ g x v - ((h x)⁻¹ * fderiv ℂ h x v).re := by
    have h₂ : f =ᶠ[𝓝 x] (fun y => g y - Real.log ‖h y‖) := he
    rw [h₂.fderiv_eq,fderiv_fun_sub hg ((metric_unit_smooth hh hn).differentiableAt
      (by simp)),← metric_log_derivative hh hn]
    rfl
  apply Complex.ext
  · simp only [metricConnection,Complex.sub_re,h₁]
    ring
  · simp only [metricConnection,Complex.sub_im,h₁,map_smul,smul_eq_mul]
    rw [mul_left_comm (h x)⁻¹ Complex.I,Complex.I_mul_re]
    ring

variable [FiniteDimensional ℝ E]

omit [IsScalarTower ℝ ℂ E] in
def metricConnectionLinear (u : E) : (E →L[ℝ] ℝ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun d => ⟨-d u,d (Complex.I • u)⟩
      map_add' := by
        intro a b
        apply Complex.ext
        · change -(a u + b u) = -a u + -b u
          ring
        · rfl
      map_smul' := by
        intro r a
        apply Complex.ext
        · rw [RingHom.id_apply,Complex.smul_re]
          change -(r * a u) = r * -a u
          ring
        · rw [RingHom.id_apply,Complex.smul_im]
          rfl }

omit [IsScalarTower ℝ ℂ E] in
theorem metricConnection_derivative (hf : ContDiffAt ℝ 2 f x) (u : E) :
    HasFDerivAt (metricConnection f u)
      ((metricConnectionLinear u).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
  (metricConnectionLinear u).hasFDerivAt.comp x
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

omit [IsScalarTower ℝ ℂ E] in
theorem metricConnection_apply (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    fderiv ℝ (metricConnection f u) x v =
      Complex.mk (-fderiv ℝ (fderiv ℝ f) x v u)
        (fderiv ℝ (fderiv ℝ f) x v (Complex.I • u)) := by
  rw [(metricConnection_derivative hf u).fderiv]
  rfl

omit [IsScalarTower ℝ ℂ E] in
theorem metricConnection_contDiff (hf : ContDiffAt ℝ 2 f x) (u : E) :
    ContDiffAt ℝ 1 (metricConnection f u) x :=
  (metricConnectionLinear u).contDiff.contDiffAt.comp x
    (hf.fderiv_right (m := 1) (by norm_num))

omit [IsScalarTower ℝ ℂ E] in
theorem metricConnection_curl (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    fderiv ℝ (metricConnection f v) x u - fderiv ℝ (metricConnection f u) x v =
      Complex.mk 0 (-2 * Real.pi * leviPair f x (Complex.I • u) v) := by
  have hsym := hf.isSymmSndFDerivAt (by simp)
  rw [metricConnection_apply hf,metricConnection_apply hf,hsym u v]
  apply Complex.ext
  · simp
  · simp only [Complex.sub_im,leviPair,smul_smul,Complex.I_mul_I,neg_smul,one_smul,
      hsym (Complex.I • u) v]
    have he (a b : E) : fderiv ℝ (fderiv ℝ f) x (-a) b = -fderiv ℝ (fderiv ℝ f) x a b := by
      rw [map_neg]; rfl
    rw [he]
    field_simp
    ring

end
end Bogomolov
