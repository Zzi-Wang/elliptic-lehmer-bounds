import Bogomolov.MetricFSLevi

/-! Compatibility of the Levi form with change of potential and
complex-linear coordinates. Identities need only hold near the point. -/

open Filter Topology InnerProductSpace
open scoped Laplacian ContDiff
namespace Bogomolov
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] {f g h : E → ℝ} {x : E}

theorem leviPair_change {r : ℝ} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (he : ∀ᶠ y in 𝓝 x, h y = f y - r * g y) (u v : E) :
    leviPair h x u v = leviPair f x u v - r * leviPair g x u v := by
  have hh : ContDiffAt ℝ 2 h x := (hf.sub (contDiffAt_const.mul hg)).congr_of_eventuallyEq he
  have hd (w : E) : leviPair h x w w = leviPair f x w w - r * leviPair g x w w := by
    let p := fun t : ℂ => x+t • w
    have hp : Tendsto p (𝓝 0) (𝓝 x) := by
      simpa using (metric_affine_analytic x w 0).continuousAt.tendsto
    have hc : (h ∘ p) =ᶠ[𝓝 0] (f ∘ p) - r • (g ∘ p) := hp.eventually he
    have ha : ContDiffAt ℝ 2 (f ∘ p) 0 := metric_line_smooth hf _
    have hb : ContDiffAt ℝ 2 (g ∘ p) 0 := metric_line_smooth hg _
    have hb' : ContDiffAt ℝ 2 (r • (g ∘ p)) 0 := contDiffAt_const.smul hb
    have hl := (laplacian_congr_nhds hc).self_of_nhds
    rw [ha.laplacian_sub hb',laplacian_smul _ hb,smul_eq_mul] at hl
    have hw (u : E → ℝ) (hu : ContDiffAt ℝ 2 u x) :
        Δ (u ∘ p) 0 = 2*Real.pi * leviPair u x w w := leviPair_laplacian hu _
    rw [hw h hh,hw f hf,hw g hg] at hl
    apply mul_left_cancel₀ (by positivity : 2*Real.pi ≠ 0)
    rw [hl]
    ring
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [leviPair_polarize hh,hd,hd,hd,mul_sub,mul_left_comm (2:ℝ) r,
    leviPair_polarize hf,leviPair_polarize hg]
  ring

theorem hermitianLevi_change {r : ℝ} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) (he : ∀ᶠ y in 𝓝 x, h y = f y - r * g y) (u v : E) :
    hermitianLevi h x u v = hermitianLevi f x u v - (r:ℂ) * hermitianLevi g x u v := by
  apply Complex.ext
  · rw [Complex.sub_re,Complex.re_ofReal_mul]
    exact leviPair_change hf hg he _ _
  · rw [Complex.sub_im,Complex.im_ofReal_mul]
    exact leviPair_change hf hg he _ _

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F]

theorem leviPair_linear (L : E →L[ℂ] F) {k : F → ℝ}
    (hk : ContDiffAt ℝ 2 k (L x)) (u v : E) :
    leviPair (k ∘ L) x u v = leviPair k (L x) (L u) (L v) := by
  have hc : ContDiffAt ℝ 2 (k ∘ L) x := hk.comp x (L.restrictScalars ℝ).contDiff.contDiffAt
  have hd (w : E) : leviPair (k ∘ L) x w w = leviPair k (L x) (L w) (L w) := by
    have h := leviPair_laplacian hc w
    simp only [Function.comp_apply,map_add,map_smul] at h
    exact mul_left_cancel₀ (by positivity : 2*Real.pi ≠ 0)
      (h.symm.trans (leviPair_laplacian hk (L w)))
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [leviPair_polarize hc,leviPair_polarize hk,hd,hd,hd,map_add]

theorem hermitianLevi_linear (L : E →L[ℂ] F) {k : F → ℝ}
    (hk : ContDiffAt ℝ 2 k (L x)) (u v : E) :
    hermitianLevi (k ∘ L) x u v = hermitianLevi k (L x) (L u) (L v) := by
  unfold hermitianLevi
  rw [leviPair_linear L hk,leviPair_linear L hk,map_smul]

end
end Bogomolov
