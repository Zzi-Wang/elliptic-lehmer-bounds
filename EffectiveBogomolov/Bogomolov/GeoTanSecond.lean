import Bogomolov.GeoTanSectionSmooth

/-! Second directional derivatives under linear pullback and an
exponential change of weight. The square of the first derivative
has the sign needed for the subsolution estimate. -/
namespace Bogomolov
open Set Module Filter Topology
noncomputable section
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : E → ℝ} {x : E}

def geoSecond (f : E → ℝ) (x v : E) := fderiv ℝ (fderiv ℝ f) x v v

theorem geoSecond_linear (L : V →L[ℝ] E) {x : V} (h : ContDiffAt ℝ 2 f (L x)) (v : V) :
    geoSecond (f ∘ L) x v = geoSecond f (L x) (L v) := by
  let T := (ContinuousLinearMap.compL ℝ V E ℝ).flip L
  have hd := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he : fderiv ℝ (f ∘ L) =ᶠ[𝓝 x] T ∘ (fderiv ℝ f ∘ L) := by
    filter_upwards [L.continuous.continuousAt.tendsto.eventually
      (h.eventually (by simp))] with y hy
    exact ((hy.differentiableAt (by norm_num)).hasFDerivAt.comp y L.hasFDerivAt).fderiv
  have h' := T.hasFDerivAt.comp x (hd.hasFDerivAt.comp x L.hasFDerivAt)
  rw [geoSecond,(h'.congr_of_eventuallyEq he).fderiv]
  rfl

theorem geoSecond_exp (hf : ContDiffAt ℝ 2 f x) (v : E) :
    geoSecond (Real.exp ∘ f) x v = Real.exp (f x) *
      (geoSecond f x v + (fderiv ℝ f x v)^2) := by
  have h : fderiv ℝ (Real.exp ∘ f) =ᶠ[𝓝 x] (Real.exp ∘ f) • fderiv ℝ f := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact fderiv_exp (hy.differentiableAt (by norm_num))
  have hd := (hf.differentiableAt (by norm_num)).hasFDerivAt.exp
  have hh := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  erw [geoSecond,h.fderiv_eq,(hd.smul hh.hasFDerivAt).fderiv]
  change Real.exp (f x) * geoSecond f x v +
    (Real.exp (f x) * fderiv ℝ f x v) * fderiv ℝ f x v = _
  ring

theorem geoSecond_add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (v : E) :
    geoSecond (fun x => f x + g x) x v = geoSecond f x v + geoSecond g x v := by
  have h : fderiv ℝ (fun x => f x + g x) =ᶠ[𝓝 x] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with y hy hy'
    exact fderiv_fun_add (hy.differentiableAt (by norm_num)) (hy'.differentiableAt (by norm_num))
  rw [geoSecond,h.fderiv_eq,fderiv_add
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
  rfl

theorem geoSecond_smul (a : ℝ) (hf : ContDiffAt ℝ 2 f x) (v : E) :
    geoSecond (fun x => a * f x) x v = a * geoSecond f x v := by
  have h : fderiv ℝ (fun x => a * f x) =ᶠ[𝓝 x] a • fderiv ℝ f := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact fderiv_const_mul (hy.differentiableAt (by norm_num)) _
  rw [geoSecond,h.fderiv_eq,fderiv_const_smul
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]
  rfl

theorem geoSecond_exp_lower (hf : ContDiffAt ℝ 2 f x) (h : g =ᶠ[𝓝 x] Real.exp ∘ f) (v : E) :
    g x * geoSecond f x v ≤ geoSecond g x v := by
  have he : geoSecond g x v = geoSecond (Real.exp ∘ f) x v := by
    rw [geoSecond,(h.fderiv (𝕜 := ℝ)).fderiv_eq]
    rfl
  rw [he,geoSecond_exp hf,h.self_of_nhds]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (Real.exp_pos _).le

end
end Bogomolov