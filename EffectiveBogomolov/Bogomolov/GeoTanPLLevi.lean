import Bogomolov.GeoTanPLSmooth

/-! Logarithmic regularization preserves a nonnegative upper bound
on the tangential Laplacian. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace Gradient
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x : E}

theorem geoSecond_const_add (a : ℝ) (g : E → ℝ) (x v : E) :
    geoSecond (fun y => a + g y) x v = geoSecond g x v := by
  have he : fderiv ℝ (fun y => a + g y) = fderiv ℝ g :=
    funext fun _ => fderiv_const_add _
  rw [geoSecond,he]
  rfl

theorem geoSecond_add_const (a : ℝ) (g : E → ℝ) (x v : E) :
    geoSecond (fun y => g y + a) x v = geoSecond g x v := by
  simp_rw [add_comm _ a]
  exact geoSecond_const_add _ _ _ _

theorem geoLogNorm_second (hg : ContDiffAt ℝ 2 g x) (hx : 0 < g x) (v : E) :
    2 * g x * geoSecond (geoLogNorm g) x v =
      (fderiv ℝ g x v)^2 / g x - geoSecond g x v := by
  let f := fun y => Real.log (g y)
  have hf : ContDiffAt ℝ 2 f x := hg.log hx.ne'
  have he : g =ᶠ[𝓝 x] Real.exp ∘ f :=
    (hg.continuousAt.eventually (lt_mem_nhds hx)).mono fun _ hy => (Real.exp_log hy).symm
  have h₁ : fderiv ℝ g x v = g x * fderiv ℝ f x v := by
    rw [he.fderiv_eq]
    change fderiv ℝ (fun y => Real.exp (f y)) x v = _
    rw [fderiv_exp (hf.differentiableAt (by norm_num))]
    change Real.exp (f x) * fderiv ℝ f x v = _
    rw [← show g x = Real.exp (f x) from he.self_of_nhds]
  have h₂ : geoSecond g x v = g x * (geoSecond f x v + (fderiv ℝ f x v)^2) := by
    have h : geoSecond g x v = geoSecond (Real.exp ∘ f) x v := by
      rw [geoSecond,(he.fderiv (𝕜 := ℝ)).fderiv_eq]
      rfl
    rw [h,geoSecond_exp hf,← show g x = Real.exp (f x) from he.self_of_nhds]
  unfold geoLogNorm
  rw [h₁,h₂,geoSecond_smul _ hf]
  field_simp
  ring

theorem geoSmoothing_second (hg : ContDiffAt ℝ 2 g x) (hx : 0 < g x) (v : E) (t : ℝ) :
    (g x + Real.exp (-t)) * geoSecond (geoSmoothing g t) x v ≤
      g x * geoSecond (geoLogNorm g) x v := by
  have h₁ := geoLogNorm_second hg hx v
  have h₂ := geoLogNorm_second (hg.add (contDiffAt_const (c := Real.exp (-t))))
    (add_pos hx (Real.exp_pos _)) v
  rw [fderiv_add_const,geoSecond_add_const] at h₂
  change 2 * (g x + Real.exp (-t)) * geoSecond (geoSmoothing g t) x v = _ at h₂
  linarith only [h₁,h₂,div_le_div_of_nonneg_left (sq_nonneg (fderiv ℝ g x v)) hx
    (le_add_of_nonneg_right (Real.exp_pos (-t)).le)]

end
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → ℝ} {x : E} {A : ℝ}

theorem geoGradient_at {f : E → ℝ} (hf : ContDiffAt ℝ 2 f x) (v : E) :
    ⟪v,fderiv ℝ (∇ f) x v⟫ = geoSecond f x v := by
  let T := (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have h : HasFDerivAt (∇ f) (T.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    T.hasFDerivAt.comp x (((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt)
  rw [h.fderiv,real_inner_comm,← toDual_apply_apply]
  exact DFunLike.congr_fun ((toDual ℝ E).apply_symm_apply (fderiv ℝ (fderiv ℝ f) x v)) v

theorem geoSmoothing_trace (W : Submodule ℝ E)
    (hg : ContDiffAt ℝ 2 g x) (hx : 0 < g x) (t B : ℝ)
    (hA : 0 ≤ A) (h : geoProjTrace W (fderiv ℝ (∇ (geoLogNorm g)) x) ≤ A) :
    geoProjTrace W (fderiv ℝ (∇ (fun y => B + geoSmoothing g t y)) x) ≤ A := by
  have hu : ContDiffAt ℝ 2 (geoLogNorm g) x := contDiffAt_const.mul (hg.log hx.ne')
  have hv : ContDiffAt ℝ 2 (fun y => B + geoSmoothing g t y) x :=
    contDiffAt_const.add (contDiffAt_const.mul ((hg.add contDiffAt_const).log
      (add_pos hx (Real.exp_pos _)).ne'))
  obtain ⟨ho,hs⟩ := geoChosenFrame_spec (W := W) rfl
  rw [geoProjTrace_orthonormal ho hs] at h ⊢
  simp_rw [geoGradient_at hu] at h
  simp_rw [geoGradient_at hv,geoSecond_const_add]
  apply le_of_mul_le_mul_left _ (add_pos hx (Real.exp_pos (-t)))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h hx.le).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.exp_pos (-t)).le) hA))
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => geoSmoothing_second hg hx _ t

end
end Bogomolov