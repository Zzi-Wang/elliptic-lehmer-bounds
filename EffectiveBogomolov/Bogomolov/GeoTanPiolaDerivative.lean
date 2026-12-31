import Bogomolov.GeoTanPiola

/-! Pointwise Jacobian as a signed sum of directional derivatives.
Only the scalar test function requires compact support in applications. -/
namespace Bogomolov
open Set Module Matrix Equiv
open scoped ContDiff
noncomputable section
variable {W ι : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [Fintype ι] [DecidableEq ι] (b : ι → W) (i : ι)
    {G : ι → W → ℝ} {f : W → ℝ} {x : W}

def geoDMatrix (G : ι → W → ℝ) (x : W) :=
  Matrix.of fun j k => fderiv ℝ (G j) x (b k)

def geoPiola (G : ι → W → ℝ) (f : W → ℝ) (σ : Perm ι) (x : W) :=
  ((σ.sign:ℤ):ℝ) * (f x * ∏ j ∈ Finset.univ.erase i, fderiv ℝ (G j) x (b (σ j)))

theorem geoPiola_smooth (hG : ∀ j, AnalyticAt ℝ (G j) x)
    (hf : ContDiffAt ℝ 1 f x) (σ : Perm ι) : ContDiffAt ℝ 1 (geoPiola b i G f σ) x := by
  apply ContDiffAt.mul contDiffAt_const
  apply hf.mul
  exact geo_product_smooth
    (f := fun j x => fderiv ℝ (G j) x (b (σ j)))
    (fun j => (hG j).fderiv.contDiffAt.clm_apply contDiffAt_const) _

theorem geoPiola_identity (hG : ∀ j, AnalyticAt ℝ (G j) x)
    (hf : DifferentiableAt ℝ f x) :
    (∑ σ : Perm ι, fderiv ℝ (geoPiola b i G f σ) x (b (σ i))) =
      ((geoDMatrix b G x).updateRow i (fderiv ℝ f x ∘ b)).det := by
  let M := geoDMatrix b G x
  let H := fun j k l => fderiv ℝ (fderiv ℝ (G j)) x (b k) (b l)
  have hs (j k l) : H j k l = H j l k :=
    ((hG j).contDiffAt (n := ω)).isSymmSndFDerivAt_of_omega.eq _ _
  rw [← geo_piola_algebra i _ H hs _ (f x)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  let p := fun t : ℝ => x + t • b (σ i)
  have hp : HasDerivAt p (b (σ i)) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (b (σ i))).const_add x
  have hp0 : p 0 = x := by simp [p]
  let F := fun j t => fderiv ℝ (G j) (p t) (b (σ j))
  have hF (j) : HasDerivAt (F j) (H j (σ i) (σ j)) 0 := by
    have h := (hG j).fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hp hp0.symm
    simpa only [map_zero,add_zero,Function.comp_apply] using
      h.clm_apply (hasDerivAt_const 0 (b (σ j)))
  have hu := HasDerivAt.fun_finsetProd (f := F)
    (f' := fun j => H j (σ i) (σ j)) (u := Finset.univ.erase i) (fun j _ => hF j)
  have h₁ := (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hp0.symm).fun_mul hu
  have hd : DifferentiableAt ℝ (geoPiola b i G f σ) x := by
    have hprod : ContDiffAt ℝ 1
        (fun y => ∏ j ∈ Finset.univ.erase i, fderiv ℝ (G j) y (b (σ j))) x :=
      geo_product_smooth (f := fun j y => fderiv ℝ (G j) y (b (σ j)))
        (fun j => (hG j).fderiv.contDiffAt.clm_apply contDiffAt_const) _
    exact differentiableAt_const _ |>.mul (hf.mul (hprod.differentiableAt one_ne_zero))
  have he := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hp0.symm
  have h₃ := h₁.const_mul ((σ.sign:ℤ):ℝ)
  simp only [Function.comp_apply,hp0,F,smul_eq_mul] at h₃
  exact he.unique h₃

end
end Bogomolov