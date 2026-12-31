import Bogomolov.GeoTanPLLevi

/-! Green's identity for arbitrary smooth periodic functions on
a possibly singular periodic complex cycle. -/
namespace Bogomolov
open Set Filter Topology Module MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace Gradient
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f g : E → ℝ} {Γ : AddSubgroup E}

theorem geo_gradient_periodic (hf : ContDiff ℝ 2 f)
    (hp : ∀ z ∈ Γ, ∀ x, f (z+x) = f x) (z : E) (hz : z ∈ Γ) (x : E) :
    ∇ f (z+x) = ∇ f x := by
  change (toDual ℝ E).symm (fderiv ℝ f (z+x)) = (toDual ℝ E).symm (fderiv ℝ f x)
  rw [geo_fderiv_periodic (hf.differentiable (by norm_num)) hp z hz x]

theorem geo_green_trace (W : Submodule ℝ E) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (x : E) :
    geoProjTrace W (fderiv ℝ (g • ∇ f) x) - geoProjTrace W (fderiv ℝ (f • ∇ g) x) =
      geoProjTrace W (fderiv ℝ (∇ f) x) * g x - f x * geoProjTrace W (fderiv ℝ (∇ g) x) := by
  obtain ⟨ho,hs⟩ := geoChosenFrame_spec (W := W) rfl
  simp_rw [geoProjTrace_orthonormal ho hs]
  rw [fderiv_smul (hg.differentiable (by norm_num) x)
      ((geoGradient_smooth hf).differentiable one_ne_zero x),
    fderiv_smul (hf.differentiable (by norm_num) x)
      ((geoGradient_smooth hg).differentiable one_ne_zero x),
    Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let v := geoChosenFrame W (finrank ℝ W) i
  change ⟪v,g x • fderiv ℝ (∇ f) x v + fderiv ℝ g x v • ∇ f x⟫ -
    ⟪v,f x • fderiv ℝ (∇ g) x v + fderiv ℝ f x v • ∇ g x⟫ = _
  simp only [inner_add_right,real_inner_smul_right,real_inner_comm (∇ f x) v,
    real_inner_comm (∇ g x) v,inner_gradient_left]
  unfold v
  ring

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P) (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A}

def geoLap (S : Set A) (u : E → ℝ) : E → ℝ := geoTangentialDiv D e S (∇ u)

theorem geoLap_const_add (S : Set A) (u : E → ℝ) (B : ℝ) :
    geoLap D e S (fun y => B+u y) = geoLap D e S u := by
  have he : ∇ (fun y => B+u y) = ∇ u := by
    funext x
    change (toDual ℝ E).symm (fderiv ℝ (fun y => B+u y) x) = (toDual ℝ E).symm (fderiv ℝ u x)
    rw [fderiv_const_add]
  rw [geoLap,he,geoLap]

theorem geoLap_periodic (S : Set A) (hf : ContDiff ℝ 2 f)
    (hp : ∀ z ∈ geoPeriods D e, ∀ x, f (z+x) = f x)
    (z : E) (hz : z ∈ geoPeriods D e) (x : E) :
    geoLap D e S f (z+x) = geoLap D e S f x := by
  rw [geoLap,geoTangentialDiv,geoTangentialDiv,
    geo_fderiv_periodic ((geoGradient_smooth hf).differentiable one_ne_zero)
      (geo_gradient_periodic hf hp) z hz x,geoLiftPlane,geoLiftPlane,map_add,
    show geoUniform D e z = 0 from hz,zero_add]

variable [MeasurableSpace E] [BorelSpace E]

theorem geoTangentialDiv_local (hs : IntegralProper P S)
    {V : E → E} (hv : ContDiff ℝ 1 V) :
    LocallyIntegrable (geoTangentialDiv D e S V) (geoCycleMeasure D e S) := by
  have _ := geoCycle_finite_compacts D e hs
  have hh : Continuous (fun y => (finrank ℝ E : ℝ)*‖fderiv ℝ V y‖) :=
    continuous_const.mul (hv.continuous_fderiv one_ne_zero).norm
  refine hh.locallyIntegrable.mono (geoTangentialDiv_aemeasurable D e hs hv)
    (ae_of_all _ fun y => ?_)
  exact (geoTangentialDiv_bound D e S V y).trans (le_abs_self _)

theorem geoLap_local (hs : IntegralProper P S) (hf : ContDiff ℝ 2 f) :
    LocallyIntegrable (geoLap D e S f) (geoCycleMeasure D e S) :=
  geoTangentialDiv_local D e hs (geoGradient_smooth hf)

theorem geoCell_integrable {u : E → ℝ} (h : LocallyIntegrable u (geoCycleMeasure D e S)) :
    IntegrableOn u (geoCell D e) (geoCycleMeasure D e S) := by
  have _ := FiniteDimensional.proper_real E
  exact (h.integrableOn_isCompact (geoCell_bounded D e).isCompact_closure).mono_set subset_closure

theorem geo_green_identity (he : GeoHermitian D.toKummerPresentation e)
    (hs : IntegralProper P S) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfp : ∀ z ∈ geoPeriods D e, ∀ x, f (z+x) = f x)
    (hgp : ∀ z ∈ geoPeriods D e, ∀ x, g (z+x) = g x) :
    (∫ x in geoCell D e, geoLap D e S f x * g x ∂geoCycleMeasure D e S) =
      ∫ x in geoCell D e, f x * geoLap D e S g x ∂geoCycleMeasure D e S := by
  have h₁ : ContDiff ℝ 1 (g • ∇ f) := (hg.of_le (by norm_num)).smul (geoGradient_smooth hf)
  have h₂ : ContDiff ℝ 1 (f • ∇ g) := (hf.of_le (by norm_num)).smul (geoGradient_smooth hg)
  have hv := geo_period_stokes D e he hs (V := g • ∇ f - f • ∇ g) (h₁.sub h₂) (by
    intro z x
    simp only [Pi.sub_apply,Pi.smul_apply',hfp _ z.prop,hgp _ z.prop,
      geo_gradient_periodic hf hfp _ z.prop,geo_gradient_periodic hg hgp _ z.prop])
  rw [geoTangentialDiv_sub D e S h₁ h₂] at hv
  rw [← sub_eq_zero,← integral_sub
    (geoCell_integrable D e ((geoLap_local D e hs hf).mul_continuous hg.continuous))
    (geoCell_integrable D e ((geoLap_local D e hs hg).continuous_mul hf.continuous))]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) hv
  exact (geo_green_trace _ hf hg x).symm

end
end Bogomolov