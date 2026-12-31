import Bogomolov.GeoTanSecond
import Bogomolov.GeoTanCellRep

/-! Uniform Hessian bounds for a periodic perturbation and the
curvature calculation in an arbitrary orthonormal complex pair. -/
namespace Bogomolov
open Set Module Filter Topology MvPolynomial
open scoped RealInnerProductSpace
noncomputable section
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Γ : AddSubgroup E}

theorem geo_fderiv_periodic {f : E → V} (hf : Differentiable ℝ f)
    (hp : ∀ g ∈ Γ, ∀ x, f (g+x) = f x)
    (g : E) (hg : g ∈ Γ) (x : E) : fderiv ℝ f (g+x) = fderiv ℝ f x := by
  have h : HasFDerivAt (fun y => f (g+y)) (fderiv ℝ f (g+x)) x :=
    (hf _).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_add g)
  rw [show (fun y => f (g+y)) = f from funext (hp _ hg)] at h
  exact h.fderiv.symm

end
noncomputable section
variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    {m n : ℕ} (H : PolarizedModel P) (Q : QuarticLift I ℂ m)
    (hQ : Q.represents P) {p : MvPolynomial I ℂ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : polarizationSpace H ≃ₗ[ℝ] E)
    (he : ∀ u v, ⟪e u,e v⟫ = canonicalLevi H Q u v)
    (F : E → ℝ) (t : ℝ)

theorem geoSecond_bound (hF : ContDiff ℝ 2 F)
    (hp : ∀ g ∈ geoPeriods H e, ∀ x, F (g+x) = F x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x v, ‖v‖ = 1 → |geoSecond F x v| ≤ C := by
  let G := fderiv ℝ (fderiv ℝ F)
  have h₁ := hF.fderiv_right (m := 1) (by norm_num)
  have hc : Continuous G := h₁.continuous_fderiv one_ne_zero
  have hg := geo_fderiv_periodic (h₁.differentiable one_ne_zero)
    (geo_fderiv_periodic (hF.differentiable (by norm_num)) hp)
  have _ := FiniteDimensional.proper_real E
  obtain ⟨C,hC⟩ := (geoCell_bounded H e).isCompact_closure.exists_bound_of_continuousOn (f := G) hc.continuousOn
  refine ⟨max C 0,le_max_right _ _,fun x v hv => ?_⟩
  obtain ⟨g,hg',_⟩ := geoCell_unique H e x
  have hb : ‖G x‖ ≤ C := (congrArg norm (hg g.val g.prop x).symm).trans_le
    (hC _ (subset_closure hg'))
  change ‖G x v v‖ ≤ _
  apply ((G x v).le_opNorm v).trans
  rw [hv,mul_one]
  exact ((G x).le_opNorm v).trans (by rw [hv,mul_one]; exact hb.trans (le_max_left _ _))

include hQ in
theorem geo_potential_smooth (hp : p.IsHomogeneous n) {x : E}
    (hx : eval (P (geoUniform H e x)) p ≠ 0) :
    ContDiffAt ℝ 2 (metricPotential H Q p n ∘ e.symm) x :=
  ((metricPotential_smooth H Q hQ hp (a := e.symm x) hx).of_le (by simp)).comp x
    e.symm.toContinuousLinearEquiv.contDiff.contDiffAt

include hQ he in
theorem geo_potential_pair (hp : p.IsHomogeneous n) {x : E}
    (hx : eval (P (geoUniform H e x)) p ≠ 0) {v : E} (hv : ‖v‖ = 1) :
    geoSecond (metricPotential H Q p n ∘ e.symm) x v +
      geoSecond (metricPotential H Q p n ∘ e.symm) x (geoImag H.toKummerPresentation e v) =
        2 * Real.pi * n := by
  let L := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hs := (metricPotential_smooth H Q hQ hp (a := e.symm x) hx).of_le (show 2 ≤ _ by simp)
  have h₁ (y) : geoSecond (metricPotential H Q p n ∘ e.symm) x y =
      geoSecond (metricPotential H Q p n) (e.symm x) (e.symm y) :=
    geoSecond_linear L (x := x) hs y
  have hu := metricPotential_levi H Q hQ hp (a := e.symm x) hx (e.symm v) (e.symm v)
  rw [leviPair,← he,e.apply_symm_apply,real_inner_self_eq_norm_sq,hv,one_pow,mul_one] at hu
  rw [h₁,h₁,geoImag_apply,e.symm_apply_apply,mul_comm (2 * Real.pi)]
  exact (div_eq_iff (by positivity : 2 * Real.pi ≠ 0)).mp hu

include hQ in
theorem geoWeightLog_second (hp : p.IsHomogeneous n) (hF : ContDiff ℝ 2 F) {x : E}
    (hx : eval (P (geoUniform H e x)) p ≠ 0) (v : E) :
    geoSecond (geoWeightLog H Q e F t p n) x v =
      -2 * (geoSecond (metricPotential H Q p n ∘ e.symm) x v + ((n:ℝ)*t) * geoSecond F x v) := by
  have hs := geo_potential_smooth H Q hQ e hp hx
  have hv := hs.add ((contDiffAt_const (c := (n:ℝ)*t)).mul hF.contDiffAt)
  exact (geoSecond_smul (-2) hv v).trans (by
    rw [geoSecond_add hs _ v,geoSecond_smul _ hF.contDiffAt]
    exact contDiffAt_const.mul hF.contDiffAt)

end
end Bogomolov