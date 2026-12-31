import Bogomolov.GeoTanTangentChart

/-! The complex structure on the real covering space and its tangent
planes. A real linear frame comes from a Hermitian metric precisely
when multiplication by i preserves its norm. -/
namespace Bogomolov
open Set Module Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section

theorem geo_complex_hessian {W E : Type*} [NormedAddCommGroup W] [NormedAddCommGroup E]
    [NormedSpace ℝ W] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : W → E} {x : W} (ha : AnalyticAt ℝ φ x) (J : W →ₗ[ℝ] W) (K : E →L[ℝ] E)
    (hK : ∀ v, K (K v) = -v)
    (hc : ∀ᶠ y in 𝓝 x, ∀ v, fderiv ℝ φ y (J v) = K (fderiv ℝ φ y v)) (v w : W) :
    fderiv ℝ (fderiv ℝ φ) x (J v) (J w) = -fderiv ℝ (fderiv ℝ φ) x v w := by
  let G := fderiv ℝ φ
  let H := fderiv ℝ G x
  have h (v w : W) : H v (J w) = K (H v w) := by
    let l := fun t : ℝ => x + t • v
    have hl : HasDerivAt l v 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
    have h0 : l 0 = x := by simp [l]
    have hG : HasDerivAt (G ∘ l) (H v) 0 :=
      ha.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hl h0.symm
    have hw (u : W) : HasDerivAt (fun t => G (l t) u) (H v u) 0 := by
      simpa only [map_zero,add_zero,Function.comp_apply] using hG.clm_apply (hasDerivAt_const 0 u)
    have ht := hl.continuousAt.tendsto
    rw [h0] at ht
    exact (hw (J w)).unique ((K.hasFDerivAt.comp_hasDerivAt _ (hw w)).congr_of_eventuallyEq
      ((ht.eventually hc).mono fun _ h => h w))
  have hs (v w : W) : H v w = H w v :=
    (ha.contDiffAt (n := ω)).isSymmSndFDerivAt_of_omega.eq _ _
  change H (J v) (J w) = -H v w
  rw [h,hs (J v),h,hK,hs]

variable {I A E : Type*} [AddCommGroup A] {P : A → I → ℂ}
    (H : KummerPresentation P) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : geoLie H ≃ₗ[ℝ] E) {S : Set A} {x : A}

def GeoHermitian : Prop := ∀ v : geoLie H, ‖e (Complex.I • v)‖ = ‖e v‖

theorem geoHermitian_complex [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    (L : geoLie H ≃ₗ[ℂ] E) : GeoHermitian H (L.restrictScalars ℝ) := by
  intro v
  change ‖L (Complex.I • v)‖ = ‖L v‖
  rw [map_smul,norm_smul,Complex.norm_I,one_mul]

def geoImag : E →ₗ[ℝ] E :=
  e.toLinearMap.comp (((Complex.I • LinearMap.id :
    geoLie H →ₗ[ℂ] geoLie H).restrictScalars ℝ).comp e.symm.toLinearMap)

theorem geoImag_apply (v : E) : geoImag H e v = e (Complex.I • e.symm v) := rfl

theorem geoImag_square (v : E) : geoImag H e (geoImag H e v) = -v := by
  rw [geoImag_apply,geoImag_apply,e.symm_apply_apply,smul_smul,Complex.I_mul_I,
    neg_one_smul,map_neg,e.apply_symm_apply]

theorem geoImag_preserves {v : E} (hv : v ∈ geoPlane H e S x) :
    geoImag H e v ∈ geoPlane H e S x := by
  rw [geoPlane_iff,geoImag_apply,e.symm_apply_apply]
  exact Submodule.smul_mem _ _ ((geoPlane_iff H e).mp hv)

def geoPlaneImag (S : Set A) (x : A) : geoPlane H e S x →ₗ[ℝ] geoPlane H e S x :=
  (geoImag H e).restrict fun _ hv => geoImag_preserves H e hv

theorem geoPlaneImag_square (v : geoPlane H e S x) :
    geoPlaneImag H e S x (geoPlaneImag H e S x v) = -v :=
  Subtype.ext (geoImag_square H e _)

theorem geoPlaneImag_coord (v : geoPlane H e S x) :
    geoPlaneCoord H e S x (geoPlaneImag H e S x v) = Complex.I • geoPlaneCoord H e S x v := by
  apply Subtype.ext
  exact congrArg (fun z : geoLie H => z.val) (e.symm_apply_apply (Complex.I • e.symm v.val))

end
noncomputable section
variable {I A E : Type*} [AddCommGroup A] {P : A → I → ℂ}
    (H : KummerPresentation P) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : geoLie H ≃ₗ[ℝ] E)

theorem geoImag_inner (he : GeoHermitian H e) (v w : E) :
    ⟪geoImag H e v,geoImag H e w⟫ = ⟪v,w⟫ := by
  let J : E →ₗᵢ[ℝ] E := { geoImag H e with
    norm_map' := fun v => (he (e.symm v)).trans (congrArg norm (e.apply_symm_apply _)) }
  exact J.inner_map_map v w

end
end Bogomolov