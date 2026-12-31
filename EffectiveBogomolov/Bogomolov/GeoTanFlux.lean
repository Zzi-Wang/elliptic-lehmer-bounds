import Bogomolov.GeoTanTrace
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! First variation in a coordinate chart. The tangential part of an
ambient vector field is pulled back by the differential. Differentiating
its orthogonality characterization isolates the shape operator. -/
namespace Bogomolov
open Set Module Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
variable {W E : Type*} [NormedAddCommGroup W] [NormedAddCommGroup E]
    [InnerProductSpace ℝ W] [InnerProductSpace ℝ E] [FiniteDimensional ℝ W]
    [FiniteDimensional ℝ E] {φ : W → E} {V : E → E} {x : W}

def geoPullField (φ : W → E) (V : E → E) (x : W) :=
  geoPseudo (fderiv ℝ φ x) (V (φ x))

def geoFlux (φ : W → E) (V : E → E) (x : W) :=
  areaFactor φ x • geoPullField φ V x

def geoShape (φ : W → E) (V : E → E) (x : W) : W →ₗ[ℝ] W :=
  let A := fderiv ℝ φ x
  let L := geoPseudo A
  (fderiv ℝ (geoPullField φ V) x).toLinearMap -
    (L.comp ((fderiv ℝ V (φ x)).comp A)).toLinearMap +
      (L.comp (fderiv ℝ (fderiv ℝ φ) x (geoPullField φ V x))).toLinearMap

theorem geo_area_smooth (hφ : AnalyticAt ℝ φ x) (hi : Function.Injective (fderiv ℝ φ x)) :
    ContDiffAt ℝ 1 (areaFactor φ) x := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ φ) x :=
    (hφ.contDiffAt (n := 2)).fderiv_right le_rfl
  exact (geoJacobian_smooth hi).comp x h

theorem geoPullField_smooth (hφ : AnalyticAt ℝ φ x) (hi : Function.Injective (fderiv ℝ φ x))
    (hV : ContDiffAt ℝ 1 V (φ x)) : ContDiffAt ℝ 1 (geoPullField φ V) x :=
  ((geoPseudo_smooth hi).comp x hφ.fderiv.contDiffAt).clm_apply
    (hV.comp x hφ.contDiffAt)

theorem geoFlux_smooth (hφ : AnalyticAt ℝ φ x) (hi : Function.Injective (fderiv ℝ φ x))
    (hV : ContDiffAt ℝ 1 V (φ x)) : ContDiffAt ℝ 1 (geoFlux φ V) x :=
  (geo_area_smooth hφ hi).smul (geoPullField_smooth hφ hi hV)

theorem geoFlux_zero (φ : W → E) {V : E → E} {x : W} (hx : V (φ x) = 0) :
    geoFlux φ V x = 0 := by
  rw [geoFlux,geoPullField,hx,map_zero,smul_zero]

theorem geoShape_inner (hφ : AnalyticAt ℝ φ x) (hi : Function.Injective (fderiv ℝ φ x))
    (hV : ContDiffAt ℝ 1 V (φ x)) (z w : W) :
    ⟪fderiv ℝ φ x (geoShape φ V x z),fderiv ℝ φ x w⟫ =
      ⟪V (φ x) - fderiv ℝ φ x (geoPullField φ V x),fderiv ℝ (fderiv ℝ φ) x z w⟫ := by
  let G := fderiv ℝ φ
  let H := fderiv ℝ G x
  let F := geoPullField φ V
  let L := geoPseudo (G x)
  let l := fun t : ℝ => x + t • z
  have hl : HasDerivAt l z 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const z).const_add x
  have h0 : l 0 = x := by simp [l]
  have hG : HasDerivAt (G ∘ l) (H z) 0 :=
    hφ.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hl h0.symm
  have hF : HasDerivAt (F ∘ l) (fderiv ℝ F x z) 0 :=
    ((geoPullField_smooth hφ hi hV).differentiableAt one_ne_zero).hasFDerivAt
      |>.comp_hasDerivAt_of_eq _ hl h0.symm
  have hY : HasDerivAt (V ∘ φ ∘ l) (fderiv ℝ V (φ x) (G x z)) 0 :=
    ((hV.differentiableAt one_ne_zero).hasFDerivAt.comp x hφ.differentiableAt.hasFDerivAt)
      |>.comp_hasDerivAt_of_eq _ hl h0.symm
  have hw : HasDerivAt (fun t => G (l t) w) (H z w) 0 := by
    simpa only [map_zero,add_zero,Function.comp_apply] using hG.clm_apply (hasDerivAt_const 0 w)
  have he : (fun t => ⟪G (l t) (F (l t)),G (l t) w⟫) =ᶠ[𝓝 (0:ℝ)]
      (fun t => ⟪V (φ (l t)),G (l t) w⟫) := by
    have hc : Tendsto (G ∘ l) (𝓝 0) (𝓝 (G x)) := by
      simpa only [Function.comp_apply,h0] using hG.continuousAt.tendsto
    filter_upwards [hc.eventually (geo_injective_open hi)] with t ht
    exact geoPseudo_inner ht _ _
  have h := ((hG.clm_apply hF).inner ℝ hw).unique
    ((hY.inner ℝ hw).congr_of_eventuallyEq he)
  simp only [Function.comp_apply,h0,inner_add_left] at h
  have hsym : H z (F x) = H (F x) z :=
    (hφ.contDiffAt (n := ω)).isSymmSndFDerivAt_of_omega.eq _ _
  change ⟪G x (fderiv ℝ F x z - L (fderiv ℝ V (φ x) (G x z)) +
    L (H (F x) z)),G x w⟫ = ⟪V (φ x) - G x (F x),H z w⟫
  rw [map_add,map_sub,inner_add_left,inner_sub_left,inner_sub_left,
    geoPseudo_inner hi,geoPseudo_inner hi,← hsym]
  linarith

theorem geo_area_derivative (hφ : AnalyticAt ℝ φ x) (hi : Function.Injective (fderiv ℝ φ x))
    (z : W) :
    fderiv ℝ (areaFactor φ) x z =
      areaFactor φ x * geoTrace ((geoPseudo (fderiv ℝ φ x)).comp
        (fderiv ℝ (fderiv ℝ φ) x z)) := by
  let l := fun t : ℝ => x + t • z
  have hl : HasDerivAt l z 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const z).const_add x
  have h0 : l 0 = x := by simp [l]
  have h := hφ.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq _ hl h0.symm
  have hi' : Function.Injective ((fderiv ℝ φ ∘ l) 0) := by
    rw [Function.comp_apply,h0]
    exact hi
  have hd := geo_jacobian_variation h hi'
  simp only [Function.comp_apply,h0] at hd
  exact (((geo_area_smooth hφ hi).differentiableAt one_ne_zero).hasFDerivAt
    |>.comp_hasDerivAt_of_eq _ hl h0.symm).unique hd

end
end Bogomolov