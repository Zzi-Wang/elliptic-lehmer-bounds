import Bogomolov.ProductAxes
import Bogomolov.MetricProductGreen

/-! The canonical metric on the Segre square is the orthogonal sum. -/
open Set Filter Topology Module
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P)
    {m n : ℕ} (Q : QuarticLift I ℂ m) (R : QuarticLift (I × I) ℂ n)
    (hQ : Q.rigid P) (hR : R.rigid (segreSquare P))

local notation "V" => geoLie H.toKummerPresentation
local notation "W" => geoLie H.squareModel.toKummerPresentation

include hQ hR in
theorem squareLevi (x y : W) :
    canonicalLevi H.squareModel R x y =
      canonicalLevi H Q (squareForward H x).1 (squareForward H y).1 +
      canonicalLevi H Q (squareForward H x).2 (squareForward H y).2 := by
  let U := (ContinuousLinearMap.fst ℂ V V).comp (squareForward H).toContinuousLinearMap
  let T := (ContinuousLinearMap.snd ℂ V V).comp (squareForward H).toContinuousLinearMap
  let s := metricOriginFrame H
  let p := fun z => boxCoords (s (U z)) (s (T z))
  have h₀ := metricOriginFrame_spec H
  have ht (L : W →L[ℂ] V) : Tendsto L (𝓝 0) (𝓝 0) := by
    simpa using (L.continuous.continuousAt (x := 0)).tendsto
  have hp : metricFrame (segreSquare P) (geoExp H.squareModel) p 0 := by
    constructor
    · have h₁ := h₀.1.comp_of_eq (U.analyticAt 0) (map_zero _)
      have h₂ := h₀.1.comp_of_eq (T.analyticAt 0) (map_zero _)
      exact analyticAt_pi_iff.mpr fun k => (geo_analytic_coord h₁ k.1).fun_mul
        (geo_analytic_coord h₂ k.2)
    · filter_upwards [(ht U).eventually h₀.2,(ht T).eventually h₀.2] with z h₁ h₂
      obtain ⟨a,ha,ha'⟩ := h₁
      obtain ⟨b,hb,hb'⟩ := h₂
      refine ⟨a*b,mul_ne_zero ha hb,?_⟩
      change boxCoords (metricOriginFrame H (U z)) (metricOriginFrame H (T z)) = _
      rw [ha',hb',boxCoords_scale,← squareForward_spec H]
      rfl
  let f := Q.green complexValue ∘ s
  have hf : ContDiffAt ℝ 2 f 0 := (h₀.green_smooth H Q hQ.1 h₀).of_le (by simp)
  have hf' (L : W →L[ℂ] V) : ContDiffAt ℝ 2 f (L 0) := by rw [map_zero]; exact hf
  have hg (L : W →L[ℂ] V) : ContDiffAt ℝ 2 (f ∘ L) 0 :=
    (hf' L).comp 0 (L.restrictScalars ℝ).contDiff.contDiffAt
  have he : ∀ᶠ z in 𝓝 0, (R.green complexValue ∘ p) z =
      1 * (f ∘ U) z + 1 * (f ∘ T) z + 0 := by
    filter_upwards [(ht U).eventually h₀.2,(ht T).eventually h₀.2] with z h₁ h₂
    obtain ⟨a,ha,ha'⟩ := h₁
    obtain ⟨b,hb,hb'⟩ := h₂
    let ι := RingHom.id ℂ
    have h := Q.represents_map hQ.1 ι
    simp only [Function.comp_apply,p,s,f,ha',hb',one_mul,add_zero]
    exact rigid_product_green (P := P) (T := P) Q Q R hQ hQ hR H H ι complexValue
      (metricCone_scale (metricCone_mk h.1 _) ha)
      (metricCone_scale (metricCone_mk h.1 _) hb)
  rw [← canonicalLevi_frame H.squareModel R hR.1 hp,
    metricLevi_affine (hg U) (hg T) he,leviPair_linear U (hf' U),leviPair_linear T (hf' T),
    map_zero,map_zero,one_mul,one_mul]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem squareAxes_inner (e : V ≃ₗ[ℝ] E)
    (Q : QuarticLift I ℂ m) (R : QuarticLift (I × I) ℂ n)
    (hQ : Q.rigid P) (hR : R.rigid (segreSquare P))
    (he : ∀ x y, ⟪e x,e y⟫ = canonicalLevi H Q x y) (x y : W) :
    ⟪squareAxes H e x,squareAxes H e y⟫ = canonicalLevi H.squareModel R x y := by
  rw [squareLevi H Q R hQ hR,WithLp.prod_inner_apply,← he,← he]
  rfl

end
end Bogomolov
