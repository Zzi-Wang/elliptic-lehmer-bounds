import Bogomolov.ProductProjection
import Bogomolov.ArithSurfaceGram

/-! Integrating the bilinear trace pairing of two independent
tangent projections. -/

open Set Module MeasureTheory LinearMap
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (D C : Module.End ℝ E)

def pairFormLinear : Module.End ℝ E →ₗ[ℝ] Module.End ℝ E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y =>
    trace ℝ E (X*D)*trace ℝ E (Y*D) / 4 - trace ℝ E (X*C*Y*C) / 2)
    (by intros; simp only [add_mul,map_add]; ring)
    (by intros; simp only [smul_mul_assoc,map_smul,smul_eq_mul]; ring)
    (by intros; simp only [add_mul,mul_add,map_add]; ring)
    (by intros; simp only [mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul]; ring)

def pairForm : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) →L[ℝ] ℝ :=
  let f : (E →L[ℝ] E) →ₗ[ℝ] Module.End ℝ E := toContinuousLinearMap.symm.toLinearMap
  toContinuousLinearMap (toContinuousLinearMap.toLinearMap.comp
    ((pairFormLinear D C).compl₁₂ f f))

theorem pairForm_apply (X Y : E →L[ℝ] E) :
    pairForm D C X Y =
      trace ℝ E (X.toLinearMap*D)*trace ℝ E (Y.toLinearMap*D)/4 -
        trace ℝ E (X.toLinearMap*C*Y.toLinearMap*C)/2 := rfl

variable [MeasurableSpace E] [BorelSpace E] [Fintype κ]
    {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P) (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    (he : GeoHermitian H.toKummerPresentation e) {S : Set A} (hs : IntegralProper P S)

theorem pairForm_integral {T : E → κ → E} (hm : ∀ k, Measurable (fun x => T x k))
    (hp : ∀ᵐ x ∂geoProb H e S, Orthonormal ℝ (T x) ∧
      Submodule.span ℝ (range (T x)) = geoLiftPlane H e S x) :
    ∫ z, pairForm D C (pairProjection (T z.1)) (pairProjection (T z.2))
        ∂(geoProb H e S).prod (geoProb H e S) =
      arithSurfaceGram (geoSample H e he hs).mean D C := by
  have _ := geoProb_probability H e hs
  have hi := pairProjection_integrable hm (hp.mono fun _ h => h.1)
  rw [integral_prod_bilin (pairForm D C) hi hi,mean_as_integral hm H e he hs hp,
    pairForm_apply,arithSurfaceGram,pow_two]
  rfl

end
end Bogomolov
