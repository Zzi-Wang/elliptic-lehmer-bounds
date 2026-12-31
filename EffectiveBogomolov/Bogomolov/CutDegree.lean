import Bogomolov.CutSquare
import Bogomolov.CutSurfaceRows

/-! Polarization in the unperturbed direction and the exact
coefficient of the trace integral. -/
open Set Module LinearMap
open scoped Pointwise
namespace Bogomolov
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem gram_perturb_identity (Q D C : Module.End ℝ E) (hq : trace ℝ E Q = 2) :
    arithSurfaceGram Q (1+D) C - arithSurfaceGram Q 1 0 - arithSurfaceGram Q D C =
      trace ℝ E (Q * D) := by
  have h := arithSurfaceGram_add Q 1 0 D C
  rw [zero_add] at h
  rw [h,arithAxisTrace,arithAxisTrace,arithBlockTrace,mul_one,hq,mul_zero,
    zero_mul,zero_mul,map_zero]
  ring

theorem signedCut_scalar {z t u m X Y Z : ℝ} {Q D C : Module.End ℝ E}
    (hz : 0 < z) (hq : trace ℝ E Q = 2)
    (hx : X = 2*(z*t)^2*arithSurfaceGram Q 1 0)
    (hy : Y = 2*(z*t)^2*arithSurfaceGram Q D C)
    (hz' : Z = 2*(z*t)^2*arithSurfaceGram Q (1+D) C)
    (h : 2*z*u = m*(Z-X-Y)) :
    u = m*z*(t^2*trace ℝ E (Q*D)) := by
  rw [hx,hy,hz',← mul_sub,← mul_sub,gram_perturb_identity Q D C hq] at h
  apply mul_left_cancel₀ (show 2*z ≠ 0 by positivity)
  rw [h]
  ring

open NumberField
variable {I A F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → F} {K : IntermediateField ℚ F}
    {n : ℕ} (D : ProjectiveMetricModel P K n) (H : PolarizedModel P)
    (h : ActionField H K)
    (a : ArithAbove K)

theorem placeSample_trace {T : Set A} (ht : IntegralProper P T) (hd : dimension P T = 1) :
    trace ℝ (archEuclidean P) (placeSample D H h a ht).mean = 2 := by
  let M := placeSample D H h a ht
  rw [trace_eq_sum_inner _ M.b,M.mean_trace]
  simp only [Fintype.card_fin,h.placeLocus_dimension,hd,mul_one,Nat.cast_ofNat]

end
end Bogomolov
