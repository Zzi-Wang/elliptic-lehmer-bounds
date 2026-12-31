import Bogomolov.SurfaceEnd
import SchemeBridge.MetricCycle

/-! Surface degrees of all signed and split presentations on the
square of an integral curve. -/

open Bogomolov Set Module NumberField
open scoped RealInnerProductSpace Pointwise
noncomputable section
namespace SchemeBridge

variable {I A E F Y : Type*} [Field F] [Fintype I] [DecidableEq I]
    [AddCommGroup A] {P : A → I → F} {σ : F →+* ℂ} {l : Ultrafilter Y}
    (B : GeoExtension σ l) (H : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : geoLie (B.kummer H.toKummerPresentation) ≃ₗ[ℝ] E)
    {m k : ℕ} (Q : QuarticLift I ℂ m)
    (hQ : Q.represents (B.coords H.toKummerPresentation))
    (he : ∀ x y, ⟪e x,e y⟫ = canonicalLevi (B.polarized H) Q x y)
    (hj : GeoHermitian (B.kummer H.toKummerPresentation) e)
    {T : Set A} (ht : IntegralProper P T) (hd : dimension P T = 1)

include hQ he hd in
theorem surface_degree {M : SectionFamily (A × A) F} {D C : Module.End ℝ E}
    (h : SurfaceRows H (B.polarized H) (B.embed H.toKummerPresentation) e k M D C) :
    (M.degree (T ×ˢ T):ℝ) = 2*(graphScale k * projectiveDegree P T)^2 *
      arithSurfaceGram (B.archSample H e hj ht).mean D C := by
  obtain ⟨ι,_,_,p,hp,hL⟩ := SurfaceRows.realize B H e Q hQ he h
  have hs := B.proper H.toKummerPresentation ht
  have hs' := p.proper (integral_segre_square (B.polarized H) hs)
  have h' := pairChange_mass (B.polarized H) e hj p hL hs
    ((B.dimension_eq H.toKummerPresentation T).trans hd)
  rw [metric_cycle_real_degree p.model p.lift p.represents p.axes p.inner
        hs'.closed hs'.integral,hp,
      metric_cycle_real_degree (B.polarized H) Q hQ e he hs.closed hs.integral,
      B.projectiveDegree_eq,arithSurfaceGram_scale] at h'
  have hM : (B.archSample H e hj ht).mean = (geoSample (B.polarized H) e hj hs).mean :=
    geoSampleAt_mean (B.polarized H) e hj hs (B.ambientDim_eq H.toKummerPresentation)
      (B.dimension_eq H.toKummerPresentation T)
  rw [h',hM]
  ring

end SchemeBridge
end
