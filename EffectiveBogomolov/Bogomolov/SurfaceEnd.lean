import Bogomolov.SurfaceRealization
import Bogomolov.ArithMetricGap

/-! The surface rows for endomorphisms at an archimedean place. -/
open Set Module MeasureTheory LinearMap
open scoped RealInnerProductSpace Pointwise
namespace Bogomolov
noncomputable section

variable {I A E F Y : Type*} [Field F] [Fintype I] [DecidableEq I]
    [AddCommGroup A] {P : A → I → F} {σ : F →+* ℂ} {l : Ultrafilter Y}
    (B : GeoExtension σ l) (H : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : geoLie (B.polarized H).toKummerPresentation ≃ₗ[ℝ] E)

variable [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    (u : geoEndRing H)

omit [FiniteDimensional ℝ E] in
theorem surfaceEnd_uniform (x : E) :
    geoUniform (B.polarized H) e (B.realEnd H e u x) =
      B.extendEnd H.toKummerPresentation (geoAlgEnd H u) (geoUniform (B.polarized H) e x) := by
  rw [geoUniform_apply,GeoExtension.realEnd_apply,e.symm_apply_apply,B.archEnd_apply,
    geoRepEnd_spec]
  rfl

theorem surfaceEnd_rows (k : ℕ) (τ : Bool) (a p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    let M := polarizationGram (B.realEnd H e u)
    SurfaceRows H (B.polarized H) (B.embed H.toKummerPresentation) e k
      (signedFamily (H.orbitFamily k) (H.orbitEnd k u.val) τ a p)
      (arithPadded M a p) (arithSigned τ M a) ∧
    SurfaceRows H (B.polarized H) (B.embed H.toKummerPresentation) e k
      (splitFamily (H.orbitFamily k) (H.orbitEnd k u.val) a q)
      (arithPadded M a q) 0 := by
  let v := B.endomorphism H.toKummerPresentation (geoAlgEnd H u)
  have hf (x : A) : v.toAddMonoidHom (B.embed H.toKummerPresentation x) =
      B.embed H.toKummerPresentation (u.val x) := by
    rw [← geoAlgEnd_eq H u]
    rfl
  have hr := metricEnd_regular (B.kummer H.toKummerPresentation) v
  have h := surfaceEnd_uniform B H e u
  exact ⟨jointMap_signed H (B.polarized H) _ e hf hr h k τ a p hp,
    jointMap_split H (B.polarized H) _ e hf hr h k a q hq⟩

end
end Bogomolov
