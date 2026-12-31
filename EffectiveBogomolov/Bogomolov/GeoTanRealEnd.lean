import Bogomolov.GeoTanArchEnd
import Bogomolov.GeoTanImaginary

/-! Real representations in arbitrary frames of the complex Lie
algebra. The image consists exactly of complex-linear maps
preserving the period group. -/
namespace Bogomolov
open Set Module
noncomputable section
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem geo_complex_smul (a : ℂ) (v : V) :
    a • v = a.re • v + a.im • (Complex.I • v) := by
  conv_lhs => rw [← Complex.re_add_im a,add_smul,mul_smul]
  exact congrArg₂ (· + ·) (IsScalarTower.algebraMap_smul ℂ a.re v)
    (IsScalarTower.algebraMap_smul ℂ a.im (Complex.I • v))

def geoConjEnd (e : V ≃ₗ[ℝ] E) : Module.End ℂ V →+* Module.End ℝ E where
  toFun L := e.conj (L.restrictScalars ℝ)
  map_zero' := map_zero e.conj
  map_add' L M := map_add e.conj (L.restrictScalars ℝ) (M.restrictScalars ℝ)
  map_one' := by
    apply LinearMap.ext
    intro z
    exact e.apply_symm_apply z
  map_mul' L M := by
    apply LinearMap.ext
    intro z
    change e (L (M (e.symm z))) = e (L (e.symm (e (M (e.symm z)))))
    rw [e.symm_apply_apply]

theorem geoConjEnd_apply (e : V ≃ₗ[ℝ] E) (L : Module.End ℂ V) (x : E) :
    geoConjEnd e L x = e (L (e.symm x)) := rfl

theorem geoConjEnd_image (e : V ≃ₗ[ℝ] E) (T : Module.End ℝ E)
    (h : ∀ z, T (e (Complex.I • e.symm z)) = e (Complex.I • e.symm (T z))) :
    ∃ L : Module.End ℂ V, geoConjEnd e L = T := by
  let U := e.symm.conj T
  have hi (v : V) : U (Complex.I • v) = Complex.I • U v := by
    have h' := h (e v)
    rw [e.symm_apply_apply] at h'
    exact (congrArg e.symm h').trans (e.symm_apply_apply _)
  let L : Module.End ℂ V := {
    toFun := U
    map_add' := map_add U
    map_smul' := fun a v => by
      rw [RingHom.id_apply,geo_complex_smul,geo_complex_smul a (U v),
        map_add,map_smul,map_smul,hi] }
  refine ⟨L,LinearMap.ext fun z => ?_⟩
  change e (e.symm (T (e (e.symm z)))) = T z
  rw [e.apply_symm_apply,e.apply_symm_apply]

variable {I A F Y : Type*} [Field F] [AddCommGroup A] [Fintype I]
    [DecidableEq I] {P : A → I → F} {l : Ultrafilter Y} {σ : F →+* ℂ}
    (B : GeoExtension σ l) (D : PolarizedModel P)
    [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    (e : geoLie (B.polarized D).toKummerPresentation ≃ₗ[ℝ] E)

def GeoExtension.realEnd : geoEndRing D →+* Module.End ℝ E :=
  (geoConjEnd e).comp (B.archEnd D)

theorem GeoExtension.realEnd_apply (u : geoEndRing D) (x : E) :
    B.realEnd D e u x = e (B.archEnd D u (e.symm x)) := rfl

theorem GeoExtension.realEnd_image (T : Module.End ℝ E)
    (h : ∀ z, T (e (Complex.I • e.symm z)) = e (Complex.I • e.symm (T z)))
    (hp : ∀ z ∈ geoPeriods (B.polarized D) e, T z ∈ geoPeriods (B.polarized D) e) :
    ∃ u : geoEndRing D, B.realEnd D e u = T := by
  obtain ⟨L,hL⟩ := geoConjEnd_image e T h
  have hL' (z) (hz : z ∈ (geoExp (B.polarized D)).ker) :
      L z ∈ (geoExp (B.polarized D)).ker := by
    have he : e z ∈ geoPeriods (B.polarized D) e := by
      rw [geoPeriods,AddMonoidHom.mem_ker,geoUniform_apply,e.symm_apply_apply]
      exact hz
    have ht := hp (e z) he
    rw [← hL,geoConjEnd_apply,e.symm_apply_apply,geoPeriods,AddMonoidHom.mem_ker,
      geoUniform_apply,e.symm_apply_apply] at ht
    exact ht
  obtain ⟨u,hu⟩ := B.archEnd_image D L hL'
  exact ⟨u,(congrArg (geoConjEnd e) hu).trans hL⟩

end
end Bogomolov