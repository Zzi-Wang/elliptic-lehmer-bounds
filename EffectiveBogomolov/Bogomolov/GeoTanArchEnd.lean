import Bogomolov.GeoTanEndRing

/-! The analytic representation at an embedding is a ring
homomorphism. Its matrix in a real metric frame is multiplicative
even if the chosen frame is not complex-linear. -/
namespace Bogomolov
open Set Filter Module
noncomputable section
variable {I A F Y : Type*} [Field F] [AddCommGroup A] [Fintype I]
    [DecidableEq I] {P : A → I → F} {l : Ultrafilter Y} {σ : F →+* ℂ}
    (B : GeoExtension σ l) (D : PolarizedModel P)
    [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F]

def GeoExtension.complexEnd (u : geoEndRing D) :=
  geoRepEnd (B.polarized D) (B.endomorphism D.toKummerPresentation (geoAlgEnd D u))

theorem GeoExtension.complexEnd_unique (u : geoEndRing D)
    (L : Module.End ℂ (geoLie (B.polarized D).toKummerPresentation))
    (h : ∀ z, (geoExp (B.polarized D) (L z)).val =
      Germ.map u.val (geoExp (B.polarized D) z).val) : B.complexEnd D u = L := by
  apply geoExpLift_eq
  intro z
  apply Subtype.ext
  rw [h,← geoAlgEnd_eq D u]
  rfl

theorem GeoExtension.complexEnd_spec (u : geoEndRing D)
    (z : geoLie (B.polarized D).toKummerPresentation) :
    (geoExp (B.polarized D) (B.complexEnd D u z)).val =
      Germ.map u.val (geoExp (B.polarized D) z).val := by
  rw [GeoExtension.complexEnd,geoRepEnd_spec,← geoAlgEnd_eq D u]
  rfl

def GeoExtension.archEnd :
    geoEndRing D →+* Module.End ℂ (geoLie (B.polarized D).toKummerPresentation) where
  toFun := B.complexEnd D
  map_one' := by
    apply B.complexEnd_unique
    intro z
    rw [one_apply_eq_self]
    generalize (geoExp (B.polarized D) z).val = x
    induction x using Germ.inductionOn
    rfl
  map_zero' := by
    apply B.complexEnd_unique
    intro z
    rw [LinearMap.zero_apply,map_zero]
    generalize (geoExp (B.polarized D) z).val = x
    induction x using Germ.inductionOn
    rfl
  map_add' u v := by
    apply B.complexEnd_unique
    intro z
    rw [LinearMap.add_apply,map_add,AddSubgroup.coe_add,B.complexEnd_spec,B.complexEnd_spec]
    generalize (geoExp (B.polarized D) z).val = x
    induction x using Germ.inductionOn
    rfl
  map_mul' u v := by
    apply B.complexEnd_unique
    intro z
    rw [mul_apply_eq_comp,B.complexEnd_spec,B.complexEnd_spec]
    generalize (geoExp (B.polarized D) z).val = x
    induction x using Germ.inductionOn
    rfl

theorem GeoExtension.archEnd_apply (u : geoEndRing D) :
    B.archEnd D u =
      geoRepEnd (B.polarized D) (B.endomorphism D.toKummerPresentation (geoAlgEnd D u)) := rfl

theorem GeoExtension.archEnd_injective : Function.Injective (B.archEnd D) := by
  intro u v h
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z,hz⟩ := geoExp_surjective (B.polarized D) (B.embed D.toKummerPresentation x)
  have hu := B.complexEnd_spec D u z
  rw [show B.complexEnd D u = B.complexEnd D v from h,B.complexEnd_spec,hz] at hu
  exact Germ.const_inj.mp hu.symm

theorem GeoExtension.archEnd_image
    (L : Module.End ℂ (geoLie (B.polarized D).toKummerPresentation))
    (hL : ∀ z ∈ (geoExp (B.polarized D)).ker, L z ∈ (geoExp (B.polarized D)).ker) :
    ∃ u : geoEndRing D, B.archEnd D u = L := by
  obtain ⟨v,hv⟩ := B.periodic_end D L hL
  refine ⟨geoToEndRing D v,?_⟩
  rw [B.archEnd_apply,geoAlgEnd_toEndRing]
  apply geoExpLift_eq
  intro z
  exact (hv z).symm

end
end Bogomolov