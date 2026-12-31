import Bogomolov.GeoTanAnalyticRep

/-! The ring of endomorphisms on the original algebraically closed
number field. A complex embedding is used only to prove closure of
algebraic graphs under ring operations, never in the membership test. -/
namespace Bogomolov
open Set Filter Module
noncomputable section
variable {I A F Y : Type*} [Field F] [AddCommGroup A] [Fintype I]
    [DecidableEq I] {P : A → I → F} {l : Ultrafilter Y} {σ : F →+* ℂ}
    (B : GeoExtension σ l) (D : PolarizedModel P)

def GeoEndomorphism (P : A → I → F) (v : AddMonoid.End A) : Prop :=
  ∃ u : GeoAlgebraicEnd P, u.toAddMonoidHom = v

theorem GeoExtension.end_iff (v : AddMonoid.End A) :
    GeoEndomorphism P v ↔
      ∃ (w : AddMonoid.End (B.points D.toKummerPresentation))
        (L : Module.End ℂ (geoLie (B.kummer D.toKummerPresentation))),
        (∀ z, w (geoExp (B.polarized D) z) = geoExp (B.polarized D) (L z)) ∧
        (∀ x, B.embed D.toKummerPresentation (v x) = w (B.embed D.toKummerPresentation x)) := by
  constructor
  · rintro ⟨u,rfl⟩
    let U := B.endomorphism D.toKummerPresentation u
    exact ⟨U.toAddMonoidHom,geoRepEnd (B.polarized D) U,
      fun z => (geoRepEnd_spec (B.polarized D) U z).symm,fun _ => rfl⟩
  · rintro ⟨w,L,hL,hw⟩
    obtain ⟨u,hu⟩ := B.holomorphic_end D w (geo_linear_holomorphic (B.polarized D) (L := L) hL)
    refine ⟨u,AddMonoidHom.ext fun x => B.embed_injective D.toKummerPresentation ?_⟩
    rw [← B.extendEnd_embed,hu]
    exact (hw x).symm

def GeoExtension.ringOfEnds : Subring (AddMonoid.End A) where
  carrier := {v | GeoEndomorphism P v}
  zero_mem' := (B.end_iff D 0).mpr ⟨0,0,fun _ => (map_zero _).symm,fun _ => map_zero _⟩
  one_mem' := (B.end_iff D 1).mpr ⟨1,1,fun _ => rfl,fun _ => rfl⟩
  add_mem' {u v} hu hv := by
    obtain ⟨w,L,hL,hw⟩ := (B.end_iff D u).mp hu
    obtain ⟨z,K,hK,hz⟩ := (B.end_iff D v).mp hv
    refine (B.end_iff D (u+v)).mpr ⟨w+z,L+K,fun x => ?_,fun x => ?_⟩
    · exact (congrArg₂ (· + ·) (hL x) (hK x)).trans (map_add _ _ _).symm
    · exact (map_add _ _ _).trans (congrArg₂ (· + ·) (hw x) (hz x))
  neg_mem' {u} hu := by
    obtain ⟨w,L,hL,hw⟩ := (B.end_iff D u).mp hu
    refine (B.end_iff D (-u)).mpr ⟨-w,-L,fun x => ?_,fun x => ?_⟩
    · exact (congrArg Neg.neg (hL x)).trans (map_neg _ _).symm
    · exact (map_neg _ _).trans (congrArg Neg.neg (hw x))
  mul_mem' {u v} hu hv := by
    obtain ⟨w,L,hL,hw⟩ := (B.end_iff D u).mp hu
    obtain ⟨z,K,hK,hz⟩ := (B.end_iff D v).mp hv
    refine (B.end_iff D (u*v)).mpr ⟨w*z,L*K,fun x => ?_,fun x => ?_⟩
    · exact (congrArg w (hK x)).trans (hL _)
    · exact (hw (v x)).trans (congrArg w (hz x))

variable [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F]

def geoEndRing : Subring (AddMonoid.End A) :=
  (geoExtension (IsAlgClosed.lift : F →ₐ[ℚ] ℂ).toRingHom).ringOfEnds D

def geoAlgEnd (u : geoEndRing D) : GeoAlgebraicEnd P :=
  (show GeoEndomorphism P u.val from u.prop).choose

theorem geoAlgEnd_eq (u : geoEndRing D) : (geoAlgEnd D u).toAddMonoidHom = u.val :=
  (show GeoEndomorphism P u.val from u.prop).choose_spec

def geoToEndRing (u : GeoAlgebraicEnd P) : geoEndRing D := ⟨u.toAddMonoidHom,u,rfl⟩

theorem geoAlgEnd_toEndRing (u : GeoAlgebraicEnd P) : geoAlgEnd D (geoToEndRing D u) = u := by
  have h : (geoAlgEnd D (geoToEndRing D u)).toAddMonoidHom = u.toAddMonoidHom :=
    geoAlgEnd_eq D _
  generalize geoAlgEnd D (geoToEndRing D u) = v at *
  cases u
  cases v
  congr

end
end Bogomolov