import Bogomolov.ProjectiveIdeal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Basic

/-! Graded exact sequence for a hypersurface cut in a polynomial ring. -/
namespace Bogomolov
open MvPolynomial Module
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {F I : Type*} [Field F] {U : Ideal (MvPolynomial I F)}
    {f : MvPolynomial I F} {d : ℕ}

def piece (U : Ideal (MvPolynomial I F)) (n : ℕ) : Submodule F (MvPolynomial I F) :=
  homogeneousSubmodule I F n ⊓ U.restrictScalars F

def hilbert (U : Ideal (MvPolynomial I F)) (n : ℕ) : ℤ :=
  (finrank F (homogeneousSubmodule I F n) : ℤ) - finrank F (piece U n)

theorem homogeneousComponent_mul_right (a : MvPolynomial I F) (hf : f.IsHomogeneous d) (n : ℕ) :
    homogeneousComponent (n+d) (a*f) = homogeneousComponent n a * f := by
  rw [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_add_of_right_mem (homogeneousSubmodule I F)
    (i := n) (j := d) (a := a) (b := f) hf

theorem homogeneous_colon (hU : U.IsHomogeneous (homogeneousSubmodule I F))
    (hf : f.IsHomogeneous d) :
    (U.colon {f}).IsHomogeneous (homogeneousSubmodule I F) := by
  intro n a ha
  rw [Submodule.mem_colon_singleton] at ha ⊢
  have h := hU (n+d) (show a*f ∈ U from ha)
  rw [DirectSum.coe_decompose_mul_add_of_right_mem (homogeneousSubmodule I F)
    (i := n) (j := d) (a := a) (b := f) hf] at h
  exact h

theorem piece_cut (hU : U.IsHomogeneous (homogeneousSubmodule I F)) (hf : f.IsHomogeneous d)
    (n : ℕ) :
    piece (U ⊔ Ideal.span {f}) (n+d) =
      piece U (n+d) ⊔ (homogeneousSubmodule I F n).map (LinearMap.mulRight F f) := by
  apply le_antisymm
  · intro a ha
    have ha' : a.IsHomogeneous (n+d) := ha.1
    obtain ⟨b,hb,c,hc,he⟩ := Submodule.mem_sup.mp
      (show a ∈ U ⊔ Ideal.span {f} from ha.2)
    obtain ⟨p,rfl⟩ := Ideal.mem_span_singleton.mp hc
    rw [mul_comm f] at he
    have ht := congrArg (homogeneousComponent (n+d)) he
    rw [map_add, homogeneousComponent_mul_right p hf, homogeneousComponent_eq_self ha'] at ht
    refine Submodule.mem_sup.mpr ⟨_,⟨homogeneousComponent_mem _ _,
      homogeneousComponent_mem_of_mem hU hb _⟩, _, ⟨_,homogeneousComponent_mem n p,rfl⟩, ht⟩
  · apply sup_le
    · exact fun _ h => ⟨h.1, (le_sup_left : U ≤ U ⊔ Ideal.span {f}) h.2⟩
    · rintro a ⟨b,hb,rfl⟩
      exact ⟨(show b.IsHomogeneous n from hb).mul hf, (le_sup_right :
        Ideal.span {f} ≤ U ⊔ Ideal.span {f}) (Ideal.mem_span_singleton.mpr (dvd_mul_left f b))⟩

theorem piece_inter (U : Ideal (MvPolynomial I F)) (hf : f.IsHomogeneous d) (n : ℕ) :
    piece U (n+d) ⊓ (homogeneousSubmodule I F n).map (LinearMap.mulRight F f) =
      (piece (U.colon {f}) n).map (LinearMap.mulRight F f) := by
  ext a
  constructor
  · rintro ⟨ha,b,hb,rfl⟩
    exact ⟨b,⟨hb,Submodule.mem_colon_singleton.mpr ha.2⟩,rfl⟩
  · rintro ⟨b,hb,rfl⟩
    exact ⟨⟨(show b.IsHomogeneous n from hb.1).mul hf,
      Submodule.mem_colon_singleton.mp hb.2⟩,b,hb.1,rfl⟩

private theorem rank_mul (S : Submodule F (MvPolynomial I F)) (hf : f ≠ 0) :
    finrank F (S.map (LinearMap.mulRight F f)) = finrank F S := by
  have hinj : Function.Injective ((LinearMap.mulRight F f).comp S.subtype) :=
    fun a b h => Subtype.ext (mul_right_cancel₀ hf h)
  have he : S.map (LinearMap.mulRight F f) =
      LinearMap.range ((LinearMap.mulRight F f).comp S.subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [he]
  exact LinearMap.finrank_range_of_inj hinj

variable [Finite I]

private theorem finite_piece (U : Ideal (MvPolynomial I F)) (n : ℕ) :
    Module.Finite F (piece U n) := by
  have : Module.Finite F (homogeneousSubmodule I F n) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg ..)
  exact Module.Finite.of_injective (Submodule.inclusion
    (show piece U n ≤ homogeneousSubmodule I F n from inf_le_left))
    (Submodule.inclusion_injective _)

theorem hilbert_cut (hU : U.IsHomogeneous (homogeneousSubmodule I F))
    (hf : f.IsHomogeneous d) (hn : f ≠ 0) (n : ℕ) :
    hilbert U (n+d) = hilbert (U.colon {f}) n + hilbert (U ⊔ Ideal.span {f}) (n+d) := by
  have : Module.Finite F (homogeneousSubmodule I F n) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg ..)
  have := finite_piece U (n+d)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (piece U (n+d))
    ((homogeneousSubmodule I F n).map (LinearMap.mulRight F f))
  rw [← piece_cut hU hf, piece_inter U hf, rank_mul _ hn, rank_mul _ hn] at h
  unfold hilbert
  omega

theorem hilbert_antitone {V : Ideal (MvPolynomial I F)} (h : U ≤ V) (n : ℕ) :
    hilbert V n ≤ hilbert U n := by
  have := finite_piece V n
  have hr := Submodule.finrank_mono (show piece U n ≤ piece V n from
    fun _ ha => ⟨ha.1,h ha.2⟩)
  unfold hilbert
  omega

theorem hilbert_pos_of_form (ha : f.IsHomogeneous d) (h : f ∉ U) : 0 < hilbert U d := by
  have : Module.Finite F (homogeneousSubmodule I F d) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg ..)
  have le : piece U d ≤ homogeneousSubmodule I F d := inf_le_left
  have ht : finrank F (piece U d) < finrank F (homogeneousSubmodule I F d) := by
    refine lt_of_le_of_ne (Submodule.finrank_mono le) fun he => h ?_
    have hf : f ∈ piece U d := (Submodule.eq_of_le_of_finrank_eq le he).symm ▸
      (show f ∈ homogeneousSubmodule I F d from ha)
    exact hf.2
  unfold hilbert
  omega

end
end Bogomolov
