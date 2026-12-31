import Bogomolov.ArithBiDegree

/-! Exact sequence of a homogeneous cut for the bidegree grading. -/
namespace Bogomolov
open MvPolynomial Module
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {F I J : Type*} [Field F] {p : MvPolynomial (I ⊕ J) F}
    {U : Ideal (MvPolynomial (I ⊕ J) F)} {d : ℕ × ℕ}

abbrev BiHomogeneous (U : Ideal (MvPolynomial (I ⊕ J) F)) :=
  U.IsHomogeneous (biPiece I J F)

def biKernel (U : Ideal (MvPolynomial (I ⊕ J) F)) (k : ℕ × ℕ) :=
  biPiece I J F k ⊓ U.restrictScalars F

def biHilbert (U : Ideal (MvPolynomial (I ⊕ J) F)) (k : ℕ × ℕ) : ℤ :=
  (finrank F (biPiece I J F k):ℤ) - finrank F (biKernel U k)

theorem bi_component_mul (a : MvPolynomial (I ⊕ J) F) (hp : p ∈ biPiece I J F d)
    (k : ℕ × ℕ) :
    weightedHomogeneousComponent (biWeight I J) (k+d) (a*p) =
      weightedHomogeneousComponent (biWeight I J) k a * p := by
  rw [← weightedDecomposition.decompose'_apply,← weightedDecomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_add_of_right_mem (biPiece I J F)
    (i := k) (j := d) (a := a) (b := p) hp

theorem bi_colon (hu : BiHomogeneous U) (hp : p ∈ biPiece I J F d) :
    BiHomogeneous (U.colon {p}) := by
  intro k a ha
  rw [Submodule.mem_colon_singleton] at ha ⊢
  have h := hu (k+d) (show a*p ∈ U from ha)
  rw [DirectSum.coe_decompose_mul_add_of_right_mem (biPiece I J F)
    (i := k) (j := d) (a := a) (b := p) hp] at h
  exact h

theorem bi_kernel_cut (hu : BiHomogeneous U) (hp : p ∈ biPiece I J F d) (k : ℕ × ℕ) :
    biKernel (U ⊔ Ideal.span {p}) (k+d) =
      biKernel U (k+d) ⊔ (biPiece I J F k).map (LinearMap.mulRight F p) := by
  apply le_antisymm
  · intro a ha
    obtain ⟨b,hb,c,hc,he⟩ := Submodule.mem_sup.mp
      (show a ∈ U ⊔ Ideal.span {p} from ha.2)
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hc
    rw [mul_comm p] at he
    have h' := congrArg (weightedHomogeneousComponent (biWeight I J) (k+d)) he
    have hw : a.IsWeightedHomogeneous (biWeight I J) (k+d) := ha.1
    rw [map_add,bi_component_mul q hp,hw.weightedHomogeneousComponent_same] at h'
    exact Submodule.mem_sup.mpr ⟨_,⟨weightedHomogeneousComponent_mem _ _ _,
      weightedHomogeneousComponent_mem_of_mem F _ hu hb _⟩, _,
      ⟨_,weightedHomogeneousComponent_mem _ _ _,rfl⟩,h'⟩
  · apply sup_le
    · exact fun _ h => ⟨h.1,(le_sup_left : U ≤ U ⊔ Ideal.span {p}) h.2⟩
    · rintro _ ⟨b,hb,rfl⟩
      exact ⟨weightedHomogeneousSubmodule_mul _ _ _ (Submodule.mul_mem_mul hb hp),
        (le_sup_right : Ideal.span {p} ≤ U ⊔ Ideal.span {p})
          (Ideal.mem_span_singleton.mpr (dvd_mul_left p b))⟩

theorem bi_kernel_inter (U : Ideal (MvPolynomial (I ⊕ J) F))
    (hp : p ∈ biPiece I J F d) (k : ℕ × ℕ) :
    biKernel U (k+d) ⊓ (biPiece I J F k).map (LinearMap.mulRight F p) =
      (biKernel (U.colon {p}) k).map (LinearMap.mulRight F p) := by
  ext a
  constructor
  · rintro ⟨ha,b,hb,rfl⟩
    exact ⟨b,⟨hb,Submodule.mem_colon_singleton.mpr ha.2⟩,rfl⟩
  · rintro ⟨b,hb,rfl⟩
    exact ⟨⟨weightedHomogeneousSubmodule_mul _ _ _ (Submodule.mul_mem_mul hb.1 hp),
      Submodule.mem_colon_singleton.mp hb.2⟩,b,hb.1,rfl⟩

variable [Finite I] [Finite J]

theorem bi_hilbert_cut (hu : BiHomogeneous U) (hp : p ∈ biPiece I J F d)
    (hn : p ≠ 0) (k : ℕ × ℕ) :
    biHilbert U (k+d) =
      biHilbert (U.colon {p}) k + biHilbert (U ⊔ Ideal.span {p}) (k+d) := by
  have := biPiece_finite I J F k
  have := biPiece_finite I J F (k+d)
  have : Module.Finite F (biKernel U (k+d)) :=
    Submodule.finiteDimensional_of_le (show biKernel U (k+d) ≤ biPiece I J F (k+d)
      from inf_le_left)
  have e (S : Submodule F (MvPolynomial (I ⊕ J) F)) :
      finrank F (S.map (LinearMap.mulRight F p)) = finrank F S := by
    have h : Function.Injective ((LinearMap.mulRight F p).comp S.subtype) :=
      fun _ _ he => Subtype.ext (mul_right_cancel₀ hn he)
    rw [← LinearMap.finrank_range_of_inj h,LinearMap.range_comp,Submodule.range_subtype]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (biKernel U (k+d))
    ((biPiece I J F k).map (LinearMap.mulRight F p))
  rw [← bi_kernel_cut hu hp,bi_kernel_inter U hp,e,e] at h
  unfold biHilbert
  omega

end
end Bogomolov
