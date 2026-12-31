import Bogomolov.ArithBiRank

/-! Saturating a bihomogeneous ideal by the positive bidegrees
does not change the eventual Hilbert function. -/
namespace Bogomolov
open Filter MvPolynomial Set Module
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {I J F : Type*} [Field F] {U V : Ideal (MvPolynomial (I ⊕ J) F)}

def BiSaturation (U V : Ideal (MvPolynomial (I ⊕ J) F)) : Prop :=
  U ≤ V ∧ ∀ p ∈ V, ∀ k, p ∈ biPiece I J F k →
    ∃ g, ∀ q ∈ biPiece I J F g, q * p ∈ U

theorem biPiece_mul (I J F : Type*) [Field F] (a b : Grid) :
    biPiece I J F (a+b) = biPiece I J F a * biPiece I J F b := by
  rw [biPiece_eq,biStage_add,biPiece_eq,biPiece_eq]

theorem biSaturation_step (hu : BiHomogeneous U)
    {p : MvPolynomial (I ⊕ J) F} {d g : Grid} (hp : p ∈ biPiece I J F d)
    (h : ∀ q ∈ biPiece I J F g, q * p ∈ U) :
    ∀ᶠ k in atTop, biKernel U k = biKernel (U ⊔ Ideal.span {p}) k := by
  filter_upwards [eventually_ge_atTop (g+d)] with k hk
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hk.1
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hk.2
  have he : k = ((i,j)+g)+d := by
    ext
    · simp only [Prod.fst_add] at hi ⊢;omega
    · simp only [Prod.snd_add] at hj ⊢;omega
  rw [he,bi_kernel_cut hu hp,eq_comm,sup_eq_left]
  rintro _ ⟨q,hq,rfl⟩
  refine ⟨weightedHomogeneousSubmodule_mul _ _ _ (Submodule.mul_mem_mul hq hp),?_⟩
  rw [biPiece_mul] at hq
  change q*p ∈ U
  refine Submodule.mul_induction_on (C := fun q => q*p ∈ U) hq ?_ ?_
  · intro a _ b hb
    rw [mul_assoc]
    exact U.mul_mem_left a (h _ hb)
  · intro a b ha hb;rw [add_mul];exact U.add_mem ha hb

variable [Finite I] [Finite J]

theorem BiSaturation.pieces (h : BiSaturation U V) (hu : BiHomogeneous U)
    (hv : BiHomogeneous V) :
    ∀ᶠ k in atTop, biKernel U k = biKernel V k := by
  have wf : WellFounded (fun U V : Ideal (MvPolynomial (I ⊕ J) F) => V < U) := wellFounded_gt
  induction U using wf.induction with
  | h U ih =>
    rcases h.1.eq_or_lt with he|hlt
    · exact Eventually.of_forall fun _ => by rw [he]
    obtain ⟨p,hp,hp'⟩ := Set.not_subset.mp hlt.not_ge
    change p ∈ V at hp
    change p ∉ U at hp'
    rw [mem_iff_weightedHomogeneousComponent_mem F _ hu p] at hp'
    obtain ⟨d,hd⟩ := not_forall.mp hp'
    let f := weightedHomogeneousComponent (biWeight I J) d p
    have hf : f ∈ biPiece I J F d := weightedHomogeneousComponent_mem ..
    have hfv : f ∈ V := weightedHomogeneousComponent_mem_of_mem F _ hv hp d
    have hfs : U < U ⊔ Ideal.span {f} :=
      lt_of_le_not_ge le_sup_left fun he => hd (he ((le_sup_right : Ideal.span {f} ≤
        U ⊔ Ideal.span {f}) (Ideal.subset_span (Set.mem_singleton _))))
    have h' : BiSaturation (U ⊔ Ideal.span {f}) V := by
      refine ⟨sup_le h.1 (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfv)),
        fun a ha k ha' => ?_⟩
      obtain ⟨g,hg⟩ := h.2 a ha k ha'
      exact ⟨g,fun q hq => (le_sup_left : U ≤ U ⊔ Ideal.span {f}) (hg q hq)⟩
    have hfh : BiHomogeneous (Ideal.span {f}) :=
      Ideal.homogeneous_span _ _ (by rintro _ rfl;exact ⟨d,hf⟩)
    obtain ⟨g,hg⟩ := h.2 f hfv d hf
    filter_upwards [biSaturation_step hu hf hg,ih _ hfs h' (hu.sup hfh)] with k hk hk'
    exact hk.trans hk'

theorem BiSaturation.hilbert (h : BiSaturation U V) (hu : BiHomogeneous U)
    (hv : BiHomogeneous V) :
    biHilbert U =ᶠ[atTop] biHilbert V := by
  filter_upwards [h.pieces hu hv] with k hk
  rw [biHilbert,biHilbert,hk]

end
end Bogomolov
