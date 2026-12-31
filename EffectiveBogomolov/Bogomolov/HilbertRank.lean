import Bogomolov.HilbertHeight
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Identification of the rank of the tensors in the determinant estimate
with the previously constructed Hilbert function. -/
namespace Bogomolov
open Module MvPolynomial Set Matrix
noncomputable section

variable {I J F A : Type*} [Field F] [Fintype I]

theorem minors_nonzero [Fintype J] [DecidableEq J] {v : J → I → F}
    (h : LinearIndependent F v) : minors v ≠ 0 := by
  classical
  let M : Matrix I J F := Matrix.of fun i j => v j i
  let W := Submodule.span F (range M.row)
  have he : Fintype.card J = finrank F W := by
    have hc : LinearIndependent F M.col := h
    rw [show finrank F W = M.rank from M.finrank_span_range_row,
      ← M.finrank_span_range_col]
    exact (finrank_eq_card_basis (Basis.span hc)).symm
  obtain ⟨b,hb⟩ := basis_from_span W M.row rfl
  choose u hu using hb
  let e := Fintype.equivFinOfCardEq he
  let N : Matrix J J F := Matrix.of fun i j => v j (u (e i))
  have hN : LinearIndependent F N.row := by
    have hh := (b.linearIndependent.comp e e.injective).map' W.subtype
      (LinearMap.ker_eq_bot.mpr W.subtype_injective)
    have hrow : N.row = W.subtype ∘ (b ∘ e) := by
      funext i
      exact (hu (e i)).symm
    rwa [hrow]
  have hu' := (Matrix.isUnit_iff_isUnit_det N).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hN)
  exact Function.ne_iff.mpr ⟨u ∘ e,hu'.ne_zero⟩

theorem grass_coords_ne (W : Submodule F (I → F)) :
    minors (fun j => (finBasis F W j).val) ≠ 0 :=
  minors_nonzero ((finBasis F W).linearIndependent.map' W.subtype
    (LinearMap.ker_eq_bot.mpr W.subtype_injective))

def restrictForms (P : A → I → F) (S : Set A) (n : ℕ) :
    homogeneousSubmodule I F n →ₗ[F] S → F :=
  LinearMap.pi fun x => ((aeval (P x)).toLinearMap).comp (homogeneousSubmodule I F n).subtype

def restrictTensors (P : A → I → F) (S : Set A) (n : ℕ) :
    Module.Dual F ((Fin n → I) → F) →ₗ[F] S → F :=
  LinearMap.pi fun x => (Module.Dual.eval F _) (veronese n (P x))

omit [Fintype I] in
theorem restrictForms_apply (P : A → I → F) (S : Set A) (n : ℕ)
    (p : homogeneousSubmodule I F n) (x : S) :
    restrictForms P S n p x = eval (P x) p.val := by
  change aeval (P x) p.val = _
  rw [aeval_eq_eval]

theorem restrict_range (P : A → I → F) (S : Set A) (n : ℕ) :
    LinearMap.range (restrictForms P S n) = LinearMap.range (restrictTensors P S n) := by
  ext y
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨C,hC⟩ := homogeneous_tensor (show p.val.IsHomogeneous n from p.property)
    let L : Module.Dual F ((Fin n → I) → F) :=
      ∑ u, C u • LinearMap.proj u
    refine ⟨L,?_⟩
    funext x
    rw [restrictForms_apply,hC]
    change (Module.Dual.eval F _ (veronese n (P x))) L = _
    unfold L
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => rfl
  · rintro ⟨L,rfl⟩
    obtain ⟨p,hp,he⟩ := dual_veronese n L
    refine ⟨⟨p,hp⟩,?_⟩
    funext x
    rw [restrictForms_apply]
    exact he _

omit [Fintype I] in
theorem restrict_ker (P : A → I → F) (S : Set A) (n : ℕ) :
    (LinearMap.ker (restrictForms P S n)).map (homogeneousSubmodule I F n).subtype =
      piece (locusIdeal P S) n := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    refine ⟨q.prop,Ideal.subset_span ⟨⟨n,q.prop⟩,fun x => ?_⟩⟩
    have h := congrFun (LinearMap.mem_ker.mp hq) x
    rw [restrictForms_apply] at h
    exact h
  · intro h
    refine ⟨⟨p,h.1⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
    funext x
    rw [restrictForms_apply]
    exact locus_eval P h.2 x.prop

omit [Fintype I] in
theorem tensor_ker (P : A → I → F) (S : Set A) (n : ℕ) :
    LinearMap.ker (restrictTensors P S n) =
      (evaluationSpace (fun x : S => P x) n).dualAnnihilator := by
  ext L
  rw [LinearMap.mem_ker,Submodule.mem_dualAnnihilator]
  constructor
  · intro h
    have he : evaluationSpace (fun x : S => P x) n ≤ LinearMap.ker L := by
      rw [evaluationSpace,Submodule.span_le]
      rintro _ ⟨x,rfl⟩
      exact LinearMap.mem_ker.mpr (congrFun h x)
    exact fun _ hy => LinearMap.mem_ker.mp (he hy)
  · intro h
    funext x
    exact h _ (Submodule.subset_span (Set.mem_range_self x))

theorem hilbert_rank (P : A → I → F) (S : Set A) (n : ℕ) :
    hilbert (locusIdeal P S) n =
      (finrank F (evaluationSpace (fun x : S => P x) n) : ℤ) := by
  have : Module.Finite F (homogeneousSubmodule I F n) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg ..)
  have ha := (restrictForms P S n).finrank_range_add_finrank_ker
  rw [restrict_range] at ha
  have hb := (restrictTensors P S n).finrank_range_add_finrank_ker
  rw [tensor_ker,Subspace.dual_finrank_eq] at hb
  have hc := Subspace.finrank_add_finrank_dualAnnihilator_eq
    (evaluationSpace (fun x : S => P x) n)
  rw [hilbert,← restrict_ker,Submodule.finrank_map_subtype_eq]
  omega
end
end Bogomolov
