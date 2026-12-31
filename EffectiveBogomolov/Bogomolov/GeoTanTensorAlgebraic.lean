import Bogomolov.GeoTanTensorClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Perfect

/-! The tensor-square criterion for algebraic scalar extensions in
characteristic zero. Any individual tensor involves just one finite
simple extension. Its defining polynomial stays irreducible. -/
namespace Bogomolov
open Set Module TensorProduct Polynomial
noncomputable section
variable {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M]
    [CharZero K] [Algebra.IsAlgebraic K M]

theorem geo_primitive_finite (K : Type*) [Field K] [CharZero K] [Algebra K M]
    [Algebra.IsAlgebraic K M] {s : Set M} (hs : s.Finite) :
    ∃ a : M, ∀ x ∈ s, ∃ p : K[X], aeval a p = x := by
  let E := IntermediateField.adjoin K s
  have _ := hs.to_subtype
  have _ : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
    fun _ _ => (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
  obtain ⟨a,ha⟩ := Field.exists_primitive_element K E
  refine ⟨a.val,fun x hx => ?_⟩
  let z : E := ⟨x,IntermediateField.subset_adjoin K s hx⟩
  have h : z ∈ (IntermediateField.adjoin K ({a} : Set E)).toSubalgebra := by rw [ha]; trivial
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic _),Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨p,hp⟩ := h
  refine ⟨p,?_⟩
  change aeval (E.val a) p = E.val z
  change aeval a p = z at hp
  rw [aeval_algHom_apply,hp]

theorem geo_tensor_primitive (z : L ⊗[K] M) :
    ∃ (a : M) (p : L[X]),
      aeval (Algebra.TensorProduct.includeRight (A := L) (R := K) a) p = z := by
  let b := Module.Free.chooseBasis K L
  obtain ⟨u,rfl⟩ := TensorProduct.eq_repr_basis_left b z
  obtain ⟨a,ha⟩ := geo_primitive_finite K (u.support.finite_toSet.image u)
  let j : M →ₐ[K] L ⊗[K] M := Algebra.TensorProduct.includeRight
  refine ⟨a,?_⟩
  suffices (u.sum fun i x => b i ⊗ₜ[K] x) ∈ (aeval (R := L) (j a)).range from this
  apply Subalgebra.sum_mem
  intro i hi
  obtain ⟨p,hp⟩ := ha (u i) (mem_image_of_mem _ hi)
  refine ⟨C (b i) * p.map (algebraMap K L),?_⟩
  change aeval (j a) (C (b i) * p.map (algebraMap K L)) = _
  rw [map_mul,aeval_C,aeval_map_algebraMap,aeval_algHom_apply,hp,
    Algebra.TensorProduct.algebraMap_apply]
  change (b i ⊗ₜ[K] (1:M)) * ((1:L) ⊗ₜ[K] u i) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

variable [IsDomain (L ⊗[K] L)]

theorem geo_tensor_unit {z : L ⊗[K] M} (hz : z ≠ 0) : IsUnit z := by
  obtain ⟨a,p,rfl⟩ := geo_tensor_primitive z
  let j : M →ₐ[K] L ⊗[K] M := Algebra.TensorProduct.includeRight
  let q := (minpoly K a).map (algebraMap K L)
  have ha := (Algebra.IsAlgebraic.isAlgebraic (R := K) a).isIntegral
  have hi : Irreducible q :=
    geo_tensor_irreducible (minpoly.monic ha) (minpoly.irreducible ha)
  have hq : aeval (j a) q = 0 := by
    rw [show q = _ from rfl,aeval_map_algebraMap,aeval_algHom_apply,minpoly.aeval,map_zero]
  have hc : IsCoprime q p := hi.coprime_iff_not_dvd.mpr fun h => hz
    (by obtain ⟨u,rfl⟩ := h; rw [map_mul,hq,zero_mul])
  have he := hc.map (aeval (j a)).toRingHom
  rw [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,hq,isCoprime_zero_left] at he
  exact he

theorem geo_tensor_domain_algebraic (K L M : Type*) [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [CharZero K] [Algebra.IsAlgebraic K M]
    [IsDomain (L ⊗[K] L)] : IsDomain (L ⊗[K] M) := by
  have _ : NoZeroDivisors (L ⊗[K] M) := by
    constructor
    intro x y h
    exact or_iff_not_imp_left.mpr fun hx =>
      (geo_tensor_unit hx).mul_left_cancel (h.trans (mul_zero _).symm)
  exact NoZeroDivisors.to_isDomain _

end
end Bogomolov