import Bogomolov.GeoTanExtension
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Nontrivial
import Mathlib.RingTheory.Localization.Finiteness

/-! A finite type integral algebra over an algebraically closed field
remains integral after tensoring with any integral algebra. Two
nonzero tensors can be specialized simultaneously without vanishing. -/
namespace Bogomolov
open Set Module TensorProduct
noncomputable section
variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

theorem geo_avoid_one (K : Type*) [Field K] [IsAlgClosed K] [Algebra K A]
    [Algebra.FiniteType K A] [IsDomain A] {a : A} (ha : a ≠ 0) :
    ∃ f : A →ₐ[K] K, f a ≠ 0 := by
  let S := Localization.Away a
  have hreg : Submonoid.powers a ≤ nonZeroDivisors A := by
    rintro _ ⟨n,rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ ha)
  have _ : Nontrivial S := (IsLocalization.injective S hreg).nontrivial
  have _ : Algebra.FiniteType K S :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K A)
      (inferInstance : Algebra.FiniteType A S)
  obtain ⟨φ⟩ := geo_specialization (F := K) S
  exact ⟨φ.comp (IsScalarTower.toAlgHom K A S),
    ((IsLocalization.Away.algebraMap_isUnit (S := S) a).map φ).ne_zero⟩

def geoTensorEval (φ : A →ₐ[K] K) : A ⊗[K] B →ₐ[K] B :=
  (Algebra.TensorProduct.lid K B).toAlgHom.comp
    (Algebra.TensorProduct.map φ (AlgHom.id K B))

theorem geoTensorEval_tmul (φ : A →ₐ[K] K) (x : A) (y : B) :
    geoTensorEval φ (x ⊗ₜ[K] y) = φ x • y := by
  rw [geoTensorEval,AlgHom.comp_apply,Algebra.TensorProduct.map_tmul]
  exact Algebra.TensorProduct.lid_tmul _ _

theorem geoTensorEval_nonzero {z : A ⊗[K] B} (hz : z ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ ∀ φ : A →ₐ[K] K, φ a ≠ 0 → geoTensorEval φ z ≠ 0 := by
  let b := Module.Free.chooseBasis K B
  obtain ⟨u,rfl⟩ := TensorProduct.eq_repr_basis_right b z
  have hn : u ≠ 0 := fun h => hz (by rw [h,Finsupp.sum_zero_index])
  obtain ⟨i,hi⟩ := DFunLike.ne_iff.mp hn
  refine ⟨u i,hi,fun φ h he => h ?_⟩
  unfold Finsupp.sum at he
  rw [map_sum] at he
  simp_rw [geoTensorEval_tmul] at he
  exact linearIndependent_iff'.mp b.linearIndependent _ (fun i => φ (u i)) he i
    (Finsupp.mem_support_iff.mpr hi)

theorem geo_tensor_algClosed (K A B : Type*) [Field K] [IsAlgClosed K]
    [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra K A] [Algebra K B] [Algebra.FiniteType K A] :
    IsDomain (A ⊗[K] B) := by
  have _ : NoZeroDivisors (A ⊗[K] B) := by
    constructor
    intro x y he
    by_contra! hn
    obtain ⟨a,ha,ha'⟩ := geoTensorEval_nonzero hn.1
    obtain ⟨b,hb,hb'⟩ := geoTensorEval_nonzero hn.2
    obtain ⟨φ,hφ⟩ := geo_avoid_one K (mul_ne_zero ha hb)
    rw [map_mul,mul_ne_zero_iff] at hφ
    exact mul_ne_zero (ha' φ hφ.1) (hb' φ hφ.2)
      ((map_mul _ _ _).symm.trans ((congrArg _ he).trans (map_zero _)))
  exact NoZeroDivisors.to_isDomain _

end
end Bogomolov