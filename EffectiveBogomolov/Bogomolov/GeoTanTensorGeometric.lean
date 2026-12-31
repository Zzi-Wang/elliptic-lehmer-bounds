import Bogomolov.GeoTanTensorAlgebraic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-! The tensor-square test at a generic point suffices for geometric
integrality of a finite type coordinate algebra in characteristic
zero. Only the fraction field needs the tensor-square hypothesis. -/
namespace Bogomolov
open Set Module TensorProduct
noncomputable section
variable {K A L : Type*} [Field K] [CommRing A] [Field L] [Algebra K A] [Algebra K L]

theorem geo_tensor_swap (K A B : Type*) [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [IsDomain (A ⊗[K] B)] : IsDomain (B ⊗[K] A) :=
  Function.Injective.isDomain _ (Algebra.TensorProduct.comm K B A).injective

theorem geo_tensor_subalgebra (i : A →ₐ[K] L) (hi : Function.Injective i)
    (M : Type*) [Field M] [Algebra K M] [IsDomain (L ⊗[K] M)] :
    IsDomain (M ⊗[K] A) := by
  have _ := geo_tensor_swap K L M
  let f : M ⊗[K] A →ₐ[K] M ⊗[K] L := Algebra.TensorProduct.map (AlgHom.id K M) i
  exact Function.Injective.isDomain f
    (TensorProduct.map_injective_of_flat_flat (LinearMap.id (R := K) (M := M))
      i.toLinearMap Function.injective_id hi)

theorem geo_tensor_geometric [CharZero K] [Algebra.FiniteType K A]
    [IsDomain (L ⊗[K] L)] (i : A →ₐ[K] L) (hi : Function.Injective i)
    (M : Type*) [Field M] [Algebra K M] [IsAlgClosed M] :
    IsDomain (M ⊗[K] A) := by
  let F := algebraicClosure K M
  have _ : IsAlgClosed F := IsAlgClosure.isAlgClosed K
  have _ := geo_tensor_domain_algebraic K L F
  have _ := geo_tensor_subalgebra i hi F
  have _ := geo_tensor_algClosed F (F ⊗[K] A) M
  have _ := geo_tensor_swap F (F ⊗[K] A) M
  let e := Algebra.TensorProduct.cancelBaseChange K F M M A
  exact Function.Injective.isDomain _ e.symm.injective

end
end Bogomolov