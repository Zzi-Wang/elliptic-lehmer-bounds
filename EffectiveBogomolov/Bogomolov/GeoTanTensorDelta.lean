import Bogomolov.GeoTanAbsoluteDomain
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! A transcendental coordinate separates the two points of a
generic fibre. Its difference in the tensor square is a non-zero
divisor, without any prior assumption on geometric irreducibility. -/
namespace Bogomolov
open Set Module TensorProduct
noncomputable section
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

def geoTensorDelta (K : Type*) [Field K] [Algebra K A] (a : A) : A ⊗[K] A :=
  a ⊗ₜ[K] (1:A) - (1:A) ⊗ₜ[K] a

theorem geoTensorDelta_mul {ι : Type*} (b : Basis ι K A) (a : A) (u : ι →₀ A)
    (h : geoTensorDelta K a * (u.sum fun i x => x ⊗ₜ[K] b i) = 0)
    (i : ι) (hi : i ∈ u.support) :
    a * u i = ∑ j ∈ u.support, (b.repr (a * b j) i) • u j := by
  classical
  let f := (TensorProduct.rid K A).toLinearMap.comp ((b.coord i).lTensor A)
  have he (x y : A) : f (x ⊗ₜ[K] y) = (b.repr y i) • x := by
    rw [show f = _ from rfl,LinearMap.comp_apply,LinearMap.lTensor_tmul,
      LinearEquiv.coe_toLinearMap,TensorProduct.rid_tmul,Basis.coord_apply]
  rw [geoTensorDelta,sub_mul,sub_eq_zero,Finsupp.sum,Finset.mul_sum,Finset.mul_sum] at h
  have hh := congrArg f h
  simp only [map_sum,Algebra.TensorProduct.tmul_mul_tmul,one_mul,he] at hh
  refine Eq.trans ?_ hh
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp
  · intro j _ hj
    simp [Basis.repr_self,hj.symm]

variable [IsDomain A]

theorem geoTensorDelta_regular {a : A} (ha : Transcendental K a) :
    geoTensorDelta K a ∈ nonZeroDivisors (A ⊗[K] A) := by
  classical
  suffices ∀ z, geoTensorDelta K a * z = 0 → z = 0 from
    mem_nonZeroDivisors_iff.mpr ⟨this,fun z h => this z ((mul_comm ..).trans h)⟩
  intro z hz
  by_contra hn
  let b := Module.Free.chooseBasis K A
  obtain ⟨u,rfl⟩ := TensorProduct.eq_repr_basis_right b z
  let V := Submodule.span K (u '' (u.support : Set _))
  have hV (i) (hi : i ∈ u.support) : u i ∈ V :=
    Submodule.subset_span (mem_image_of_mem _ hi)
  have hne : V ≠ ⊥ := by
    intro h
    apply hn
    apply Finset.sum_eq_zero
    intro i hi
    have hz' : u i = 0 := show u i ∈ (⊥ : Submodule K A) from h ▸ hV i hi
    simp only [hz',zero_tmul]
  have hfg : V.FG := Submodule.fg_span (u.support.finite_toSet.image _)
  have hs : V ≤ V.comap (LinearMap.mulLeft K a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change a * u i ∈ V
    rw [geoTensorDelta_mul b a u hz i hi]
    exact V.sum_mem fun j hj => V.smul_mem _ (hV _ hj)
  exact ha (isIntegral_of_smul_mem_submodule V hne hfg a fun x hx => hs hx).isAlgebraic

end
end Bogomolov