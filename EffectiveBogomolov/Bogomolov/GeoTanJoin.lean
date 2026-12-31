import Bogomolov.GeoTanPower

/-! Amalgamating two fields of germs over their common coordinate
ring. The argument passes through a maximal ideal of the tensor
product over the fraction field, then specializes to the base. -/
namespace Bogomolov
open Filter Set
open scoped TensorProduct
noncomputable section
universe u v w r

theorem geo_join_fields {R : Type r} [CommRing R] [IsDomain R]
    {K : Type u} {L : Type v} [Field K] [Field L]
    (j : R →+* K) (k : R →+* L) (hj : Function.Injective j) (hk : Function.Injective k) :
    ∃ (M : Type (max u v)) (_ : Field M) (a : K →+* M) (b : L →+* M),
      ∀ x, a (j x) = b (k x) := by
  let T := FractionRing R
  let α : T →+* K := IsFractionRing.lift hj
  let β : T →+* L := IsFractionRing.lift hk
  let _ := α.toAlgebra
  let _ := β.toAlgebra
  let S := K ⊗[T] L
  let i : K →ₐ[T] S := Algebra.TensorProduct.includeLeft
  let e : L →ₐ[T] S := Algebra.TensorProduct.includeRight
  obtain ⟨U,hu⟩ := Ideal.exists_maximal S
  let _ := Ideal.Quotient.field U
  let q := Ideal.Quotient.mk U
  refine ⟨S ⧸ U,_,q.comp i.toRingHom,q.comp e.toRingHom,fun x => ?_⟩
  have h₁ : algebraMap T K (algebraMap R T x) = j x := IsFractionRing.lift_algebraMap hj x
  have h₂ : algebraMap T L (algebraMap R T x) = k x := IsFractionRing.lift_algebraMap hk x
  change q (i (j x)) = q (e (k x))
  rw [← h₁,← h₂,i.commutes,e.commutes]

theorem geo_join_germs {R : Type r} [CommRing R] {F : Type w} [Field F] [IsAlgClosed F]
    {Y : Type u} {Z : Type v} {l : Ultrafilter Y} {m : Ultrafilter Z}
    (j : R →+* GeoGerm l F) (k : R →+* GeoGerm m F) (he : j.ker = k.ker)
    (hc : ∀ c : F, ∃ x : R, j x = Germ.const c ∧ k x = Germ.const c) :
    ∃ (B : Type (max u v w)) (n : Ultrafilter B)
      (a : GeoGerm l F →+* GeoGerm n F) (b : GeoGerm m F →+* GeoGerm n F),
      (∀ x, a (j x) = b (k x)) ∧
      (∀ c : F, a (Germ.const c) = Germ.const c) ∧
      (∀ c : F, b (Germ.const c) = Germ.const c) := by
  let k' := Ideal.Quotient.lift j.ker k (fun x hx => RingHom.mem_ker.mp (he ▸ hx))
  have hk' : Function.Injective k' := by
    apply (injective_iff_map_eq_zero k').mpr
    intro x h
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem,he]
    exact h
  have _ : IsDomain (R ⧸ j.ker) := Function.Injective.isDomain _ j.kerLift_injective
  obtain ⟨M,inst,a,b,hab⟩ := geo_join_fields j.kerLift k' j.kerLift_injective hk'
  let E := geoExtension (a.comp (geoConst (l : Filter Y)))
  have h (x) : a (j x) = b (k x) := hab (Ideal.Quotient.mk j.ker x)
  refine ⟨Finset M,_,E.lift.comp a,E.lift.comp b,fun x => congrArg E.lift (h x),E.eq_const,?_⟩
  intro c
  obtain ⟨x,hx,hx'⟩ := hc c
  change E.lift (b (Germ.const c)) = Germ.const c
  rw [← hx',← h,hx]
  exact E.eq_const c

end
end Bogomolov
