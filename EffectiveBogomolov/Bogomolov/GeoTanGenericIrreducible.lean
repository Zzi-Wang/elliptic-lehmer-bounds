import Bogomolov.GeoTanGenericTensor
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! Geometric irreducibility of the generic affine graph hyperplane
section of an irreducible hypersurface in characteristic zero. The
result applies to any algebraically independent tuple of parameters. -/
namespace Bogomolov
open Set Module MvPolynomial TensorProduct
noncomputable section
variable {ι F K L M : Type*} [Field F] [Field K] [Field L] [Field M]

theorem geo_hyper_scalar (p : MvPolynomial ι K) (M : Type*) [Field M] [Algebra K M]
    [IsDomain (M ⊗[K] GeoHypersurface p)] :
    IsDomain (GeoHypersurface (MvPolynomial.map (algebraMap K M) p)) := by
  let U := Ideal.span {p}
  let V := Ideal.map (Algebra.TensorProduct.includeRightRingHom (R := K) (A := M)) U
  let e := Algebra.TensorProduct.tensorQuotientEquiv (R := K) M _ M U
  let φ := MvPolynomial.algebraTensorAlgEquiv (σ := ι) K M
  let W := Ideal.span {MvPolynomial.map (algebraMap K M) p}
  have h : W = Ideal.map φ.toRingEquiv.toRingHom V := by
    unfold V U
    rw [Ideal.map_span,image_singleton,Ideal.map_span,
      image_singleton]
    change W = Ideal.span {φ ((1:M) ⊗ₜ[K] p)}
    rw [MvPolynomial.algebraTensorAlgEquiv_tmul,one_smul]
  let g := e.toRingEquiv.trans (Ideal.quotientEquiv V W φ.toRingEquiv h)
  exact Function.Injective.isDomain _ g.symm.injective

theorem geo_geometric_scalar [CharZero K] {A : Type*} [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [Algebra K L] [IsDomain (L ⊗[K] L)]
    (i : A →ₐ[K] L) (hi : Function.Injective i) (M : Type*) [Field M] [Algebra K M] :
    IsDomain (M ⊗[K] A) := by
  let N := AlgebraicClosure M
  let j := IsScalarTower.toAlgHom K M N
  have _ := geo_tensor_geometric i hi N
  let f : M ⊗[K] A →ₐ[K] N ⊗[K] A := Algebra.TensorProduct.map j (AlgHom.id K A)
  exact Function.Injective.isDomain f
    (TensorProduct.map_injective_of_flat_flat j.toLinearMap (LinearMap.id (R := K) (M := A))
      j.injective Function.injective_id)

theorem geo_hyper_geometric [Finite ι] [CharZero K] {p : MvPolynomial ι K}
    [IsDomain (GeoHypersurface p)] (hp : p ≠ 0)
    [IsDomain (FractionRing (GeoHypersurface p) ⊗[K] FractionRing (GeoHypersurface p))]
    (φ : K →+* M) : Irreducible (MvPolynomial.map φ p) := by
  let _ := φ.toAlgebra
  let A := GeoHypersurface p
  let L := FractionRing A
  have _ := geo_geometric_scalar (IsScalarTower.toAlgHom K A L)
    (IsFractionRing.injective A L) M
  have h := geo_hyper_scalar p M
  have hn : MvPolynomial.map φ p ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.map_injective φ φ.injective)).mpr hp
  exact ((Ideal.span_singleton_prime hn).mp ((Ideal.Quotient.isDomain_iff_prime _).mp h)).irreducible

variable [CharZero F] [IsAlgClosed F] [Fintype ι] [Nontrivial ι] {p : GeoHyperRing ι F}

omit [CharZero F] in
theorem geo_generic_map_irreducible (K : Type*) [Field K] [CharZero K]
    [Algebra (GeoHyperRing ι F) K] [IsFractionRing (GeoHyperRing ι F) K]
    (hp : Irreducible p) (g : K →+* M) :
    Irreducible (MvPolynomial.map g (geoGenericSection p K)) := by
  let h := geoGenericSection p K
  let A := GeoHypersurface h
  have hA : IsDomain A := geo_generic_domain (K := K) hp
  have hL : IsDomain (FractionRing A ⊗[K] FractionRing A) :=
    geo_generic_tensor (K := K) (L := FractionRing A) hp
  have hn : h ≠ 0 := by
    intro he
    exact geoGenericSection_positive (geoHyper_nonconstant_of_irreducible hp) K
      ((congrArg MvPolynomial.totalDegree he).trans totalDegree_zero)
  exact geo_hyper_geometric hn g

omit [CharZero F] in
theorem geo_hyperplane_fraction (K : Type*) [Field K] [CharZero K]
    [Algebra (GeoHyperRing ι F) K] [IsFractionRing (GeoHyperRing ι F) K] (hp : Irreducible p) (φ : F →+* M)
    (c : Option ι → M) (hc : Function.Injective (eval₂Hom φ c)) :
    Irreducible (geoHyperSection p φ c) := by
  let T := GeoHyperRing ι F
  let g : K →+* M := IsFractionRing.lift hc
  have he : g.comp (algebraMap T K) = eval₂Hom φ c :=
    by ext x <;> exact IsFractionRing.lift_algebraMap (K := K) hc _
  have hv := geo_generic_map_irreducible K hp g
  have h₁ : g.comp ((algebraMap T K).comp C) = φ := by
    rw [← RingHom.comp_assoc,he]
    exact RingHom.ext fun a => eval₂Hom_C _ _ a
  have h₂ : g ∘ (algebraMap T K) ∘ X = c :=
    funext fun i => (DFunLike.congr_fun he (X i)).trans (eval₂Hom_X' _ _ _)
  unfold geoGenericSection at hv
  rw [geoHyperSection_map,h₁,h₂] at hv
  exact hv

theorem geo_hyperplane_generic (hp : Irreducible p) (φ : F →+* M)
    (c : Option ι → M) (hc : Function.Injective (eval₂Hom φ c)) :
    Irreducible (geoHyperSection p φ c) :=
  geo_hyperplane_fraction (FractionRing (GeoHyperRing ι F)) hp φ c hc

end
end Bogomolov