import Bogomolov.GeoTanGenericDomain

/-! Testing a tensor square through a lifted pair of homomorphisms.
The common coefficient field lifts along the same specialization. -/
namespace Bogomolov
open Set Module TensorProduct
noncomputable section
variable {K A L B R : Type*} [Field K] [Field L] [Algebra K L]
    [CommRing B] [CommRing R] [IsDomain B]

theorem geo_tensor_retract {i : L ⊗[K] L →+* R} (hi : Function.Injective i)
    {r : B →+* R} {b : K →+* B} (u v : L →+* B)
    (h₁ : r.comp u = i.comp Algebra.TensorProduct.includeLeftRingHom)
    (h₂ : r.comp v = i.comp Algebra.TensorProduct.includeRight.toRingHom)
    (hu : u.comp (algebraMap K L) = b) (hv : v.comp (algebraMap K L) = b) :
    IsDomain (L ⊗[K] L) := by
  let _ := b.toAlgebra
  let f : L →ₐ[K] B := {u with commutes' := fun c => DFunLike.congr_fun hu c}
  let g : L →ₐ[K] B := {v with commutes' := fun c => DFunLike.congr_fun hv c}
  let φ := Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
  have he : r.comp φ.toRingHom = i := by
    apply Algebra.TensorProduct.ringHom_ext
    · have h : φ.toRingHom.comp Algebra.TensorProduct.includeLeftRingHom = u := by
        ext x
        change φ (x ⊗ₜ[K] (1:L)) = _
        rw [show φ = _ from rfl,Algebra.TensorProduct.lift_tmul,map_one,mul_one]
        rfl
      rw [RingHom.comp_assoc,h,h₁]
    · have h : φ.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom = v := by
        ext x
        change φ ((1:L) ⊗ₜ[K] x) = _
        rw [show φ = _ from rfl,Algebra.TensorProduct.lift_tmul,map_one,one_mul]
        rfl
      rw [RingHom.comp_assoc,h,h₂]
  exact Function.Injective.isDomain φ fun x y h =>
    hi ((DFunLike.congr_fun he x).symm.trans ((congrArg r h).trans (DFunLike.congr_fun he y)))

variable [CommRing A] [IsDomain A] [Algebra K A] [Algebra A L] [IsScalarTower K A L]
    [IsFractionRing A L]

omit [IsDomain B] in
theorem geo_scalar_fraction_lift {f : L →+* R} {r : B →+* R}
    (hr : ∀ x, IsUnit (r x) → IsUnit x) {b : K →+* B} (j : A →+* B)
    (h : r.comp j = f.comp (algebraMap A L)) (hj : j.comp (algebraMap K A) = b) :
    ∃ u : L →+* B, r.comp u = f ∧ u.comp (algebraMap K L) = b := by
  obtain ⟨u,hu,hu'⟩ := geo_cover_fractions hr h
  refine ⟨u,hu,?_⟩
  rw [IsScalarTower.algebraMap_eq K A L,← RingHom.comp_assoc,hu',hj]

end
noncomputable section
variable {ι K L B R : Type*} [Field K] [Field L] [Algebra K L] [CommRing B] [CommRing R]

theorem geo_solution_fraction (p : MvPolynomial ι K) [IsDomain (GeoHypersurface p)]
    [Algebra (GeoHypersurface p) L] [IsScalarTower K (GeoHypersurface p) L]
    [IsFractionRing (GeoHypersurface p) L]
    (f : L →+* R) {r : B →+* R} (hr : ∀ x, IsUnit (r x) → IsUnit x)
    {b : K →+* B} (hb : r.comp b = f.comp (algebraMap K L))
    {y : ι → B} (hy : r ∘ y = f.comp (algebraMap (GeoHypersurface p) L) ∘ geoRoot p)
    (he : MvPolynomial.eval₂Hom b y p = 0) :
    ∃ u : L →+* B, r.comp u = f ∧ u.comp (algebraMap K L) = b := by
  obtain ⟨j,hj,hj'⟩ := geoRoot_specialize b y he
  refine geo_scalar_fraction_lift hr j ?_ hj
  apply geoRoot_ext
  · rw [RingHom.comp_assoc,hj,hb,RingHom.comp_assoc,
      IsScalarTower.algebraMap_eq K (GeoHypersurface p) L]
  · exact (congrArg (fun z => r ∘ z) hj').trans hy

end
end Bogomolov