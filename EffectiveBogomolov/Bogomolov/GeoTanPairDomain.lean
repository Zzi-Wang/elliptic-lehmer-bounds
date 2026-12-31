import Bogomolov.GeoTanHypersurface

/-! A pair of solutions of an absolutely integral hypersurface over
an arbitrary target ring lifts to a pair in a domain. This works even
at diagonal pairs. -/
namespace Bogomolov
open Set Module MvPolynomial TensorProduct
noncomputable section
universe u v
variable {ι : Type u} {F : Type v} [Field F] {R : Type*} [CommRing R]

theorem geo_point_pair_domain [Finite ι] [IsAlgClosed F] {p : MvPolynomial ι F}
    (hp : Irreducible p) (φ : F →+* R) (x y : ι → R)
    (hx : eval₂Hom φ x p = 0) (hy : eval₂Hom φ y p = 0) :
    ∃ (B : Type (max u v)) (_ : CommRing B) (_ : IsDomain B)
      (s : B →+* R) (j : F →+* B) (X Y : ι → B),
      s.comp j = φ ∧ s ∘ X = x ∧ s ∘ Y = y ∧
      eval₂Hom j X p = 0 ∧ eval₂Hom j Y p = 0 := by
  let _ := φ.toAlgebra
  let A := GeoHypersurface p
  have _ : IsDomain A := geoRoot_domain hp
  let B := A ⊗[F] A
  have _ : IsDomain B := geo_tensor_algClosed F A A
  let u : A →ₐ[F] B := Algebra.TensorProduct.includeLeft
  let v : A →ₐ[F] B := Algebra.TensorProduct.includeRight
  obtain ⟨f,hf,hf'⟩ := geoRoot_specialize φ x hx
  obtain ⟨g,hg,hg'⟩ := geoRoot_specialize φ y hy
  let f' : A →ₐ[F] R := {f with commutes' := fun c => DFunLike.congr_fun hf c}
  let g' : A →ₐ[F] R := {g with commutes' := fun c => DFunLike.congr_fun hg c}
  let s : B →ₐ[F] R := Algebra.TensorProduct.lift f' g' (fun _ _ => Commute.all _ _)
  have hu (a) : s (u a) = f a := by
    change Algebra.TensorProduct.lift f' g' _ (a ⊗ₜ[F] (1:A)) = _
    rw [Algebra.TensorProduct.lift_tmul,map_one,mul_one]
    rfl
  have hv (a) : s (v a) = g a := by
    change Algebra.TensorProduct.lift f' g' _ ((1:A) ⊗ₜ[F] a) = _
    rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul]
    rfl
  refine ⟨B,(inferInstance : CommRing B),inferInstance,s.toRingHom,algebraMap F B,u ∘ geoRoot p,v ∘ geoRoot p,
    ?_,?_,?_,?_,?_⟩
  · ext c
    exact s.commutes c
  · exact funext fun i => (hu _).trans (congrFun hf' i)
  · exact funext fun i => (hv _).trans (congrFun hg' i)
  · have h := geoRoot_map (R := B) (geoRoot_spec p) u.toRingHom
    rw [show u.toRingHom.comp (algebraMap F A) = algebraMap F B from
      RingHom.ext (fun c => u.commutes c)] at h
    exact h
  · have h := geoRoot_map (R := B) (geoRoot_spec p) v.toRingHom
    rw [show v.toRingHom.comp (algebraMap F A) = algebraMap F B from
      RingHom.ext (fun c => v.commutes c)] at h
    exact h

theorem geo_free_lifts [Nontrivial R] {A : Type v} [CommRing A] [IsDomain A]
    (s : A →+* R) (a : ι → R) :
    ∃ (B : Type (max u v)) (_ : CommRing B) (_ : IsDomain B)
      (r : B →+* R) (j : A →+* B) (t : ι → B),
      (∀ x, IsUnit (r x) → IsUnit x) ∧ r.comp j = s ∧ r ∘ t = a := by
  obtain ⟨B,hB,hd,j,r,he,hr⟩ := geo_domain_cover (eval₂Hom s a)
  refine ⟨B,hB,hd,r,j.comp C,j ∘ X,hr,?_,?_⟩
  · rw [← RingHom.comp_assoc,he]
    exact RingHom.ext fun c => eval₂Hom_C _ _ c
  · exact funext fun i => (DFunLike.congr_fun he _).trans (eval₂Hom_X' _ _ i)

end
end Bogomolov