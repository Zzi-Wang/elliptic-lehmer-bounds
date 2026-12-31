import Bogomolov.GeoTanIncidence

/-! The universal point of an affine hypersurface, its relation,
and the specialization homomorphism for a solution over any ring. -/
namespace Bogomolov
open Set Module MvPolynomial
noncomputable section
variable {ι K B R : Type*} [Field K] [CommRing B] [CommRing R]

abbrev GeoHypersurface (p : MvPolynomial ι K) := MvPolynomial ι K ⧸ Ideal.span {p}

def geoRoot (p : MvPolynomial ι K) : ι → GeoHypersurface p :=
  (Ideal.Quotient.mk (Ideal.span {p})) ∘ X

theorem geoRoot_spec (p : MvPolynomial ι K) :
    eval₂Hom (algebraMap K (GeoHypersurface p)) (geoRoot p) p = 0 := by
  have he : eval₂Hom (algebraMap K (GeoHypersurface p)) (geoRoot p) =
      Ideal.Quotient.mk (Ideal.span {p}) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [eval₂Hom_C]
      exact DFunLike.congr_fun (Ideal.Quotient.mk_comp_algebraMap K (Ideal.span {p})).symm c
    · intro j
      rw [eval₂Hom_X']
      rfl
  rw [he,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (mem_singleton _)

theorem geoRoot_domain {p : MvPolynomial ι K} (hp : Irreducible p) :
    IsDomain (GeoHypersurface p) := by
  have _ := (Ideal.span_singleton_prime hp.ne_zero).mpr (Irreducible.prime hp)
  exact Ideal.Quotient.isDomain _

theorem geoRoot_nontrivial {p : MvPolynomial ι K} (hp : p.totalDegree ≠ 0) :
    Nontrivial (GeoHypersurface p) := by
  have hn : Ideal.span {p} ≠ ⊤ := by
    intro h
    exact hp (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp
      (Ideal.span_singleton_eq_top.mp h)).2
  exact Ideal.Quotient.nontrivial_iff.mpr hn

theorem geoRoot_map {p : MvPolynomial ι K} {i : K →+* B} {x : ι → B}
    (hx : eval₂Hom i x p = 0) (f : B →+* R) :
    eval₂Hom (f.comp i) (f ∘ x) p = 0 := by
  exact (DFunLike.congr_fun (comp_eval₂Hom i x f).symm p).trans
    ((congrArg f hx).trans (map_zero _))

theorem geoRoot_specialize {p : MvPolynomial ι K} (i : K →+* B) (x : ι → B)
    (hx : eval₂Hom i x p = 0) :
    ∃ f : GeoHypersurface p →+* B,
      f.comp (algebraMap K _) = i ∧ f ∘ geoRoot p = x := by
  have hle : Ideal.span {p} ≤ RingHom.ker (eval₂Hom i x) :=
    (Ideal.span_singleton_le_iff_mem _).mpr hx
  let f := Ideal.Quotient.lift _ _ (fun a ha => RingHom.mem_ker.mp (hle ha))
  refine ⟨f,?_,funext fun j => ?_⟩
  · rw [← Ideal.Quotient.mk_comp_algebraMap K (Ideal.span {p})]
    ext c
    exact eval₂Hom_C i x c
  · exact eval₂Hom_X' i x j

theorem geoRoot_ext (p : MvPolynomial ι K) {f g : GeoHypersurface p →+* B}
    (hc : f.comp (algebraMap K _) = g.comp (algebraMap K _)) (hx : f ∘ geoRoot p = g ∘ geoRoot p) :
    f = g := by
  let π := Ideal.Quotient.mk (Ideal.span {p})
  have he : f.comp π = g.comp π := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [← Ideal.Quotient.mk_comp_algebraMap K (Ideal.span {p})] at hc
      exact DFunLike.congr_fun hc c
    · exact fun j => congrFun hx j
  exact RingHom.ext fun x => by
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun he u

theorem geo_scalar_algHom (i : K →+* R) [Algebra K B] (f : B →+* R)
    (h : f.comp (algebraMap K B) = i) :
    let _ := i.toAlgebra
    ∃ g : B →ₐ[K] R, g.toRingHom = f := by
  let _ := i.toAlgebra
  exact ⟨{f with commutes' := fun c => DFunLike.congr_fun h c},rfl⟩

end
end Bogomolov