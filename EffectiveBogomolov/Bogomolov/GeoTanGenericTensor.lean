import Bogomolov.GeoTanPairRetract

/-! The tensor square of the function field of the generic
hyperplane section is a domain. On a separated pair of points,
solve the incidence equations and lift both projections. Injectivity
before restricting to separated pairs follows from transcendence. -/
namespace Bogomolov
open Set Module TensorProduct MvPolynomial
noncomputable section
variable {ι F K L : Type*} [Field F] [IsAlgClosed F] [Fintype ι] [Nontrivial ι]
    {p : GeoHyperRing ι F} [Field K]
    [Algebra (GeoHyperRing ι F) K] [IsFractionRing (GeoHyperRing ι F) K]
    [Field L] [Algebra K L]

theorem geo_generic_tensor (hp : Irreducible p)
    [IsDomain (GeoHypersurface (geoGenericSection p K))]
    [Algebra (GeoHypersurface (geoGenericSection p K)) L]
    [IsScalarTower K (GeoHypersurface (geoGenericSection p K)) L]
    [IsFractionRing (GeoHypersurface (geoGenericSection p K)) L] :
    IsDomain (L ⊗[K] L) := by
  let h := geoGenericSection p K
  let A := GeoHypersurface h
  let π := algebraMap A L
  let z := π ∘ geoRoot h
  have hz : eval₂Hom (algebraMap K L) z h = 0 := by
    rw [IsScalarTower.algebraMap_eq K A L]
    exact geoRoot_map (geoRoot_spec h) π
  obtain ⟨j,hj⟩ := geo_hyper_transcendental
    (geoGenericSection_positive (geoHyper_nonconstant_of_irreducible hp) K)
  have ht : Transcendental K (z j) := by
    rw [transcendental_iff]
    intro q hq
    apply transcendental_iff.mp hj
    apply IsFractionRing.injective A L
    rw [map_zero,← Polynomial.aeval_algebraMap_apply]
    exact hq
  obtain ⟨R,hR,hn,i,hi,hu⟩ := geo_domain_cover_away (geoTensorDelta_regular ht)
  let f := i.comp (Algebra.TensorProduct.includeLeftRingHom (R := K) (A := L) (B := L))
  let g := i.comp (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := L)).toRingHom
  let a := i.comp (algebraMap K (L ⊗[K] L))
  have hf : f.comp (algebraMap K L) = a := by
    ext c
    exact congrArg i ((Algebra.TensorProduct.includeLeft (R := K) (S := K)
      (A := L) (B := L)).commutes c)
  have hg : g.comp (algebraMap K L) = a := by
    ext c
    exact congrArg i ((Algebra.TensorProduct.includeRight (R := K)
      (A := L) (B := L)).commutes c)
  let x := f.comp π ∘ geoRoot h
  let y := g.comp π ∘ geoRoot h
  have hx : eval₂Hom a x h = 0 := by rw [← hf]; exact geoRoot_map hz f
  have hy : eval₂Hom a y h = 0 := by rw [← hg]; exact geoRoot_map hz g
  have hxy : IsUnit (x j-y j) := by
    rw [geoTensorDelta,map_sub] at hu
    exact hu
  obtain ⟨B,hB,hd,r,b,u,v,hr,hb,h₁,h₂,hu',hv'⟩ := geo_generic_lift_pair hp a x y hx hy hxy
  obtain ⟨α,hα,hα'⟩ := geo_solution_fraction h f hr (hb.trans hf.symm) h₁ hu'
  obtain ⟨β,hβ,hβ'⟩ := geo_solution_fraction h g hr (hb.trans hg.symm) h₂ hv'
  exact geo_tensor_retract hi α β hα hβ hα' hβ'

end
end Bogomolov