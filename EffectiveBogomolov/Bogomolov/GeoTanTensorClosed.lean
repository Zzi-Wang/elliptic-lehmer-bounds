import Bogomolov.GeoTanTensorDelta
import Mathlib.RingTheory.Polynomial.IsIntegral

/-! If the tensor square is a domain, the ground field is relatively
algebraically closed. Indeed a nonzero algebraic difference would be
a unit and could not disappear when the two factors are identified. -/
namespace Bogomolov
open Set Module TensorProduct Polynomial
noncomputable section
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

theorem geoTensorDelta_zero {x : A} (h : geoTensorDelta K x = 0) :
    x ∈ range (algebraMap K A) := by
  have hh : x ⊗ₜ[K] (1:A) = (1:A) ⊗ₜ[K] x := sub_eq_zero.mp h
  have hx : x ∈ Submodule.span K ({1} : Set A) := by
    by_contra hn
    obtain ⟨f,hf,hf'⟩ := Submodule.exists_le_ker_of_notMem hn
    have h1 : f 1 = 0 := hf' (Submodule.subset_span (mem_singleton _))
    have he := congrArg (f.lTensor A) hh
    rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,h1,tmul_zero] at he
    have he' := congrArg (TensorProduct.rid K A) he
    rw [map_zero,TensorProduct.rid_tmul,Algebra.smul_def,mul_one] at he'
    by_cases ht : Nontrivial A
    · exact hf ((map_eq_zero_iff _ (algebraMap K A).injective).mp he'.symm)
    · have _ := not_nontrivial_iff_subsingleton.mp ht
      exact hf ((congrArg f (Subsingleton.elim x 0)).trans (map_zero _))
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hx
  exact ⟨a,by rwa [Algebra.smul_def,mul_one] at ha⟩

variable [IsDomain A] [IsDomain (A ⊗[K] A)]

theorem geo_tensor_integral {x : A} (hx : IsIntegral K x) :
    x ∈ range (algebraMap K A) := by
  let f : A →ₐ[K] A ⊗[K] A := Algebra.TensorProduct.includeLeft
  let g : A →ₐ[K] A ⊗[K] A := Algebra.TensorProduct.includeRight
  have h : IsIntegral K (geoTensorDelta K x) := (hx.map f).sub (hx.map g)
  apply geoTensorDelta_zero
  by_contra hn
  have he := ((h.isUnit hn).map (Algebra.TensorProduct.lmul' K)).ne_zero
  exact he (by simp [geoTensorDelta])

theorem geo_tensor_irreducible {p : K[X]} (hp : p.Monic) (hi : Irreducible p) :
    Irreducible (p.map (algebraMap K A)) := by
  let φ := algebraMap K A
  have hinj := Polynomial.map_injective φ φ.injective
  have lift (q : A[X]) (hq : q.Monic) (he : q ∣ p.map φ) : ∃ r : K[X], r.map φ = q :=
    (Polynomial.lifts_iff_coeff_lifts q).mpr fun i =>
      geo_tensor_integral (Polynomial.isIntegral_coeff_of_dvd _ _ hp hq he i)
  apply (hp.map φ).irreducible_iff_natDegree.mpr
  refine ⟨fun h => hi.ne_one (hinj (h.trans (Polynomial.map_one _).symm)),?_⟩
  intro q r hq hr ht
  obtain ⟨u,rfl⟩ := lift q hq ⟨r,ht.symm⟩
  obtain ⟨v,rfl⟩ := lift r hr ⟨u.map φ,ht.symm.trans (mul_comm _ _)⟩
  have he : u*v = p := hinj ((Polynomial.map_mul φ).trans ht)
  have hu : u.Monic := Polynomial.monic_of_injective φ.injective hq
  have hv : v.Monic := Polynomial.monic_of_injective φ.injective hr
  rw [hu.natDegree_map,hv.natDegree_map]
  exact (hp.irreducible_iff_natDegree.mp hi).2 u v hu hv he

end
end Bogomolov