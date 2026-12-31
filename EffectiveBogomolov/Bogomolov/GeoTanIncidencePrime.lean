import Bogomolov.GeoTanPrincipalRelation

/-! Recovering a prime hyperplane section in the coordinate algebra
from its single irreducible eliminated equation. -/
namespace Bogomolov
open Set Module MvPolynomial
noncomputable section
variable {F A ι : Type*} [Field F] [CommRing A] [Fintype ι]

def geoSectionSubst (a : Option ι → F) : GeoHyperRing ι F →+* MvPolynomial ι F :=
  eval₂Hom C (geoHyperPoint (C ∘ a) X)

def geoLinearEquation (a : Option ι → F) : GeoHyperRing ι F :=
  X none - geoAffineLine (C ∘ a) (X ∘ some)

theorem geoSectionSubst_linear (a : Option ι → F) :
    geoSectionSubst a (geoLinearEquation a) = 0 := by
  simp [geoSectionSubst,geoLinearEquation,geoHyperPoint,geoAffineLine]

theorem geoLinearEquation_nonzero (a : Option ι → F) : geoLinearEquation a ≠ 0 := by
  let x : Option ι → F := fun i => i.elim (a none+1) (fun _ => 0)
  intro h
  have he := congrArg (eval x) h
  simp [geoLinearEquation,geoAffineLine,x] at he

theorem geoSectionSubst_factoring (a : Option ι → F) (π : GeoHyperRing ι F →+* A)
    (h : π (geoLinearEquation a) = 0) :
    ∃ ψ : MvPolynomial ι F →+* A, ψ.comp (geoSectionSubst a) = π := by
  let ψ := eval₂Hom (π.comp C) (π ∘ X ∘ some)
  refine ⟨ψ,?_⟩
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [geoSectionSubst,ψ]
  · intro i
    cases i with
    | some j => simp [geoSectionSubst,geoHyperPoint,ψ]
    | none =>
      rw [geoLinearEquation,map_sub,sub_eq_zero] at h
      simp only [geoSectionSubst,RingHom.comp_apply,eval₂Hom_X',geoHyperPoint,
        geoAffineLine,Function.comp_apply,map_add,map_sum,map_mul,ψ,eval₂Hom_C]
      rw [h]
      simp [geoAffineLine]

theorem geo_section_dvd_iff {p : GeoHyperRing ι F} (π : GeoHyperRing ι F →+* A)
    (hs : Function.Surjective π) (hk : ∀ q, π q = 0 ↔ p ∣ q)
    (a : Option ι → F) (q : GeoHyperRing ι F) :
    π (geoLinearEquation a) ∣ π q ↔ geoSectionSubst a p ∣ geoSectionSubst a q := by
  let g := geoLinearEquation a
  let f := geoSectionSubst a
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨r,rfl⟩ := hs u
    have h : p ∣ q - g*r := (hk _).mp (by rw [map_sub,map_mul,hu]; exact sub_self _)
    have h' := map_dvd f h
    rwa [map_sub,map_mul,show f g = 0 from geoSectionSubst_linear _,zero_mul,sub_zero] at h'
  · intro hd
    let U := Ideal.span {π g}
    let φ := (Ideal.Quotient.mk U).comp π
    have he : φ g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (mem_singleton _))
    obtain ⟨ψ,hψ⟩ := geoSectionSubst_factoring a φ he
    have h' : φ p ∣ φ q := by rw [← hψ]; exact map_dvd ψ hd
    have hz : φ p = 0 := by rw [show φ = (Ideal.Quotient.mk U).comp π from rfl,
      RingHom.comp_apply,(hk p).mpr (dvd_refl _),map_zero]
    rw [hz,zero_dvd_iff] at h'
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h')

theorem geo_section_prime [IsDomain A] {p : GeoHyperRing ι F} (π : GeoHyperRing ι F →+* A)
    (hs : Function.Surjective π) (hk : ∀ q, π q = 0 ↔ p ∣ q)
    {a : Option ι → F} (hp : Irreducible (geoHyperSection p (RingHom.id F) a)) :
    Prime (π (geoLinearEquation a)) := by
  have h : Prime (geoSectionSubst a p) := hp.prime
  let g := geoLinearEquation a
  refine ⟨?_,?_,?_⟩
  · intro he
    have h' := (hk g).mp he
    obtain ⟨u,hu⟩ := h'
    have hd : (geoSectionSubst a) u = 0 := by
      apply (mul_eq_zero.mp (show geoSectionSubst a p * geoSectionSubst a u = 0 by
        rw [← map_mul,← hu]; exact geoSectionSubst_linear _)).resolve_left h.ne_zero
    have hw : g ∣ u := by
      obtain ⟨ψ,hψ⟩ := geoSectionSubst_factoring a (Ideal.Quotient.mk (Ideal.span {g}))
        (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (mem_singleton _)))
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [← hψ,RingHom.comp_apply,hd,map_zero]
    obtain ⟨v,hv⟩ := hw
    have hpu : IsUnit p := isUnit_iff_exists_inv.mpr ⟨v,by
      apply mul_left_cancel₀ (show g ≠ 0 from geoLinearEquation_nonzero _)
      rw [← mul_assoc,mul_comm g p,mul_assoc,← hv,← hu,mul_one]⟩
    exact h.not_isUnit (hpu.map _)
  · intro hu
    have h' := (geo_section_dvd_iff π hs hk a 1).mp hu.dvd
    rw [map_one] at h'
    exact h.not_isUnit (isUnit_of_dvd_one h')
  · intro x y hxy
    obtain ⟨u,rfl⟩ := hs x
    obtain ⟨v,rfl⟩ := hs y
    rw [← map_mul,geo_section_dvd_iff π hs hk,map_mul] at hxy
    rw [geo_section_dvd_iff π hs hk,geo_section_dvd_iff π hs hk]
    exact h.dvd_or_dvd hxy

end
end Bogomolov