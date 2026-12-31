import Bogomolov.GeoTanHyperplane
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! A nonconstant polynomial restricts to a nonconstant polynomial
on the generic graph hyperplane. We specialize only the coefficients
of an identity, so no degree or field extension estimates are needed. -/
namespace Bogomolov
open Set MvPolynomial
noncomputable section
variable {ι F : Type*} [Fintype ι] [Field F]

theorem geoHyperSection_specialize (p : GeoHyperRing ι F) (a : Option ι → F) :
    MvPolynomial.map (eval a) (geoHyperSection p C X) =
      geoHyperSection p (RingHom.id F) a := by
  rw [geoHyperSection_map]
  have h : (eval a).comp C = RingHom.id F := RingHom.ext fun _ => eval_C _
  rw [h,show (eval a) ∘ X = a from funext fun _ => eval_X _]

theorem geoHyperSection_nonconstant [Infinite F] [Nonempty ι] {p : GeoHyperRing ι F}
    (hp : p.totalDegree ≠ 0) : (geoHyperSection p C X).totalDegree ≠ 0 := by
  classical
  intro h
  obtain ⟨r,hr⟩ : ∃ r, geoHyperSection p C X = C r :=
    ⟨_,totalDegree_eq_zero_iff_eq_C.mp h⟩
  have he (a : Option ι → F) (x y : ι → F) :
      eval (geoHyperPoint a x) p = eval (geoHyperPoint a y) p := by
    rw [← geoHyperSection_value,← geoHyperSection_value,← geoHyperSection_specialize,
      hr,MvPolynomial.map_C,eval_C,eval_C]
  let w := fun c : F => (fun t : Option ι => t.elim c (fun _ => 0))
  have h₁ (u : Option ι → F) : eval u p = eval (w (u none)) p := by
    have h₂ : geoHyperPoint (w (u none)) (u ∘ some) = u := by
      funext i
      cases i <;> simp [w,geoHyperPoint,geoAffineLine]
    have h₃ : geoHyperPoint (w (u none)) 0 = w (u none) := by
      funext i
      cases i <;> simp [w,geoHyperPoint,geoAffineLine]
    simpa only [h₂,h₃] using he (w (u none)) (u ∘ some) 0
  let i := Classical.arbitrary ι
  have h₂ (c : F) : eval (w c) p = eval (w 0) p := by
    let a : Option ι → F := fun j => j.elim 0 (fun k => if k = i then c else 0)
    have h := he a (fun _ => 1) 0
    rw [h₁,h₁ (geoHyperPoint a 0)] at h
    simpa [geoHyperPoint,geoAffineLine,a] using h
  have he' : p = C (eval (w 0) p) := by
    apply MvPolynomial.funext
    intro u
    rw [eval_C,h₁,h₂]
  exact hp ((congrArg totalDegree he').trans (totalDegree_C _))

theorem geoGenericSection_positive [Infinite F] [Nonempty ι] {p : GeoHyperRing ι F}
    (hp : p.totalDegree ≠ 0) (K : Type*) [Field K] [Algebra (GeoHyperRing ι F) K]
    [IsFractionRing (GeoHyperRing ι F) K] : (geoGenericSection p K).totalDegree ≠ 0 := by
  let ρ := algebraMap (GeoHyperRing ι F) K
  let φ := (MvPolynomial.map (σ := ι) ρ)
  have hφ : Function.Injective φ := MvPolynomial.map_injective _ (IsFractionRing.injective _ _)
  have he : geoGenericSection p K = φ (geoHyperSection p C X) :=
    (geoGenericSection_map p ρ).symm
  intro h
  apply geoHyperSection_nonconstant hp
  apply totalDegree_eq_zero_iff_eq_C.mpr
  apply hφ
  rw [he,totalDegree_eq_zero_iff_eq_C] at h
  rw [show φ = MvPolynomial.map ρ from rfl, MvPolynomial.map_C]
  simpa only [φ,constantCoeff_map,constantCoeff_eq,coeff_map] using h

omit [Fintype ι] in
theorem geoHyper_nonconstant_of_irreducible {p : GeoHyperRing ι F}
    (hp : Irreducible p) : p.totalDegree ≠ 0 := by
  intro h
  obtain ⟨c,rfl⟩ : ∃ c, p = C c := ⟨_,totalDegree_eq_zero_iff_eq_C.mp h⟩
  by_cases hc : c = 0
  · exact hp.ne_zero (by rw [hc,map_zero])
  exact hp.not_isUnit ((isUnit_iff_ne_zero.mpr hc).map C)

end
end Bogomolov