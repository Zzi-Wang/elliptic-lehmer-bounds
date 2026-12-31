import Bogomolov.GeoTanIncidencePrime
import Bogomolov.GeoTanPrimeTransfer

/-! For a fixed birational projection of an affine domain a general
hyperplane in the projected coordinates cuts a prime element of
the original domain. Associated primes over the common denominator
are avoided in both rings. -/
namespace Bogomolov
open Set Module MvPolynomial
noncomputable section
variable {ι F A : Type*} [Field F] [CommRing A] [Algebra F A] [Fintype ι]

theorem geoLinearEquation_eval (f : GeoHyperRing ι F →ₐ[F] A) (a : Option ι → F) :
    f (geoLinearEquation a) = f (X none) -
      geoCombination (geoTuple 1 (fun i => f (X (some i)))) a := by
  have hc (y : F) : f (C y) = algebraMap F A y := f.commutes _
  simp only [geoLinearEquation,geoAffineLine,map_sub,map_add,map_sum,map_mul,Function.comp_apply,
    hc,geoCombination,Fintype.sum_option,geoTuple,Option.elim_none,Option.elim_some,
    Algebra.smul_def,mul_one]

theorem geoLinearEquation_regular [IsNoetherianRing A]
    (f : GeoHyperRing ι F →ₐ[F] A) (g : A) :
    GeoGeneral (fun a => GeoRegularMod g (f (geoLinearEquation a))) := by
  simp_rw [geoLinearEquation_eval]
  exact geo_general_regular_mod _ _ _ (j := none) isUnit_one

variable [IsDomain A] [CharZero F] [IsAlgClosed F]

theorem geo_prime_directions [IsNoetherianRing A] {d : ℕ} [Nontrivial (Fin d)]
    {x : Fin d → A} (hx : IsTranscendenceBasis F x) {z : A}
    (hz : GeoBirational F (geoTuple z x)) {v : ι → A} (hv : Algebra.adjoin F (range v) = ⊤) :
    GeoGeneral (fun a : Option (Fin d) → F => Prime (z - geoCombination (geoTuple 1 x) a)) := by
  let f := aeval (R := F) (geoTuple z x)
  let B := f.range
  let π := f.rangeRestrict
  obtain ⟨p,hp,hk⟩ := geo_hypersurface_equation hx z
  obtain ⟨g,hg,hg',hc⟩ := hz.common_denominator hv
  rw [Algebra.adjoin_range_eq_range_aeval] at hg hc
  let b : B := ⟨g,hg⟩
  have hb : b ≠ 0 := fun h => hg' (congrArg Subtype.val h)
  have _ : IsNoetherianRing B := isNoetherianRing_of_surjective _ _
    π.toRingHom f.rangeRestrict_surjective
  have h₁ : GeoGeneral (fun a => Irreducible (geoHyperSection p (RingHom.id F) a)) :=
    geo_bertini_hypersurface hp
  have h₂ := geoLinearEquation_regular f g
  have h₃ := geoLinearEquation_regular π b
  refine (h₁.and (h₂.and h₃)).mono ?_
  intro a h
  have hπ (q) : π.toRingHom q = 0 ↔ p ∣ q :=
    (show π.toRingHom q = 0 ↔ f q = 0 from Subtype.ext_iff).trans (hk q)
  have ha := geo_section_prime π.toRingHom f.rangeRestrict_surjective hπ h.1
  have h' : Prime (f (geoLinearEquation a)) := geo_prime_transfer B hb hc ha h.2.1 h.2.2
  rw [geoLinearEquation_eval] at h'
  simpa only [f,aeval_X,geoTuple,Option.elim_some,Option.elim_none] using h'

end
end Bogomolov