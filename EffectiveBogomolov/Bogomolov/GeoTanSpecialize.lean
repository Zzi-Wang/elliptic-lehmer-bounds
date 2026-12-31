import Bogomolov.GeoTanFiberBound
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Analysis.Polynomial.CauchyBound
/-! Specialization of an integral algebra through the roots of a
distinguished element. The chosen root can be kept while lifting to
an actual complex point by lying over and the Nullstellensatz. -/
namespace Bogomolov
open Set Module MvPolynomial Filter Topology Metric
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

theorem geo_integral_specialize [Algebra.FiniteType ℂ S] (j : R →ₐ[ℂ] S)
    (hj : j.toRingHom.IsIntegral) (f : R →ₐ[ℂ] ℂ) (hf : ∀ r, j r = 0 → f r = 0) :
    ∃ q : S →ₐ[ℂ] ℂ, ∀ r, q (j r) = f r := by
  let _ := j.toRingHom.toAlgebra
  have _ : Algebra.IsIntegral R S := algebraMap_isIntegral_iff.mp hj
  have hm : f.toRingHom.ker.IsMaximal := RingHom.ker_isMaximal_of_surjective _
    (fun c => ⟨algebraMap ℂ R c,f.commutes c⟩)
  obtain ⟨Q,hQ,he⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := S) f.toRingHom.ker (fun r h => hf r h)
  have _ : Nontrivial (S ⧸ Q) := Ideal.Quotient.nontrivial_iff.mpr hQ.ne_top
  obtain ⟨g⟩ := geo_specialization (F := ℂ) (S ⧸ Q)
  let q := g.comp (Ideal.Quotient.mkₐ ℂ Q)
  have hz (r : R) (h : f r = 0) : q (j r) = 0 := by
    have h' : r ∈ Ideal.under R Q := he.symm ▸ (show r ∈ f.toRingHom.ker from h)
    change j r ∈ Q at h'
    change g (Ideal.Quotient.mk Q (j r)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h',map_zero]
  refine ⟨q,fun r => ?_⟩
  have h := hz (r - algebraMap ℂ R (f r)) (by rw [map_sub,f.commutes]; exact sub_self _)
  rw [map_sub,map_sub,j.commutes,q.commutes,sub_eq_zero] at h
  exact h

variable [Algebra R S] [IsScalarTower ℂ R S]

def geoSpecialHom (t : R →ₐ[ℂ] ℂ) (w : ℂ) : Polynomial R →ₐ[ℂ] ℂ where
  __ := Polynomial.eval₂RingHom t.toRingHom w
  commutes' c := by
    change Polynomial.eval₂ t.toRingHom w (algebraMap ℂ (Polynomial R) c) = _
    rw [Polynomial.algebraMap_apply,Polynomial.eval₂_C]
    exact t.commutes _

theorem geo_integral_root [Algebra.FiniteType ℂ S] [IsDomain S] [IsDomain R]
    [IsIntegrallyClosed R] [Module.IsTorsionFree R S] [Algebra.IsIntegral R S]
    (u : S) (t : R →ₐ[ℂ] ℂ) (w : ℂ)
    (hw : ((minpoly R u).map t.toRingHom).IsRoot w) :
    ∃ q : S →ₐ[ℂ] ℂ, (∀ a : R, q (algebraMap R S a) = t a) ∧ q u = w := by
  let j := (Polynomial.aeval (R := R) u).restrictScalars ℂ
  have hj : j.toRingHom.IsIntegral := by
    apply RingHom.IsIntegral.tower_top (Polynomial.C : R →+* Polynomial R)
    have he : j.toRingHom.comp Polynomial.C = algebraMap R S :=
      RingHom.ext fun a => Polynomial.aeval_C u a
    rw [he]
    exact algebraMap_isIntegral_iff.mpr inferInstance
  have hz : geoSpecialHom t w (minpoly R u) = 0 := by
    change Polynomial.eval₂ t.toRingHom w (minpoly R u) = 0
    rw [Polynomial.eval₂_eq_eval_map]
    exact hw
  have hk (g : Polynomial R) (hg : j g = 0) : geoSpecialHom t w g = 0 := by
    obtain ⟨p,rfl⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral (R := R) u)
      (show Polynomial.aeval u g = 0 from hg)
    rw [map_mul,hz,zero_mul]
  obtain ⟨q,hq⟩ := geo_integral_specialize j hj (geoSpecialHom t w) hk
  refine ⟨q,fun a => ?_,?_⟩
  · have h := hq (Polynomial.C a)
    change q (Polynomial.aeval u (Polynomial.C a)) =
      Polynomial.eval₂ t.toRingHom w (Polynomial.C a) at h
    rw [Polynomial.aeval_C,Polynomial.eval₂_C] at h
    exact h
  · have h := hq Polynomial.X
    change q (Polynomial.aeval u (Polynomial.X : Polynomial R)) =
      Polynomial.eval₂ t.toRingHom w Polynomial.X at h
    rwa [Polynomial.aeval_X,Polynomial.eval₂_X] at h

end
end Bogomolov