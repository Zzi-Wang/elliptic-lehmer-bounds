import Bogomolov.GeoTanHyperPositive

/-! Factoring a map from a domain by localization at all elements
that become units in its target. This permits solving the incidence
equations with denominators in a domain, even before the target is
known to be integral. -/
namespace Bogomolov
open Set Module MvPolynomial
noncomputable section
universe u v

theorem geo_domain_cover {A : Type u} [CommRing A] [IsDomain A]
    {R : Type v} [CommRing R] [Nontrivial R] (f : A →+* R) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B)
      (j : A →+* B) (r : B →+* R),
      r.comp j = f ∧ ∀ x : B, IsUnit (r x) → IsUnit x := by
  let S := (IsUnit.submonoid R).comap f
  have hs (a : S) : IsUnit (f a.val) := a.prop
  have hle : S ≤ nonZeroDivisors A := by
    intro a ha
    exact mem_nonZeroDivisors_of_ne_zero (fun h =>
      (hs ⟨_,ha⟩).ne_zero (by rw [show (⟨a,ha⟩ : S).val = a from rfl,h,map_zero]))
  let B := Localization S
  let j := algebraMap A B
  let r : B →+* R := IsLocalization.lift hs
  have hr : r.comp j = f := IsLocalization.lift_comp hs
  refine ⟨B,_,IsLocalization.isDomain_of_le_nonZeroDivisors B hle,j,r,hr,fun x hx => ?_⟩
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj S x
  change x * j b.val = j a at he
  have hb : IsUnit (j b.val) := IsLocalization.map_units B b
  have ha : IsUnit (f a) := by
    rw [← hr,RingHom.comp_apply,← he,map_mul]
    exact hx.mul (hb.map r)
  have h : IsUnit (j a) := IsLocalization.map_units B (⟨a,ha⟩ : S)
  rw [← he] at h
  exact isUnit_of_mul_isUnit_left h

theorem geo_cover_fractions {A K B R : Type*} [CommRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] [CommRing B] [CommRing R]
    {j : A →+* B} {r : B →+* R} {f : K →+* R}
    (hr : ∀ x, IsUnit (r x) → IsUnit x) (he : r.comp j = f.comp (algebraMap A K)) :
    ∃ h : K →+* B, r.comp h = f ∧ h.comp (algebraMap A K) = j := by
  have hu (a : nonZeroDivisors A) : IsUnit (j a.val) := by
    apply hr
    rw [← RingHom.comp_apply,he,RingHom.comp_apply]
    exact (IsLocalization.map_units K a).map f
  let h : K →+* B := IsLocalization.lift hu
  have hh : h.comp (algebraMap A K) = j := IsLocalization.lift_comp hu
  refine ⟨h,IsLocalization.ringHom_ext (nonZeroDivisors A) ?_,hh⟩
  rw [RingHom.comp_assoc,hh,he]

theorem geo_domain_cover_away {A : Type u} [CommRing A] [Nontrivial A]
    {a : A} (ha : a ∈ nonZeroDivisors A) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Nontrivial B) (i : A →+* B),
      Function.Injective i ∧ IsUnit (i a) := by
  have h : Submonoid.powers a ≤ nonZeroDivisors A := by
    rintro _ ⟨n,rfl⟩
    exact (nonZeroDivisors A).pow_mem ha n
  let B := Localization.Away a
  have hi := IsLocalization.injective B h
  exact ⟨B,_,hi.nontrivial,_,hi,IsLocalization.Away.algebraMap_isUnit a⟩

end
end Bogomolov