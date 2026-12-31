import Bogomolov.GeoTanRegularMod

/-! Transferring a prime element along a birational inclusion.
Regularity modulo the common denominator rules out extra components
and embedded torsion on its zero set. -/
namespace Bogomolov
open Set Module
noncomputable section
variable {F A : Type*} [Field F] [CommRing A] [IsDomain A]

theorem GeoRegularMod.swap {b x : A} (h : GeoRegularMod b x) (hb : b ≠ 0) :
    GeoRegularMod x b := by
  rintro a ⟨u,hu⟩
  obtain ⟨v,rfl⟩ := h u ⟨a,hu.symm⟩
  rw [mul_left_comm x,mul_right_inj' hb] at hu
  exact ⟨v,hu⟩

omit [IsDomain A] in
theorem GeoRegularMod.pow {b x : A} (h : GeoRegularMod b x) (n : ℕ) :
    GeoRegularMod b (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact fun a ha => by rwa [one_mul] at ha
  | succ n ih =>
    intro a ha
    rw [pow_succ',mul_assoc] at ha
    exact ih _ (h _ ha)

variable [Algebra F A] (S : Subalgebra F A) {b x : S}

omit [IsDomain A] in
theorem geo_subalgebra_pull (hb : ∀ a : A, ∃ n : ℕ, b.val^n*a ∈ S)
    (h : GeoRegularMod x b) (a : S) (ha : x.val ∣ a.val) : x ∣ a := by
  obtain ⟨u,hu⟩ := ha
  obtain ⟨n,hn⟩ := hb u
  apply h.pow n
  refine ⟨⟨_,hn⟩,Subtype.ext ?_⟩
  change b.val^n*a.val = x.val*(b.val^n*u)
  rw [hu,mul_left_comm]

theorem geo_prime_transfer (hb : b ≠ 0) (hg : ∀ a : A, ∃ n : ℕ, b.val^n*a ∈ S)
    (hp : Prime x) (hA : GeoRegularMod b.val x.val) (hS : GeoRegularMod b x) :
    Prime x.val := by
  have hb' : b.val ≠ 0 := fun h => hb (Subtype.ext h)
  have ha := hA.swap hb'
  have hs := hS.swap hb
  refine ⟨fun h => hp.ne_zero (Subtype.ext h),fun hu => ?_,fun u v huv => ?_⟩
  · exact hp.not_isUnit (isUnit_of_dvd_one (geo_subalgebra_pull S hg hs 1 hu.dvd))
  · obtain ⟨m,hm⟩ := hg u
    obtain ⟨n,hn⟩ := hg v
    let y : S := ⟨_,hm⟩
    let z : S := ⟨_,hn⟩
    have hd : x.val ∣ (y*z).val := by
      change x.val ∣ b.val^m*u*(b.val^n*v)
      rw [mul_mul_mul_comm]
      exact dvd_mul_of_dvd_right huv _
    have h := hp.dvd_or_dvd (geo_subalgebra_pull S hg hs (y*z) hd)
    rcases h with h|h
    · left
      apply ha.pow m
      exact map_dvd S.val h
    · right
      apply ha.pow n
      exact map_dvd S.val h

end
end Bogomolov