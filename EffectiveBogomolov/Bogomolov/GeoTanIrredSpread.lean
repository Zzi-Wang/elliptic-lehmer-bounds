import Bogomolov.GeoTanBoundedGerm

/-! Spreading out irreducibility using the finite degree bound for
both factors. No bound for general ideal membership is required. -/
namespace Bogomolov
open Set Filter Module MvPolynomial
noncomputable section
variable {ι J Y F : Type*} [Field F] {l : Ultrafilter Y}

theorem geoGermPoly_nonunit {p : MvPolynomial ι (GeoGerm l F)}
    {f : Y → MvPolynomial ι F} (he : geoGermPoly l p = Germ.ofFun f)
    (hp : Irreducible p) :
    ∀ᶠ y in (l : Filter Y), f y ≠ 0 ∧ ¬ IsUnit (f y) := by
  classical
  have h : ∃ m, m ≠ 0 ∧ p.coeff m ≠ 0 := by
    by_contra! hn
    have he' : p = C (p.coeff 0) := by
      ext m
      by_cases hm : m = 0 <;> simp [coeff_C,hm,hn]
    apply hp.not_isUnit
    have hx : p.coeff 0 ≠ 0 := by
      intro h
      exact hp.ne_zero (he'.trans (by rw [h,map_zero]))
    exact he'.symm ▸ (isUnit_iff_ne_zero.mpr hx).map C
  obtain ⟨m,hm,hc⟩ := h
  have h₁ : Germ.ofFun (l := (l : Filter Y)) (fun y => (f y).coeff m) ≠ 0 := by
    have h' := geoGermPoly_coeff p m
    rw [he] at h'
    exact fun hn => hc (h'.symm.trans hn)
  filter_upwards [(geo_germ_nonzero _).mp h₁] with y hy
  refine ⟨fun h' => hy (by simp [h']),fun hu => ?_⟩
  have he' := totalDegree_eq_zero_iff_eq_C.mp (isUnit_iff_totalDegree_of_isReduced.mp hu).2
  exact hy ((congrArg (fun p : MvPolynomial ι F => p.coeff m) he').trans
    ((coeff_C _ _).trans (ite_eq_right hm)))

theorem geoGermPoly_irreducible [Finite ι] {p : MvPolynomial ι (GeoGerm l F)}
    {f : Y → MvPolynomial ι F} {m : ℕ} (hm : ∀ y, (f y).totalDegree ≤ m)
    (he : geoGermPoly l p = Germ.ofFun f) (hp : Irreducible p) :
    ∀ᶠ y in (l : Filter Y), Irreducible (f y) := by
  classical
  by_contra hn
  have hh : ∀ᶠ y in (l : Filter Y), ∃ a b, f y = a*b ∧ ¬IsUnit a ∧ ¬IsUnit b ∧
      a.totalDegree ≤ m ∧ b.totalDegree ≤ m := by
    filter_upwards [geoGermPoly_nonunit he hp,Ultrafilter.eventually_not.mpr hn] with y hy hn'
    by_contra h
    apply hn'
    refine ⟨hy.2,fun a b hab => ?_⟩
    by_contra! h'
    have hz : a*b ≠ 0 := hab ▸ hy.1
    have hle := hm y
    rw [hab,totalDegree_mul_of_isDomain (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz)] at hle
    exact h ⟨a,b,hab,h'.1,h'.2,by omega,by omega⟩
  choose! a b h using fun y (hy : ∃ a b, f y = a*b ∧ ¬IsUnit a ∧ ¬IsUnit b ∧
    a.totalDegree ≤ m ∧ b.totalDegree ≤ m) => hy
  have h' := hh.mono h
  obtain ⟨u,hu⟩ := geoGermPoly_lift a (h'.mono fun _ h => h.2.2.2.1)
  obtain ⟨v,hv⟩ := geoGermPoly_lift b (h'.mono fun _ h => h.2.2.2.2)
  have hmul : p = u*v := by
    apply geoGermPoly_injective
    rw [map_mul,he,hu,hv]
    exact Germ.coe_eq.mpr (h'.mono fun _ h => h.1)
  rcases hp.isUnit_or_isUnit hmul with h|h
  · obtain ⟨y,hy,hs⟩ := (h'.and (geo_germ_units (hu ▸ h.map (geoGermPoly l)))).exists
    exact hy.2.1 hs
  · obtain ⟨y,hy,hs⟩ := (h'.and (geo_germ_units (hv ▸ h.map (geoGermPoly l)))).exists
    exact hy.2.2.1 hs

end
end Bogomolov