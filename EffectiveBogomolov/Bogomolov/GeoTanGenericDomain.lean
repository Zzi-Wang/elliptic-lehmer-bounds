import Bogomolov.GeoTanGenericIncidence

/-! The generic hypersurface section is a domain. In dimension at
least two the section has a transcendental coordinate. This will
allow us to invert one coordinate difference in its tensor square. -/
namespace Bogomolov
open Set Module MvPolynomial
noncomputable section
variable {ι F K : Type*} [Field F] [Field K]

theorem geo_hyper_transcendental [Nontrivial ι] {p : MvPolynomial ι K}
    (hp : p.totalDegree ≠ 0) : ∃ j, Transcendental K (geoRoot p j) := by
  classical
  have hne : p.vars.Nonempty := Finset.ne_empty_iff_nonempty.mp
    (fun h => hp (totalDegree_eq_zero_iff_eq_C.mpr (vars_eq_empty_iff_eq_C.mp h)))
  obtain ⟨i,hi⟩ := hne
  obtain ⟨j,hj⟩ := exists_ne i
  refine ⟨j,transcendental_iff.mpr ?_⟩
  intro q hq
  let x : MvPolynomial ι K := X j
  have h₀ : MvPolynomial.degreeOf i (Polynomial.aeval x q) = 0 := by
    clear hq
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (by rw [hp,hq]; exact le_rfl))
    | monomial n a =>
      rw [Polynomial.aeval_monomial,MvPolynomial.algebraMap_eq]
      refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_)
      rw [degreeOf_C,zero_add]
      change MvPolynomial.degreeOf i ((X j : MvPolynomial ι K)^n) ≤ 0
      exact (degreeOf_pow_le _ _ _).trans_eq (by rw [degreeOf_X_of_ne hj.symm,mul_zero])
  have hm : Polynomial.aeval x q ∈ Ideal.span {p} := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    let π := Ideal.Quotient.mkₐ K (Ideal.span {p})
    exact (Polynomial.aeval_algHom_apply π x q).symm.trans hq
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hm
  apply transcendental_iff.mp (MvPolynomial.transcendental_X K j)
  by_contra hn
  have hn' : p*u ≠ 0 := hu ▸ hn
  rw [hu,degreeOf_mul_eq (left_ne_zero_of_mul hn') (right_ne_zero_of_mul hn')] at h₀
  exact (mem_vars_iff_degreeOf_ne_zero.mp hi) (by omega)

variable [Fintype ι] [Algebra (GeoHyperRing ι F) K] [IsFractionRing (GeoHyperRing ι F) K]

theorem geo_generic_domain [Infinite F] [Nonempty ι] {p : GeoHyperRing ι F}
    (hp : Irreducible p) : IsDomain (GeoHypersurface (geoGenericSection p K)) := by
  let h := geoGenericSection p K
  let R := GeoHypersurface h
  have _ : Nontrivial R := geoRoot_nontrivial
    (geoGenericSection_positive (geoHyper_nonconstant_of_irreducible hp) K)
  obtain ⟨B,hB,hd,r,b,y,hb,hy,hy'⟩ :=
    geo_generic_lift hp (algebraMap K R) (geoRoot h) (geoRoot_spec h)
  obtain ⟨f,hf,hf'⟩ := geoRoot_specialize b y hy'
  have he : r.comp f = RingHom.id R := by
    apply geoRoot_ext h
    · rw [RingHom.comp_assoc,hf,hb,RingHom.id_comp]
    · exact (congrArg (fun z => r ∘ z) hf').trans hy
  exact Function.Injective.isDomain f fun x y hxy => by
    have hh := congrArg r hxy
    change (r.comp f) x = (r.comp f) y at hh
    rwa [he] at hh

end
end Bogomolov