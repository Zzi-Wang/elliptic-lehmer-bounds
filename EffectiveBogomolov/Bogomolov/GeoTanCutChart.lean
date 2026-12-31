import Bogomolov.GeoTanNormalEval
import Bogomolov.ArithSatCriterion

/-! The affine Nullstellensatz on a prime chart of a projective
section, and passage to the whole section after cancellation. -/
namespace Bogomolov
open Set MvPolynomial
noncomputable section
variable {I F A B : Type*} [Field F] [IsAlgClosed F] [Finite I]
    [CommRing B] [Algebra F B] {P : A → I → F} {S : Set A}
    {v : I → B} {f : MvPolynomial I F} {d : ℕ}

theorem geo_chart_avoid (hc : projectivelyClosed P) (hs : @IsClosed _ (zariski P) S)
    (hv : Algebra.adjoin F (range v) = ⊤) {j : I} (hj : v j = 1)
    (hz : ∀ p ∈ equations (fun x : S => P x), aeval v p = 0)
    (hf : f.IsHomogeneous d) (hpr : Prime (aeval v f))
    {p : MvPolynomial I F} {e : ℕ} (hp : p.IsHomogeneous e) (hn : ¬ aeval v f ∣ aeval v p) :
    ∃ x ∈ S, eval (P x) f = 0 ∧ eval (P x) p ≠ 0 := by
  rw [Algebra.adjoin_range_eq_range_aeval,AlgHom.range_eq_top] at hv
  have _ := Algebra.FiniteType.of_surjective _ hv
  let U := Ideal.span {aeval v f}
  have _ : U.IsPrime := (Ideal.span_singleton_prime hpr.ne_zero).mpr hpr
  let π := Ideal.Quotient.mkₐ F U
  have hn' : π (aeval v p) ≠ 0 := fun h => hn (Ideal.mem_span_singleton.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp h))
  obtain ⟨χ,hχ⟩ := geo_avoid_one F hn'
  let g := χ.comp π
  have he (q : MvPolynomial I F) : g (aeval v q) = eval (g ∘ v) q := by
    rw [comp_aeval_apply,aeval_eq_eval]
    rfl
  have hne : g ∘ v ≠ 0 := by
    intro h
    have h₁ := congrFun h j
    simp [hj] at h₁
  obtain ⟨x,c,hc',heq⟩ := closed_locus hc hs _ hne fun q hq =>
    by rw [← he,hz _ hq,map_zero]
  refine ⟨x,x.prop,?_,?_⟩
  · have hf' : π (aeval v f) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (mem_singleton _))
    have h : g (aeval v f) = 0 := by simp [g,hf']
    rw [he,heq,hf.eval_smul] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hc')
  · change g (aeval v p) ≠ 0 at hχ
    rw [he,heq,hp.eval_smul] at hχ
    exact right_ne_zero_of_mul hχ

omit [IsAlgClosed F] [Finite I] in
theorem geo_cut_zero_of_cancel (hn : ∀ x, P x ≠ 0) {p : MvPolynomial I F}
    (h : ∀ i : I, ∃ n : ℕ, X i ^ n * p ∈ locusIdeal P S ⊔ Ideal.span {f})
    {x : A} (hx : x ∈ S) (hf : eval (P x) f = 0) : eval (P x) p = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (hn x)
  obtain ⟨n,hp⟩ := h i
  have h₀ : locusIdeal P S ⊔ Ideal.span {f} ≤ RingHom.ker (eval (P x)) :=
    sup_le (fun _ ha => locus_eval P ha hx) (Ideal.span_le.mpr (singleton_subset_iff.mpr hf))
  have hz : eval (P x) (X i ^ n * p) = 0 := h₀ hp
  rw [map_mul,map_pow,eval_X] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hi)

theorem geo_prime_chart_cut (hc : projectivelyClosed P) (hn : ∀ x, P x ≠ 0)
    (hs : @IsClosed _ (zariski P) S)
    (hv : Algebra.adjoin F (range v) = ⊤) {j : I} (hj : v j = 1)
    (hz : ∀ p ∈ equations (fun x : S => P x), aeval v p = 0)
    (hf : f.IsHomogeneous d) (hpr : Prime (aeval v f))
    (hcancel : ∀ p : MvPolynomial I F, ∀ e : ℕ, p.IsHomogeneous e →
      aeval v f ∣ aeval v p → ∀ i : I, ∃ n : ℕ, X i ^ n * p ∈ locusIdeal P S ⊔ Ideal.span {f}) :
    let T := {x ∈ S | eval (P x) f = 0}
    (∃ x ∈ S, eval (P x) f ≠ 0) ∧
    @IsClosed _ (zariski P) T ∧ @IsIrreducible _ (zariski P) T ∧
    GradedSaturation (locusIdeal P S ⊔ Ideal.span {f}) (locusIdeal P T) := by
  let _ := zariski P
  intro T
  have havoid := fun {p : MvPolynomial I F} {e : ℕ} (hp : p.IsHomogeneous e) =>
    geo_chart_avoid hc hs hv hj hz hf hpr hp
  refine ⟨?_,?_,⟨?_,?_⟩,?_⟩
  · by_contra! h
    exact hpr.ne_zero (hz f ⟨⟨d,hf⟩,fun x => h x x.prop⟩)
  · have h := (basic_open P hf).isClosed_compl
    simp only [compl_ofPred,not_not] at h
    exact hs.inter h
  · obtain ⟨x,hx,he,_⟩ := havoid (isHomogeneous_one I F) (by
      rw [map_one,← isUnit_iff_dvd_one]; exact hpr.not_isUnit)
    exact ⟨x,hx,he⟩
  · intro U V hU hV hu hw
    obtain ⟨x,⟨hx,hfx⟩,hux⟩ := hu
    obtain ⟨y,⟨hy,hfy⟩,hvy⟩ := hw
    obtain ⟨a,p,hp,hpx,hpU⟩ := hU x hux
    obtain ⟨b,q,hq,hqy,hqV⟩ := hV y hvy
    have h : ¬ aeval v f ∣ aeval v (p*q) := by
      rw [map_mul]
      intro hd
      rcases hpr.dvd_or_dvd hd with hd | hd
      · exact hpx (geo_cut_zero_of_cancel hn (hcancel p a hp hd) hx hfx)
      · exact hqy (geo_cut_zero_of_cancel hn (hcancel q b hq hd) hy hfy)
    obtain ⟨z,hz,hfz,hz'⟩ := havoid (hp.mul hq) h
    rw [map_mul] at hz'
    exact ⟨z,⟨hz,hfz⟩,hpU z (left_ne_zero_of_mul hz'),hqV z (right_ne_zero_of_mul hz')⟩
  · have ht : T ⊆ S := fun _ h => h.1
    refine gradedSaturation_of_generators (sup_le (locus_antitone P ht)
      (Ideal.span_le.mpr (singleton_subset_iff.mpr (Ideal.subset_span ⟨⟨d,hf⟩,fun y => y.prop.2⟩)))) ?_
    rintro p ⟨⟨e,hp⟩,he⟩
    apply hcancel p e hp
    by_contra hd
    obtain ⟨z,hz,hfz,hz'⟩ := havoid hp hd
    exact hz' (he ⟨z,hz,hfz⟩)

end
end Bogomolov