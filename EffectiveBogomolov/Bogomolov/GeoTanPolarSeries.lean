import Bogomolov.GeoTanCutCancel

/-! A sparse family containing the pure powers and their first
polarizations generates every affine coordinate chart. -/
namespace Bogomolov
open Set MvPolynomial
noncomputable section
variable {I ι F B : Type*} [Field F] [CommRing B] [Algebra F B]
    {s : ι → MvPolynomial I F} {d : ℕ}

theorem geo_polar_affine {v : I → B} {j : I} (hv : Algebra.adjoin F (range v) = ⊤)
    (hj : v j = 1) (h : ∀ i k, ∃ t, s t = X i * X k ^ d) :
    Algebra.adjoin F (range (aeval v ∘ s)) = ⊤ ∧ ∃ t, aeval v (s t) = 1 := by
  have he (i) : ∃ t, aeval v (s t) = v i := by
    obtain ⟨t,ht⟩ := h i j
    exact ⟨t,by simp [ht,hj]⟩
  refine ⟨?_,(he j).imp fun _ ht => ht.trans hj⟩
  apply top_unique
  rw [← hv]
  exact Algebra.adjoin_mono (range_subset_iff.mpr he)

theorem geo_polar_powers (v : I → B) (h : ∀ i k, ∃ t, s t = X i * X k ^ d) :
    ∀ i, ∃ t, ∃ n : ℕ, (aeval v ∘ s) t = v i ^ n := by
  intro i
  obtain ⟨t,ht⟩ := h i i
  exact ⟨t,d+1,by simp [ht,pow_succ']⟩

theorem geo_form_combination [Fintype ι] (h : ∀ i, (s i).IsHomogeneous d) (c : ι → F) :
    (geoCombination s c).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun i _ => (homogeneousSubmodule I F d).smul_mem (c i) (h i)

theorem geo_form_combination_eval [Fintype ι] (v : I → B) (s : ι → MvPolynomial I F)
    (c : ι → F) : aeval v (geoCombination s c) = geoCombination (aeval v ∘ s) c := by
  simp [geoCombination]

theorem geo_bertini_polar [IsDomain B] [Fintype ι] [IsAlgClosed F] [CharZero F]
    {v : I → B} {j : I} (hv : Algebra.adjoin F (range v) = ⊤)
    (hj : v j = 1) (h : ∀ i k, ∃ t, s t = X i * X k ^ d)
    {w : Fin 2 → B} (hw : AlgebraicIndependent F w)
    {P : (ι → F) → Prop} (hP : GeoGeneral P) (C : ι → Set F) (hC : ∀ t, (C t).Infinite) :
    ∃ c : ι → F, (∀ t, c t ∈ C t) ∧ P c ∧ Prime (aeval v (geoCombination s c)) := by
  obtain ⟨hg,t,ht⟩ := geo_polar_affine hv hj h
  obtain ⟨c,hc,hP',hp⟩ := geo_affine_bertini hg (i := t) ht hw hP C hC
  exact ⟨c,hc,hP',by rw [geo_form_combination_eval]; exact hp⟩

theorem geoCoord_aeval (U : Ideal (MvPolynomial I F)) (f : MvPolynomial I F) :
    aeval (geoCoord U) f = Ideal.Quotient.mk U f := by
  have h : aeval (geoCoord U) = Ideal.Quotient.mkₐ F U := by
    ext i
    simp [geoCoord]
  rw [h]
  rfl

end
end Bogomolov