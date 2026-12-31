import Bogomolov.GeoTanCutChart

/-! A general section cancels a fixed chart denominator on each
projective patch. This extends primality to the complete section
without any normality or Cohen–Macaulay hypothesis. -/
namespace Bogomolov
open Set MvPolynomial
noncomputable section
variable {I ι F R : Type*} [Field F] [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [Algebra F R] [Fintype ι] {v : ι → R} {b : R}

theorem geo_general_patch_cancel (hb : b ≠ 0) (x : R)
    (hx : ∃ t : ι, ∃ n : ℕ, v t = x ^ n) :
    GeoGeneral (fun c : ι → F => ∀ p : R, ∀ m : ℕ, geoCombination v c ∣ b^m * p →
      ∃ n : ℕ, geoCombination v c ∣ x^n * p) := by
  by_cases hx' : x = 0
  · exact geo_general_all fun _ _ _ _ => ⟨1,by simp [hx']⟩
  let B := Localization.Away x
  have hreg : Submonoid.powers x ≤ nonZeroDivisors R := by
    rintro _ ⟨n,rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hx')
  have _ := IsLocalization.isDomain_of_le_nonZeroDivisors B hreg
  have _ := IsLocalization.isNoetherianRing (Submonoid.powers x) B inferInstance
  let φ := IsScalarTower.toAlgHom F R B
  have hφ : Function.Injective φ := IsLocalization.injective B hreg
  have hb' : φ b ≠ 0 := fun h => hb (hφ (h.trans (map_zero φ).symm))
  obtain ⟨t,k,hk⟩ := hx
  have hu : IsUnit ((φ ∘ v) t) := by
    rw [Function.comp_apply,hk,map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit (S := B) x).pow k
  refine (geo_general_regular_combination (F := F) _ (φ b) hu).mono ?_
  intro c hc p m hm
  have he : geoCombination (φ ∘ v) c = φ (geoCombination v c) := by
    simp [geoCombination]
  rw [he] at hc
  have hd : φ (geoCombination v c) ∣ φ p :=
    ((hc.swap hb').pow m) _ (by rw [← map_pow,← map_mul]; exact map_dvd φ hm)
  obtain ⟨u,hu'⟩ := hd
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj x u
  change u * φ x ^ n = φ a at ha
  refine ⟨n,a,hφ ?_⟩
  rw [map_mul,map_pow,hu',map_mul,← ha]
  ring

theorem geo_general_patch_all [Finite I] (hb : b ≠ 0) (x : I → R)
    (hx : ∀ i, ∃ t : ι, ∃ n : ℕ, v t = x i ^ n) :
    GeoGeneral (fun c : ι → F => ∀ i : I, ∀ p : R, ∀ m : ℕ, geoCombination v c ∣ b^m * p →
      ∃ n : ℕ, geoCombination v c ∣ x i ^ n * p) :=
  geo_general_finite fun i => geo_general_patch_cancel hb (x i) (hx i)

theorem geo_quotient_dvd_mem {U : Ideal (MvPolynomial I F)} {f p : MvPolynomial I F}
    (h : Ideal.Quotient.mk U f ∣ Ideal.Quotient.mk U p) :
    p ∈ U ⊔ Ideal.span {f} := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_mul,Ideal.Quotient.eq] at hz
  have h₀ : p - f*q ∈ U ⊔ Ideal.span {f} := Ideal.mem_sup_left hz
  have h₁ : f*q ∈ U ⊔ Ideal.span {f} :=
    Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
  simpa using Ideal.add_mem _ h₀ h₁

end
end Bogomolov