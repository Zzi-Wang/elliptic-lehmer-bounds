import Bogomolov.GeoTanGeneral
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

/-! A general affine linear combination containing a unit is
regular modulo any fixed principal ideal. This keeps special
fibres from acquiring torsion away from a chosen principal open. -/
namespace Bogomolov
open Set Module MvPolynomial
noncomputable section
variable {ι F A : Type*} [Fintype ι] [Field F] [CommRing A]

def GeoRegularMod (b x : A) : Prop := ∀ a, b ∣ x*a → b ∣ a

theorem geo_general_affine [Algebra F A] (v : ι → A) (z : A) (U : Submodule F A)
    {j : ι} (hj : v j ∉ U) :
    GeoGeneral (fun a : ι → F => z - geoCombination v a ∉ U) := by
  classical
  obtain ⟨φ,hφ,hker⟩ := Submodule.exists_le_ker_of_notMem hj
  let p : MvPolynomial ι F := C (φ z) - ∑ i, X i * C (φ (v i))
  have he (x : ι → F) : eval x p = φ (z - geoCombination v x) := by
    simp [p,geoCombination]
  have hne : p ≠ 0 := by
    intro h
    have h₁ := he (Pi.single j 1)
    have h₂ := he 0
    have h₃ : φ z = 0 := by simpa [h,geoCombination] using h₂.symm
    exact hφ (by simpa [h,geoCombination,Pi.single_apply,ite_smul,h₃] using h₁.symm)
  exact ⟨p,hne,fun x hx h => hx ((he x).trans (LinearMap.mem_ker.mp (hker h)))⟩

theorem geo_general_regular [Algebra F A] [IsNoetherianRing A]
    (v : ι → A) (z : A) {j : ι} (hj : IsUnit (v j)) :
    GeoGeneral (fun a : ι → F => z - geoCombination v a ∈ nonZeroDivisors A) := by
  have _ := (associatedPrimes.finite A A).to_subtype
  have h (U : associatedPrimes A A) :
      GeoGeneral (fun a : ι → F => z - geoCombination v a ∉ U.val) := by
    have hn : v j ∉ U.val := fun h => (inferInstance : U.val.IsPrime).ne_top'
      (Ideal.eq_top_of_isUnit_mem _ h hj)
    exact geo_general_affine v z (U.val.restrictScalars F) hn
  refine (geo_general_finite h).mono ?_
  intro a ha
  by_contra hn
  have hh : z - geoCombination v a ∈ (nonZeroDivisors A : Set A)ᶜ := hn
  rw [← biUnion_associatedPrimes_eq_compl_nonZeroDivisors] at hh
  obtain ⟨p,hp,h⟩ := mem_iUnion₂.mp hh
  exact ha ⟨p,hp⟩ h

theorem geo_general_regular_mod [Algebra F A] [IsNoetherianRing A]
    (v : ι → A) (z b : A) {j : ι} (hj : IsUnit (v j)) :
    GeoGeneral (fun a : ι → F => GeoRegularMod b (z - geoCombination v a)) := by
  let U := Ideal.span {b}
  let f := Ideal.Quotient.mkₐ F U
  have h := geo_general_regular (F := F) (f ∘ v) (f z) (j := j) (hj.map f)
  refine h.mono ?_
  intro a ha x hx
  have he : f (z-geoCombination v a) = f z - geoCombination (f ∘ v) a := by
    simp [geoCombination,map_sum]
  have hx' : f ((z - geoCombination v a)*x) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hx)
  rw [map_mul,he] at hx'
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
    ((mem_nonZeroDivisors_iff.mp ha).1 (f x) hx'))

theorem geo_general_regular_combination [Algebra F A] [IsNoetherianRing A]
    (v : ι → A) (b : A) {j : ι} (hj : IsUnit (v j)) :
    GeoGeneral (fun a : ι → F => GeoRegularMod b (geoCombination v a)) := by
  have h := geo_general_regular_mod (F := F) (fun i => -v i) 0 b (j := j) hj.neg
  exact h.mono fun a ha => by simpa [geoCombination,smul_neg] using ha

end
end Bogomolov