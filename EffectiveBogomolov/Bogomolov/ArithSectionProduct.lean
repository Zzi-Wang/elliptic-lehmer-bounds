import Bogomolov.ArithSectionSlope

/-! Multiplication of sections of arbitrary projective linear series.
The cost in logarithmic slope is at most the logarithm of the product
of the two ranks. The proof uses simultaneous Cramer expansions. -/
namespace Bogomolov
open Module Finset
noncomputable section
variable {X I J K F : Type*} [Field F] {P : X → I → F} {Q : X → J → F} {R : X → K → F}
    {u : I → J → K} {s t : X → F}

def SectionProduct (P : X → I → F) (Q : X → J → F) (R : X → K → F)
    (u : I → J → K) : Prop := ∀ x i j, P x i * Q x j = R x (u i j)

theorem SectionProduct.mul_mem (hu : SectionProduct P Q R u)
    (hs : s ∈ linearSeries P) (ht : t ∈ linearSeries Q) : s*t ∈ linearSeries R := by
  induction hs,ht using Submodule.span_induction₂ with
  | mem_mem a b ha hb =>
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨j,rfl⟩ := hb
    rw [show ((fun x => P x i) * (fun x => Q x j)) = (fun x => R x (u i j)) from
      funext fun x => hu x i j]
    exact coordinate_section _ _
  | zero_left _ _ => rw [zero_mul];exact (linearSeries R).zero_mem
  | zero_right _ _ => rw [mul_zero];exact (linearSeries R).zero_mem
  | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_mul];exact (linearSeries R).add_mem h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ => rw [mul_add];exact (linearSeries R).add_mem h₁ h₂
  | smul_left a _ _ _ _ h => rw [smul_mul_assoc];exact (linearSeries R).smul_mem a h
  | smul_right a _ _ _ _ h => rw [mul_smul_comm];exact (linearSeries R).smul_mem a h

variable [Fintype I] [Fintype J] [Fintype K]

omit [Fintype K] in
theorem SectionProduct.expand (hu : SectionProduct P Q R u)
    (hs : s ∈ linearSeries P) (ht : t ∈ linearSeries Q) (a : MinorRows P) (b : MinorRows Q) :
    (chartMinor P a * chartMinor Q b) • (s*t) =
      ∑ p : Fin (arithRank P) × Fin (arithRank Q),
        (sectionCoordinates P s (a,p.1) * sectionCoordinates Q t (b,p.2)) •
          (fun x => R x (u (a p.1) (b p.2))) := by
  rw [← smul_mul_smul_comm,section_interpolate P hs a,section_interpolate Q ht b,
    Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul_comm]
  exact congrArg (_ • ·) (funext fun x => hu x (a i) (b j))

theorem SectionProduct.minor_identity (hu : SectionProduct P Q R u)
    (hs : s ∈ linearSeries P) (ht : t ∈ linearSeries Q) (a : MinorRows P) (b : MinorRows Q)
    (c : MinorRows R) (l : Fin (arithRank R)) :
    (chartMinor P a * chartMinor Q b) * sectionCoordinates R (s*t) (c,l) =
      ∑ p : Fin (arithRank P) × Fin (arithRank Q),
        (sectionCoordinates P s (a,p.1) * sectionCoordinates Q t (b,p.2)) *
          chartMinor R (Function.update c l (u (a p.1) (b p.2))) := by
  have h := congrArg (sectionMinor R c l) (hu.expand hs ht a b)
  simp only [map_smul,map_sum,smul_eq_mul,sectionMinor_coordinate] at h
  exact h


variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem SectionProduct.slope (hu : SectionProduct P Q R u)
    (hs : s ∈ linearSeries P) (ht : t ∈ linearSeries Q) (hne : s*t ≠ 0) :
    sectionSlope P s + sectionSlope Q t - Real.log (arithRank P * arithRank Q) ≤
      sectionSlope R (s*t) := by
  have hs₀ := sectionCoordinates_nonzero P hs (left_ne_zero_of_mul hne)
  have ht₀ := sectionCoordinates_nonzero Q ht (right_ne_zero_of_mul hne)
  have hp₀ := sectionCoordinates_nonzero R (hu.mul_mem hs ht) hne
  let A := outerVector (outerVector (chartMinor P) (chartMinor Q)) (sectionCoordinates R (s*t))
  let B := outerVector (outerVector (sectionCoordinates P s) (sectionCoordinates Q t))
    (chartMinor R)
  let T := (MinorRows P × MinorRows Q) × (MinorRows R × Fin (arithRank R))
  let f (z : T) (p : Fin (arithRank P) × Fin (arithRank Q)) :=
    (((z.1.1,p.1),(z.1.2,p.2)),Function.update z.2.1 z.2.2 (u (z.1.1 p.1) (z.1.2 p.2)))
  have he : (fun z => ∑ p, B (f z p)) = A := by
    funext z
    exact (hu.minor_identity hs ht z.1.1 z.1.2 z.2.1 z.2.2).symm
  have h := arith_height_sum B f
  rw [he,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul] at h
  unfold A B at h
  rw [outer_height (outerVector_ne (chartMinor_nonzero P) (chartMinor_nonzero Q)) hp₀,
    outer_height (chartMinor_nonzero P) (chartMinor_nonzero Q),
    outer_height (outerVector_ne hs₀ ht₀) (chartMinor_nonzero R),outer_height hs₀ ht₀] at h
  unfold sectionSlope
  linarith

end
end Bogomolov
