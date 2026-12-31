import Bogomolov.ArithMinima

/-! A product inequality for successive maxima. The dimension step
uses irreducibility only through nonvanishing of products of sections. -/
namespace Bogomolov
open Module Set
noncomputable section
variable {X I J K F : Type*} [Field F]
    {P : X → I → F} {Q : X → J → F} {R : X → K → F} {u : I → J → K}

def SeriesDomain (P : X → I → F) (Q : X → J → F) : Prop :=
  ∀ s ∈ linearSeries P, ∀ t ∈ linearSeries Q, s ≠ 0 → t ≠ 0 → s*t ≠ 0

variable [Fintype I] [Fintype J] [Fintype K]

theorem SectionProduct.rank (hu : SectionProduct P Q R u)
    (hd : SeriesDomain P Q) (hp : 0 < arithRank P) (hq : 0 < arithRank Q) :
    arithRank P + arithRank Q ≤ arithRank R + 1 := by
  have := linearSeries_finite P
  have := linearSeries_finite R
  rw [← linearSeries_rank] at hp hq
  rw [← linearSeries_rank,← linearSeries_rank,← linearSeries_rank]
  exact hopf_dimension _ _ _ hp hq (fun _ hs _ ht => hu.mul_mem hs ht) hd

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem SectionProduct.small_mul (hu : SectionProduct P Q R u)
    {a b : ℝ} {s t : X → F} (hs : s ∈ smallSeries P a) (ht : t ∈ smallSeries Q b) :
    s*t ∈ smallSeries R (a+b - Real.log (arithRank P * arithRank Q)) := by
  induction hs, ht using Submodule.span_induction₂ with
  | mem_mem s t hs ht =>
    by_cases h : s*t = 0
    · rw [h]; exact Submodule.zero_mem _
    exact Submodule.subset_span ⟨hu.mul_mem hs.1 ht.1,h,
      (sub_le_sub (add_le_add hs.2.2 ht.2.2) le_rfl).trans (hu.slope hs.1 ht.1 h)⟩
  | zero_left _ _ => rw [zero_mul];exact Submodule.zero_mem _
  | zero_right _ _ => rw [mul_zero];exact Submodule.zero_mem _
  | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_mul];exact Submodule.add_mem _ h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ => rw [mul_add];exact Submodule.add_mem _ h₁ h₂
  | smul_left c _ _ _ _ h => rw [smul_mul_assoc];exact Submodule.smul_mem _ c h
  | smul_right c _ _ _ _ h => rw [mul_smul_comm];exact Submodule.smul_mem _ c h

theorem SectionProduct.small_rank (hu : SectionProduct P Q R u) (hd : SeriesDomain P Q)
    {a b : ℝ} (ha : 0 < finrank F (smallSeries P a)) (hb : 0 < finrank F (smallSeries Q b)) :
    finrank F (smallSeries P a) + finrank F (smallSeries Q b) ≤
      finrank F (smallSeries R (a+b - Real.log (arithRank P * arithRank Q))) + 1 := by
  have := smallSeries_finite P a
  have := smallSeries_finite R (a+b - Real.log (arithRank P * arithRank Q))
  exact hopf_dimension _ _ _ ha hb (fun _ hs _ ht => hu.small_mul hs ht)
    (fun s hs t ht => hd s (smallSeries_le _ _ hs) t (smallSeries_le _ _ ht))

theorem SectionProduct.maximum (hu : SectionProduct P Q R u)
    (hd : SeriesDomain P Q) {k l : ℕ} (hk : k < arithRank P) (hl : l < arithRank Q) :
    seriesMaximum P k + seriesMaximum Q l - Real.log (arithRank P * arithRank Q) ≤
      seriesMaximum R (k+l) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let a := seriesMaximum P k - ε/2
  let b := seriesMaximum Q l - ε/2
  have ha : k < finrank F (smallSeries P a) :=
    seriesMaximum_lt_rank P (sub_lt_self _ (half_pos hε)) hk
  have hb : l < finrank F (smallSeries Q b) :=
    seriesMaximum_lt_rank Q (sub_lt_self _ (half_pos hε)) hl
  have h := hu.small_rank hd ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt hb)
  have hm : a+b-Real.log (arithRank P * arithRank Q) ≤ seriesMaximum R (k+l) := by
    apply le_csSup (seriesThresholds_bdd _ _)
    change k+l < finrank F (smallSeries R _)
    omega
  unfold a b at hm
  linarith

end
end Bogomolov
