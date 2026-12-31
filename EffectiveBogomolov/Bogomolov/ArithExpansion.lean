import Bogomolov.ArithSeriesPower

/-! Sparse linear changes of projective coordinates. Their cost on a
section is controlled by the coefficient height, the number of terms
per output coordinate, and the rank of the smaller series. -/
namespace Bogomolov
open Module
noncomputable section
variable {X I J T F : Type*} [Field F] [Fintype T]
    {P : X → I → F} {Q : X → J → F} {a : I × T → F} {u : I → T → J}

def ProjectiveExpansion (P : X → I → F) (Q : X → J → F)
    (a : I × T → F) (u : I → T → J) : Prop :=
  ∀ x i, P x i = ∑ t, a (i,t) * Q x (u i t)

theorem ProjectiveExpansion.coordinate (h : ProjectiveExpansion P Q a u) (i : I) :
    (fun x => P x i) = ∑ t, a (i,t) • (fun x => Q x (u i t)) := by
  funext x
  rw [Finset.sum_apply]
  exact h x i

theorem ProjectiveExpansion.coeff_ne [Nonempty X] (h : ProjectiveExpansion P Q a u)
    (hp : ∀ x, P x ≠ 0) : a ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  intro ha
  apply hp x
  funext i
  simp [h x i,ha]

theorem ProjectiveExpansion.series_le (h : ProjectiveExpansion P Q a u) :
    linearSeries P ≤ linearSeries Q := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change (fun x => P x i) ∈ linearSeries Q
  rw [h.coordinate]
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (coordinate_section _ _)

def expansionPower (a : I × T → F) (n : ℕ) (b : (Fin n → I) × (Fin n → T)) :=
  ∏ i, a (b.1 i,b.2 i)

theorem ProjectiveExpansion.power (h : ProjectiveExpansion P Q a u) (n : ℕ) :
    ProjectiveExpansion (seriesPower P n) (seriesPower Q n) (expansionPower a n)
      (fun i t j => u (i j) (t j)) := by
  intro x i
  unfold seriesPower veronese expansionPower
  simp_rw [h x]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib

variable [Fintype I] [Fintype J]

theorem ProjectiveExpansion.rank_le (h : ProjectiveExpansion P Q a u) :
    arithRank P ≤ arithRank Q := by
  have := linearSeries_finite Q
  rw [← linearSeries_rank,← linearSeries_rank]
  exact Submodule.finrank_mono h.series_le

theorem ProjectiveExpansion.minor (h : ProjectiveExpansion P Q a u)
    {s : X → F} (hs : s ∈ linearSeries P)
    (b : MinorRows P) (c : MinorRows Q) (l : Fin (arithRank Q)) :
    chartMinor P b * sectionCoordinates Q s (c,l) =
      ∑ p : Fin (arithRank P) × T, (sectionCoordinates P s (b,p.1) * a (b p.1,p.2)) *
        chartMinor Q (Function.update c l (u (b p.1) p.2)) := by
  have he := congrArg (sectionMinor Q c l) (section_interpolate P hs b)
  rw [map_smul,map_sum] at he
  rw [Fintype.sum_prod_type]
  refine he.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul,smul_eq_mul,h.coordinate,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,smul_eq_mul,sectionMinor_coordinate,mul_assoc]

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

omit [Fintype T] [Fintype I] [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem expansionPower_formula (a : I × T → F) (n : ℕ) :
    expansionPower a n = (fun p : Fin n → I × T => ∏ i, a (p i)) ∘
      (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => I) (fun _ => T)).symm := rfl

theorem expansionPower_height (ha : a ≠ 0) (n : ℕ) :
    absHeight (expansionPower a n) = n * absHeight a := by
  rw [expansionPower_formula,absHeight_reindex,absHeight_tensor _ ha]

theorem ProjectiveExpansion.slope (h : ProjectiveExpansion P Q a u) (ha : a ≠ 0)
    {s : X → F} (hs : s ∈ linearSeries P) (hn : s ≠ 0) :
    sectionSlope P s ≤ sectionSlope Q s + absHeight a +
      Real.log (arithRank P * Fintype.card T) := by
  have hs₀ := sectionCoordinates_nonzero P hs hn
  have hs₁ := sectionCoordinates_nonzero Q (h.series_le hs) hn
  let B := outerVector (outerVector (sectionCoordinates P s) a) (chartMinor Q)
  let f (z : MinorRows P × (MinorRows Q × Fin (arithRank Q)))
      (p : Fin (arithRank P) × T) :=
    (((z.1,p.1),(z.1 p.1,p.2)),Function.update z.2.1 z.2.2 (u (z.1 p.1) p.2))
  have he : (fun z => ∑ p, B (f z p)) =
      outerVector (chartMinor P) (sectionCoordinates Q s) :=
    funext fun z => (h.minor hs z.1 z.2.1 z.2.2).symm
  have ht := arith_height_sum B f
  rw [he,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at ht
  unfold B at ht
  rw [outer_height (chartMinor_nonzero P) hs₁,
    outer_height (outerVector_ne hs₀ ha) (chartMinor_nonzero Q),outer_height hs₀ ha] at ht
  unfold sectionSlope
  linarith


theorem ProjectiveExpansion.small_le (h : ProjectiveExpansion P Q a u) (ha : a ≠ 0) (t : ℝ) :
    smallSeries P t ≤
      smallSeries Q (t - (absHeight a + Real.log (arithRank P * Fintype.card T))) := by
  apply Submodule.span_le.mpr
  intro s hs
  refine Submodule.subset_span ⟨h.series_le hs.1,hs.2.1,?_⟩
  have ht := hs.2.2.trans (h.slope ha hs.1 hs.2.1)
  linarith

theorem ProjectiveExpansion.maximum (h : ProjectiveExpansion P Q a u) (ha : a ≠ 0)
    {k : ℕ} (hk : k < arithRank P) :
    seriesMaximum P k ≤ seriesMaximum Q k +
      (absHeight a + Real.log (arithRank P * Fintype.card T)) := by
  apply csSup_le (seriesThresholds_nonempty _ hk)
  intro t ht
  rw [← sub_le_iff_le_add]
  apply le_csSup (seriesThresholds_bdd _ _)
  have := smallSeries_finite Q (t - (absHeight a + Real.log (arithRank P * Fintype.card T)))
  exact lt_of_lt_of_le ht (Submodule.finrank_mono (h.small_le ha t))

theorem ProjectiveExpansion.degree (h : ProjectiveExpansion P Q a u) (ha : a ≠ 0) :
    seriesDegree P ≤ seriesDegree Q +
      arithRank P * (absHeight a + Real.log (arithRank P * Fintype.card T)) := by
  have hh := Finset.sum_le_sum (s := Finset.range (arithRank P))
    fun _ hi => h.maximum ha (Finset.mem_range.mp hi)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hh
  refine hh.trans (add_le_add ?_ le_rfl)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h.rank_le)
    (fun _ hi _ => seriesMaximum_nonneg _ (Finset.mem_range.mp hi))

theorem ProjectiveExpansion.average (h : ProjectiveExpansion P Q a u) (ha : a ≠ 0)
    (hp : 0 < arithRank P) (hr : arithRank P = arithRank Q) :
    averageSlope P ≤ averageSlope Q + (absHeight a + Real.log (arithRank P * Fintype.card T)) := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp)
  rw [mul_add,averageSlope_sum P hp,show (arithRank P:ℝ) * averageSlope Q = seriesDegree Q by
    rw [hr,averageSlope_sum Q (hp.trans_eq hr)]]
  exact h.degree ha

theorem arith_unit_height (I F : Type*) [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] [Finite I] : absHeight (1 : I → F) = 0 := by
  have h := absHeight_pow (1 : I → F) 0
  rwa [pow_zero,Nat.cast_zero,zero_mul] at h

end
end Bogomolov
