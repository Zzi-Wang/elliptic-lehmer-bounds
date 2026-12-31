import Bogomolov.ArithSeriesPower
import Bogomolov.ArithCurveComparison

/-! Interpolate all factors at once. The cost per factor is bounded
by the logarithm of the original rank and is independent of the total
tensor power and of the padding monomial. -/
namespace Bogomolov
open Module Finset
noncomputable section

variable {X I J F : Type*} [Field F]
    {P : X → I → F} {Q : X → J → F} {m : ℕ}
    {w : X → F} {p : (Fin m → I) → J} {s : Fin m → X → F}

def CoordinateFold (P : X → I → F) (Q : X → J → F) (m : ℕ)
    (w : X → F) (p : (Fin m → I) → J) :=
  ∀ x i, (∏ l, P x (i l))*w x = Q x (p i)

variable [Fintype I] [Fintype J]

omit [Fintype J] in
theorem CoordinateFold.interpolate (h : CoordinateFold P Q m w p)
    (hs : ∀ l, s l ∈ linearSeries P) (a : Fin m → MinorRows P) :
    (∏ l, chartMinor P (a l)) • ((∏ l, s l)*w) =
      ∑ t : Fin m → Fin (arithRank P),
        (∏ l, sectionCoordinates P (s l) (a l,t l)) •
          (fun x => Q x (p (fun l => a l (t l)))) := by
  funext x
  have he (l : Fin m) : chartMinor P (a l) * s l x =
      ∑ j, sectionCoordinates P (s l) (a l,j) * P x (a l j) := by
    have ht := congrFun (section_interpolate P (hs l) (a l)) x
    rw [Finset.sum_apply] at ht
    exact ht
  rw [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Finset.prod_apply,← mul_assoc,
    ← Finset.prod_mul_distrib]
  simp_rw [he]
  rw [Fintype.prod_sum,Finset.sum_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib,mul_assoc,h,Pi.smul_apply,smul_eq_mul]

theorem CoordinateFold.minors (h : CoordinateFold P Q m w p)
    (hs : ∀ l, s l ∈ linearSeries P) (a : Fin m → MinorRows P)
    (b : MinorRows Q) (j : Fin (arithRank Q)) :
    (∏ l, chartMinor P (a l)) * sectionCoordinates Q ((∏ l, s l)*w) (b,j) =
      ∑ t : Fin m → Fin (arithRank P),
        (∏ l, sectionCoordinates P (s l) (a l,t l)) *
          chartMinor Q (Function.update b j (p (fun l => a l (t l)))) := by
  have e := congrArg (sectionMinor Q b j) (h.interpolate hs a)
  simp only [map_smul,map_sum,smul_eq_mul,sectionMinor_coordinate] at e
  exact e

omit [Fintype I] [Fintype J] in
theorem arith_outer_nonzero {Y : Type*} [Fintype Y] {z : Y → I → F}
    (hz : ∀ i, z i ≠ 0) : (fun a : Y → I => ∏ i, z i (a i)) ≠ 0 := by
  choose a ha using fun i => Function.ne_iff.mp (hz i)
  exact Function.ne_iff.mpr ⟨a,Finset.prod_ne_zero_iff.mpr fun i _ => ha i⟩

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem CoordinateFold.slope (h : CoordinateFold P Q m w p)
    (hs : ∀ l, s l ∈ linearSeries P) (hn : ∀ l, s l ≠ 0)
    (hw : (∏ l, s l)*w ∈ linearSeries Q) (hz : (∏ l, s l)*w ≠ 0) :
    (∑ l, sectionSlope P (s l)) - m*Real.log (arithRank P) ≤
      sectionSlope Q ((∏ l, s l)*w) := by
  let D (a : Fin m → MinorRows P) := ∏ l, chartMinor P (a l)
  let S (a : Fin m → MinorRows P × Fin (arithRank P)) :=
    ∏ l, sectionCoordinates P (s l) (a l)
  have hD : D ≠ 0 := arith_outer_nonzero (z := fun _ : Fin m => chartMinor P)
    (fun _ => chartMinor_nonzero _)
  have hS : S ≠ 0 := arith_outer_nonzero (z := fun l => sectionCoordinates P (s l))
    (fun l => sectionCoordinates_nonzero _ (hs l) (hn l))
  let Z := (Fin m → MinorRows P) × (MinorRows Q × Fin (arithRank Q))
  let f (z : Z) (t : Fin m → Fin (arithRank P)) :=
    ((fun l => (z.1 l,t l)),Function.update z.2.1 z.2.2 (p (fun l => z.1 l (t l))))
  have he : (fun z => ∑ t, outerVector S (chartMinor Q) (f z t)) =
      outerVector D (sectionCoordinates Q ((∏ l, s l)*w)) :=
    funext fun z => (h.minors hs z.1 z.2.1 z.2.2).symm
  have h' := arith_height_sum (outerVector S (chartMinor Q)) f
  rw [he,outer_height hD (sectionCoordinates_nonzero _ hw hz),
    outer_height hS (chartMinor_nonzero Q),Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    Nat.cast_pow,Real.log_pow] at h'
  have hd : absHeight D = ∑ _l : Fin m, absHeight (chartMinor P) :=
    absHeight_outer (fun _ => chartMinor P) (fun _ => chartMinor_nonzero P)
  have ha : absHeight S = ∑ l, absHeight (sectionCoordinates P (s l)) :=
    absHeight_outer _ (fun l => sectionCoordinates_nonzero _ (hs l) (hn l))
  rw [hd,ha] at h'
  simp only [sectionSlope,sum_sub_distrib]
  linarith


omit [CharZero F] [Algebra.IsAlgebraic ℚ F] [Fintype I] in
theorem arith_fold_veronese (P : X → I → F) (n m k : ℕ) (u : Fin k → I) :
    CoordinateFold (seriesPower P n) (seriesPower P (m*n+k)) m
      (fun x => seriesPower P k x u)
      (fun i => Fin.append (flattenMonomial I m n i) u) := by
  intro x i
  have h := seriesPower_prod P (m*n) k x (flattenMonomial I m n i) u
  rw [← seriesPower_flatten] at h
  exact h

theorem smallSeries_power_product (P : X → I → F) (n m k : ℕ) (a : ℝ) :
    (smallSeries (seriesPower P n) a)^m * (linearSeries P)^k ≤
      smallSeries (seriesPower P (m*n+k)) (m*(a-Real.log (powerRank P n))) := by
  let V := seriesPower P n
  let U := seriesPower P (m*n+k)
  let S := {s | s ∈ linearSeries V ∧ s ≠ 0 ∧ a ≤ sectionSlope V s}
  change (Submodule.span F S)^m * (linearSeries P)^k ≤ _
  rw [← linearSeries_pow P k,Submodule.span_pow]
  unfold linearSeries
  rw [Submodule.span_mul_span,Submodule.span_le]
  rintro _ ⟨y,hy,_,⟨u,rfl⟩,rfl⟩
  obtain ⟨s,hs,rfl⟩ := Set.mem_pow_iff_prod.mp hy
  let w (x : X) := seriesPower P k x u
  change (∏ i, s i) * w ∈ smallSeries U (m*(a-Real.log (powerRank P n)))
  by_cases hz : (∏ i, s i)*w = 0
  · rw [hz];exact Submodule.zero_mem _
  have hw : w ∈ (linearSeries P)^k := by
    rw [← linearSeries_pow]
    exact coordinate_section _ _
  have ht : (∏ i, s i)*w ∈ linearSeries U := by
    unfold U
    rw [linearSeries_pow,pow_add,Nat.mul_comm m n,pow_mul,← linearSeries_pow P n]
    have he := series_power_prod_mem (M := linearSeries V) (f := s) Finset.univ
      (fun i _ => (hs i).1)
    rw [card_univ,Fintype.card_fin] at he
    exact Submodule.mul_mem_mul he hw
  refine Submodule.subset_span ⟨ht,hz,?_⟩
  apply le_trans _ ((arith_fold_veronese P n m k u).slope (s := s)
    (fun i => (hs i).1) (fun i => (hs i).2.1) ht hz)
  rw [mul_sub]
  exact sub_le_sub (by simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (sum_le_sum (s := Finset.univ) fun i _ => (hs i).2.2)) le_rfl

end
end Bogomolov
