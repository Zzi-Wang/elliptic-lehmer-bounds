import Bogomolov.ArithFiniteMap
import Bogomolov.ArithSlopesReplication

/-! Pulling the filtration up through a finite homogeneous projection.
The multiplicity is accounted for by the free monomial block. -/
namespace Bogomolov
open Module Filter Finset Real
noncomputable section

variable {X I J T F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    [Fintype I] [Fintype J] [Fintype T]
    {P : X → I → F} {Q : X → J → F} {N d : ℕ}
    {s : Finset (Fin N → J)} {A : I × T → F} {u : I → T → Fin d → J}

def expansionCost (P : X → I → F) (Q : X → J → F) (A : I × T → F) (d n : ℕ) :=
  n * (absHeight A + log (Fintype.card T)) +
    log (powerRank P n) + log (powerRank Q (n*d))

theorem ProjectiveExpansion.block_rank [Nonempty X]
    (h : ProjectiveExpansion P (seriesPower Q d) A u) (hp : ∀ x, P x ≠ 0)
    (hs : FreeBlock (linearSeries P) (monomialColumns Q N) s) (n : ℕ) (a : ℝ) :
    s.card * finrank F (smallSeries (seriesPower P n) a) ≤
      finrank F (smallSeries (seriesPower Q (n*d+N)) (a-expansionCost P Q A d n)) := by
  have hA := h.coeff_ne hp
  have hT : Nonempty T := by
    obtain ⟨⟨_,t⟩,_⟩ := Function.ne_iff.mp hA
    exact ⟨t⟩
  have h₁ := (h.graded n).small_le ((h.graded n).coeff_ne
    (fun x => veronese_ne n (hp x))) a
  rw [expansionPower_height hA,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    Real.log_mul (Nat.cast_ne_zero.mpr
      (show arithRank (seriesPower P n) ≠ 0 from (powerRank_pos hp n).ne'))
      (by positivity),Real.log_pow] at h₁
  let t := a - (n*absHeight A + (log (powerRank P n) + n*log (Fintype.card T)))
  have h₂ := smallSeries_power_product Q (n*d) 1 N t
  rw [pow_one,one_mul,Nat.cast_one,one_mul,
    show t-log (powerRank Q (n*d)) = a-expansionCost P Q A d n by
      unfold t expansionCost;ring] at h₂
  have h₃ : multiplierSpace (monomialColumns Q N) s ≤ (linearSeries Q)^N := by
    rw [← monomialColumns_span]
    exact Submodule.span_mono (Set.image_subset_range _ _)
  have hl : smallSeries (seriesPower P n) a ≤ (linearSeries P)^n := by
    rw [← linearSeries_pow]
    exact smallSeries_le _ _
  have := smallSeries_finite (seriesPower P n) a
  have := smallSeries_finite (seriesPower Q (n*d+N)) (a-expansionCost P Q A d n)
  rw [← hs.rank hl,mul_comm]
  exact Submodule.finrank_mono (le_trans
    (Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul (h₁ hx) (h₃ hy)) h₂)

theorem ProjectiveExpansion.block_degree [Nonempty X]
    (h : ProjectiveExpansion P (seriesPower Q d) A u) (hp : ∀ x, P x ≠ 0)
    (hs : FreeBlock (linearSeries P) (monomialColumns Q N) s) (n : ℕ) :
    (s.card:ℝ) * (seriesDegree (seriesPower P n) - powerRank P n * expansionCost P Q A d n) ≤
      seriesDegree (seriesPower Q (n*d+N)) := by
  let L := expansionCost P Q A d n
  let f := seriesPower P n
  let g := seriesPower Q (n*d+N)
  let x (i : ℕ) := seriesMaximum f i - L
  let y := seriesMaximum g
  let H := grassHeight (Submodule.span F (Set.range f)) + |L|
  have hx (i : ℕ) (hi : i < arithRank f) : x i ≤ H :=
    add_le_add (seriesMaximum_bound _ hi (fun _ _ _ => sectionSlope_zero_bound _ _))
      (neg_le_abs L)
  have hy (i : ℕ) (hi : i < arithRank g) : 0 ≤ y i := seriesMaximum_nonneg g hi
  have h₀ (t : ℝ) (_ : 0 < t) :
      (s.card:ℝ) * strictLevels x (arithRank f) t ≤ 1 * weakLevels y (arithRank g) t + 0 := by
    have ht := series_strictLevels f (t := t) (L := L) (show (0:ℝ) < 1 by norm_num)
    simp only [one_mul] at ht
    rw [div_one] at ht
    have h₁ := (Nat.mul_le_mul_left s.card ht).trans (h.block_rank hp hs n (t+L))
    rw [show t+L-expansionCost P Q A d n = t from add_sub_cancel_right _ _] at h₁
    rw [one_mul,add_zero]
    exact_mod_cast h₁.trans (series_weakLevels g t)
  have he := arith_layer_count x y (Nat.cast_nonneg _) zero_le_one
    (add_nonneg (grassHeight_nonneg _) (abs_nonneg _)) hx hy h₀
  unfold x at he
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,one_mul,zero_mul,add_zero] at he
  exact he

end
end Bogomolov
