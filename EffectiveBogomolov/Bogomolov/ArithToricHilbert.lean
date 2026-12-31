import Bogomolov.ArithRoof

/-! Exact one-variable toric Hilbert determinant and its top coefficient. -/
namespace Bogomolov
open Finset Real
noncomputable section

variable {I : Type*} [Fintype I] (s : I → ℝ) (c : ℝ)

/-- Radial change relative to the standard sup metric of degree d. -/
def toricChange : RadialMetric I := ⟨c,s,fun _ => 1⟩

def toricSelf : ℝ := 2 * Fintype.card I * c + ∑ i, ∑ j, max (s i) (s j)

def toricBoundary : ℝ := 2*c + ∑ i, s i

/-- Sum of negative log monomial norms in degree n. -/
def toricHilbert (n : ℕ) :=
  ∑ k ∈ range (Fintype.card I * n+1), ⨅ x : ℝ, (n:ℝ)*toricWeight s c x - k*x

theorem toricWeight_change (x : ℝ) :
    toricWeight s c x = Fintype.card I * max 0 x + (toricChange s c).potential x := by
  simp only [toricWeight,toricChange,RadialMetric.potential,one_mul,ramp,sum_sub_distrib,
    sum_const,card_univ,nsmul_eq_mul]
  ring

theorem toricSelf_pair :
    toricSelf s c = 2 * Fintype.card I * (toricChange s c).potential 0 +
      (toricChange s c).pair (toricChange s c) := by
  rw [RadialMetric.pair_eq]
  simp only [toricSelf,toricChange,RadialMetric.potential,one_mul,max_self,ramp,sum_sub_distrib,
    sum_const,card_univ,nsmul_eq_mul,← mul_sum,max_comm (0:ℝ)]
  ring

theorem toricWeight_repeat (n : ℕ) (x : ℝ) :
    toricWeight (fun i : I × Fin n => s i.1) (n*c) x = n * toricWeight s c x := by
  rw [toricWeight,toricWeight,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,mul_add]

theorem toricHilbert_exact (n : ℕ) :
    2 * toricHilbert s c n = (n:ℝ)^2 * toricSelf s c + n * toricBoundary s c := by
  have h := toricRoof_sum (fun i : I × Fin n => s i.1) (n*c)
  simp only [toricRoof,toricWeight_repeat,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul,Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at h
  rw [toricHilbert,h,toricSelf,toricBoundary]
  ring

theorem toricRoof_attained {k : ℕ} (hk : k ≤ Fintype.card I) :
    IsLeast (Set.range (fun x => toricWeight s c x - k*x)) (toricRoof s c k) := by
  let e := (Fintype.equivFin I).symm
  let u := (Tuple.sort (s ∘ e)).trans e
  have hs : Monotone (s ∘ u) := Tuple.monotone_sort (s ∘ e)
  have he : toricWeight (s ∘ u) c = toricWeight s c := by
    ext x
    unfold toricWeight
    exact congrArg (c + ·) (u.sum_comp (fun i => max (s i) x))
  unfold toricRoof
  rw [← he]
  change IsLeast _ (toricRoof (s ∘ u) c k)
  rw [toricRoof_sorted hs c hk]
  exact toricRoof_min_sorted hs c hk


def toricMonomialNorm (n k : ℕ) :=
  ⨆ x : ℝ, exp ((k:ℝ)*x - n*toricWeight s c x)

theorem toricMonomial_log (n : ℕ) {k : ℕ} (hk : k ≤ Fintype.card I * n) :
    -log (toricMonomialNorm s c n k) =
      ⨅ x : ℝ, (n:ℝ)*toricWeight s c x - k*x := by
  have h := toricRoof_attained (fun i : I × Fin n => s i.1) (n*c)
    (k := k) (by simpa only [Fintype.card_prod,Fintype.card_fin])
  simp only [toricRoof,toricWeight_repeat] at h
  let R := ⨅ x : ℝ, (n:ℝ)*toricWeight s c x - k*x
  have he : toricMonomialNorm s c n k = exp (-R) := by
    apply IsGreatest.csSup_eq
    constructor
    · obtain ⟨x,hx⟩ := h.1
      refine ⟨x,?_⟩
      change exp ((k:ℝ)*x - n*toricWeight s c x) = _
      rw [← neg_sub,show (n:ℝ)*toricWeight s c x - k*x = R from hx]
    · rintro _ ⟨x,rfl⟩
      apply exp_le_exp.mpr
      have hl : R ≤ (n:ℝ)*toricWeight s c x - k*x := h.2 (Set.mem_range_self x)
      linarith
  rw [he,Real.log_exp,neg_neg]

theorem toricHilbert_norm (n : ℕ) :
    toricHilbert s c n = ∑ k ∈ range (Fintype.card I*n+1), -log (toricMonomialNorm s c n k) :=
  sum_congr rfl fun _ hk => (toricMonomial_log s c n (Nat.le_of_lt_succ (mem_range.mp hk))).symm

end
end Bogomolov
