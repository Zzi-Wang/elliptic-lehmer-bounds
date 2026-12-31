import Bogomolov.ArithToricLine

/-! Arithmetic nefness and the fundamental inequality for the toric
metrics from monomial norms. The lower test uses the two fixed points,
and every nonzero affine point gives an upper test. -/
namespace Bogomolov
open Filter NumberField Finset Real
noncomputable section
variable {I K : Type*} [Fintype I] [Field K] [NumberField K]

theorem arith_place_le {f g : AbsoluteValue K ℝ → ℝ}
    (hf : finiteLocalSupport f) (hg : finiteLocalSupport g) (hle : ∀ v, f v ≤ g v) :
    placeMean f ≤ placeMean g := by
  have h := (arith_place_nonpos (hf.sub hg) (fun v => sub_nonpos.mpr (hle v))).1
  rwa [placeMean_sub hf hg,sub_nonpos] at h

theorem toricSelf_lower (s : I → ℝ) (c : ℝ) :
    (Fintype.card I:ℝ) * toricBoundary s c ≤ toricSelf s c := by
  have h : (∑ i, ∑ _j : I, s i) ≤ ∑ i, ∑ j, max (s i) (s j) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => le_max_left _ _
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum] at h
  unfold toricBoundary toricSelf
  linarith

theorem toricSelf_upper (s : I → ℝ) (c x : ℝ) :
    toricSelf s c ≤ 2 * (Fintype.card I:ℝ) * toricWeight s c x - (Fintype.card I:ℝ)^2 * x := by
  have h : (∑ i, ∑ j, max (s i) (s j)) ≤
      ∑ i, ∑ j, (max (s i) x + max (s j) x - x) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    grind
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at h
  unfold toricSelf toricWeight
  linarith

variable (D : ToricLine K I)

def ToricLine.evalLog (a : K) (v : AbsoluteValue K ℝ) :=
  D.constant v + ∑ i, log (max (exp (D.shift v i)) (v a))

def ToricLine.height (a : Option K) :=
  match a with
  | none => placeMean D.constant
  | some z => placeMean (D.evalLog z)

omit [Fintype I] in
theorem ToricLine.constant_support : finiteLocalSupport D.constant :=
  D.support.mono fun _ h => h.2

theorem ToricLine.eval_support (a : K) : finiteLocalSupport (D.evalLog a) := by
  unfold finiteLocalSupport
  by_cases ha : a = 0
  · subst a
    filter_upwards [D.support] with v hv
    simp [evalLog,hv.1,hv.2]
  · filter_upwards [D.support,unit_outside ha] with v hv hu
    simp [evalLog,hv.1,hv.2,hu]

theorem ToricLine.boundary_eq :
    D.boundary = D.height none + D.height (some 0) := by
  rw [boundary,height,height,← placeMean_add D.constant_support (D.eval_support _)]
  congr 1
  funext v
  simp only [evalLog,toricBoundary,map_zero,max_eq_left (exp_pos _).le,Real.log_exp]
  ring

theorem ToricLine.eval_weight {a : K} (ha : a ≠ 0) (v : AbsoluteValue K ℝ) :
    D.evalLog a v = toricWeight (D.shift v) (D.constant v) (log (v a)) := by
  rw [evalLog,toricWeight]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rcases le_total (exp (D.shift v i)) (v a) with h|h
  · rw [max_eq_right h,max_eq_right ((Real.le_log_iff_exp_le (v.pos_iff.mpr ha)).mpr h)]
  · rw [max_eq_left h,max_eq_left ((Real.log_le_iff_le_exp (v.pos_iff.mpr ha)).mpr h),Real.log_exp]

theorem ToricLine.inter_lower :
    (Fintype.card I:ℝ) * (D.height none + D.height (some 0)) ≤ D.divisor.inter D.divisor := by
  rw [← D.boundary_eq,boundary,← placeMean_mul,LineDivisor.inter]
  refine arith_place_le (D.boundary_support.mul _) (D.divisor.local_support D.divisor) ?_
  intro v
  rw [D.local_pair]
  exact toricSelf_lower _ _


theorem ToricLine.fundamental {a : K} (ha : a ≠ 0) :
    D.divisor.inter D.divisor ≤ 2 * (Fintype.card I:ℝ) * D.height (some a) := by
  have hp : finiteLocalSupport (fun v : AbsoluteValue K ℝ => log (v a)) :=
    (unit_outside ha).mono fun _ h => (congrArg Real.log h).trans Real.log_one
  have hl := (D.eval_support a).mul (2 * (Fintype.card I:ℝ))
  have hr := hp.mul ((Fintype.card I:ℝ)^2)
  have h := arith_place_le (D.divisor.local_support D.divisor) (hl.sub hr)
    (fun v => by
      rw [D.local_pair,D.eval_weight ha]
      exact toricSelf_upper _ _ _)
  rw [placeMean_sub hl hr,placeMean_mul,placeMean_mul,placeMean_principal ha,mul_zero,sub_zero] at h
  exact h

theorem ToricLine.inter_nonneg (h₀ : 0 ≤ D.height (some 0)) (hinf : 0 ≤ D.height none) :
    0 ≤ D.divisor.inter D.divisor :=
  (mul_nonneg (Nat.cast_nonneg _) (add_nonneg hinf h₀)).trans D.inter_lower

end
end Bogomolov
