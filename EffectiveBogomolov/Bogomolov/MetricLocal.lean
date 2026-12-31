import Bogomolov.MetricLift

/-! Estimates on the entire lifted cone at an arbitrary real-valued
absolute value.  The constants depend on the lift, not on the point or
on the length of the orbit. At a place of integral coefficients the
ultrametric bound is exact. -/
namespace Bogomolov
noncomputable section
variable {I J K : Type*} [Field K] (v : AbsoluteValue K ℝ)

def coordNorm (v : AbsoluteValue K ℝ) (x : I → K) := ⨆ i, v (x i)

def coordLog (v : AbsoluteValue K ℝ) (x : I → K) := Real.log (coordNorm v x)

theorem coordNorm_nonneg (x : I → K) : 0 ≤ coordNorm v x :=
  Real.iSup_nonneg_of_nonnegHomClass v x

variable [Finite I] [Finite J]

theorem coordNorm_pos {x : I → K} (hx : x ≠ 0) : 0 < coordNorm v x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (v.pos_iff.mpr hi) (Finite.le_ciSup_of_le i le_rfl)

omit [Finite I] in
theorem coordNorm_le {x : I → K} {B : ℝ} (hb : 0 ≤ B) (h : ∀ i, v (x i) ≤ B) :
    coordNorm v x ≤ B := by
  rcases isEmpty_or_nonempty I with hI | hI
  · simpa [coordNorm] using hb
  · exact ciSup_le h

omit [Finite I] in
theorem coordNorm_scale (c : K) (x : I → K) :
    coordNorm v (c • x) = v c * coordNorm v x := by
  rcases isEmpty_or_nonempty I with hI | hI
  · simp [coordNorm]
  · simp only [coordNorm,Pi.smul_apply,smul_eq_mul,map_mul,
      ← Real.mul_iSup_of_nonneg (v.nonneg c)]

theorem coordLog_scale {c : K} (hc : c ≠ 0) {x : I → K} (hx : x ≠ 0) :
    coordLog v (c • x) = Real.log (v c) + coordLog v x := by
  rw [coordLog,coordNorm_scale,Real.log_mul (v.ne_zero_iff.mpr hc) (coordNorm_pos v hx).ne']
  rfl

theorem coordNorm_power {x : I → K} (hx : x ≠ 0) (d : ℕ) :
    coordNorm v (x ^ d) = coordNorm v x ^ d := by
  have : Nonempty I := (Function.ne_iff.mp hx).nonempty
  obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := fun j => v (x j))
  apply le_antisymm
  · exact coordNorm_le v (pow_nonneg (coordNorm_nonneg v x) _) fun j => by
      rw [Pi.pow_apply,map_pow]
      exact pow_le_pow_left₀ (v.nonneg _) (Finite.le_ciSup_of_le j le_rfl) _
  · refine Finite.le_ciSup_of_le i ?_
    simp only [Pi.pow_apply,map_pow,hi,coordNorm,le_refl]

theorem coordNorm_veronese (d : ℕ) (x : I → K) :
    coordNorm v (veronese d x) = coordNorm v x ^ d := by
  unfold coordNorm veronese
  simp_rw [map_prod, Real.iSup_prod_eq_prod_iSup_of_nonnegHomClass v
    (x := fun _ : Fin d => x)]
  simp

theorem coordLog_segre {x : I → K} (hx : x ≠ 0) {y : J → K} (hy : y ≠ 0) :
    coordLog v (fun u : I × J => x u.1 * y u.2) = coordLog v x + coordLog v y := by
  unfold coordLog coordNorm
  rw [Real.iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg v x y]
  exact Real.log_mul (coordNorm_pos v hx).ne' (coordNorm_pos v hy).ne'

section
variable {T : Type*} [Fintype T]

theorem coordNorm_eval_bound {d : ℕ} (a : J × (Fin d → T) → K) (x : T → K) :
    coordNorm v (homogeneousEval a x) ≤
      Nat.card (Fin d → T) * coordNorm v a * coordNorm v x ^ d := by
  rw [← coordNorm_veronese v d x]
  exact v.iSup_abv_linearMap_apply_le a (veronese d x)

theorem coordNorm_eval_ultra {d : ℕ} (a : J × (Fin d → T) → K) (x : T → K)
    (hu : IsNonarchimedean v) (ha : ∀ u, v (a u) ≤ 1) :
    coordNorm v (homogeneousEval a x) ≤ coordNorm v x ^ d := by
  rw [← coordNorm_veronese v d x]
  apply (hu.iSup_abv_linearMap_apply_le a (veronese d x)).trans
  exact mul_le_of_le_one_left (coordNorm_nonneg v _) (coordNorm_le v zero_le_one ha)

variable {m : ℕ} (Q : QuarticLift T K m)

def QuarticLift.good (Q : QuarticLift T K m) (v : AbsoluteValue K ℝ) : Prop :=
  IsNonarchimedean v ∧ (∀ u, v (Q.coeff u) ≤ 1) ∧ ∀ u, v (Q.inverse u) ≤ 1

def QuarticLift.factor (Q : QuarticLift T K m) (v : AbsoluteValue K ℝ) : ℝ :=
  max 1 (max (Nat.card (Fin 4 → T) * coordNorm v Q.coeff)
    (Nat.card T * (Nat.card (Fin m → T) * coordNorm v Q.inverse)))

omit [Fintype T] in
theorem QuarticLift.factor_ge : 1 ≤ Q.factor v := le_max_left _ _

theorem QuarticLift.local_bounds {x : T → K} (hx : Q.valid x) :
    coordNorm v (Q.step x) ≤ Q.factor v * coordNorm v x ^ 4 ∧
      coordNorm v x ^ 4 ≤ Q.factor v * coordNorm v (Q.step x) := by
  have ha := coordNorm_pos v hx.1
  have hb := coordNorm_pos v (Q.valid_step hx).1
  constructor
  · exact (coordNorm_eval_bound v Q.coeff x).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
  · have hi : x ^ (m+4) = fun i => ∑ j, homogeneousEval Q.inverse x (i,j) * Q.step x j :=
      funext fun i => (hx.2 0 i).symm
    have h1 : coordNorm v x ^ (m+4) ≤ Nat.card T *
        coordNorm v (homogeneousEval Q.inverse x) * coordNorm v (Q.step x) := by
      rw [← coordNorm_power v hx.1,hi]
      exact v.iSup_abv_linearMap_apply_le _ _
    have h2 := coordNorm_eval_bound v Q.inverse x
    have h3 : Nat.card T * (Nat.card (Fin m → T) * coordNorm v Q.inverse) ≤ Q.factor v :=
      (le_max_right _ _).trans (le_max_right _ _)
    apply le_of_mul_le_mul_left _ (pow_pos ha m)
    rw [← pow_add]
    apply h1.trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2
      (Nat.cast_nonneg (α := ℝ) (Nat.card T))) hb.le).trans
    rw [← mul_assoc (Nat.card T : ℝ)]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (pow_nonneg ha.le m))
      hb.le).trans
    exact le_of_eq (by ring)

theorem QuarticLift.good_step {x : T → K} (hx : Q.valid x) (hg : Q.good v) :
    coordNorm v (Q.step x) = coordNorm v x ^ 4 := by
  refine le_antisymm (coordNorm_eval_ultra v Q.coeff x hg.1 hg.2.1) ?_
  have hi : x ^ (m+4) = fun i => ∑ j, homogeneousEval Q.inverse x (i,j) * Q.step x j :=
    funext fun i => (hx.2 0 i).symm
  apply le_of_mul_le_mul_left _ (pow_pos (coordNorm_pos v hx.1) m)
  rw [← pow_add, ← coordNorm_power v hx.1,hi]
  exact (hg.1.iSup_abv_linearMap_apply_le _ _).trans
    (mul_le_mul_of_nonneg_right (coordNorm_eval_ultra v Q.inverse x hg.1 hg.2.2)
      (coordNorm_nonneg v _))

theorem QuarticLift.log_error {x : T → K} (hx : Q.valid x) :
    |coordLog v (Q.step x) - 4 * coordLog v x| ≤ Real.log (Q.factor v) := by
  have a := coordNorm_pos v hx.1
  have b := coordNorm_pos v (Q.valid_step hx).1
  have c := zero_lt_one.trans_le (Q.factor_ge v)
  obtain ⟨hu,hl⟩ := Q.local_bounds v hx
  have h1 := Real.log_le_log b hu
  have h2 := Real.log_le_log (pow_pos a 4) hl
  rw [Real.log_mul c.ne' (pow_ne_zero _ a.ne'),Real.log_pow] at h1
  rw [Real.log_mul c.ne' b.ne',Real.log_pow] at h2
  norm_num at h1 h2
  unfold coordLog
  rw [abs_le]
  constructor <;> linarith
end
end
end Bogomolov
