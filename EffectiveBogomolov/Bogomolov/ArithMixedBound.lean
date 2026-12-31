import Bogomolov.ArithMixedPower
import Bogomolov.ArithGeometricIndex

/-! Mixed degree bound for actual projective coordinate families.
All logarithmic concavity and nonnegativity estimates are derived
from their Hilbert functions. -/
namespace Bogomolov
open Set Finset Module Real
noncomputable section
variable {Y I J F : Type*} [Field F] [Infinite F] [Fintype I] [Fintype J]
    {P : Y → I → F} {Q : Y → J → F}

theorem projectiveMixed_power (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ)
    {r : ℕ} (hd : dimension (diagonalSeries P Q) univ = r)
    (h₀ : 0 < projectiveMixed P Q 0) (i : ℕ) (hij : i ≤ r) :
    (projectiveMixed P Q i:ℝ) ≤
      ((projectiveMixed P Q 1:ℝ) / projectiveMixed P Q 0)^i * projectiveMixed P Q 0 := by
  let _ := zariski (diagonalSeries P Q)
  have : PreirreducibleSpace Y := ⟨hi.2⟩
  have : IrreducibleSpace Y := ⟨Set.nonempty_iff_univ_nonempty.mpr hi.1⟩
  obtain ⟨M,hM,hm⟩ := Ideal.exists_le_maximal _ (vanishOpenIdeal_proper Y F)
  let _ := Ideal.Quotient.field M
  let f := (Ideal.Quotient.mkₐ F M).toLinearMap
  have hU := (Module.Finite.iff_fg.mp (linearSeries_finite P)).map f
  have hV := (Module.Finite.iff_fg.mp (linearSeries_finite Q)).map f
  have h := biRank_order hp hq hi
  have he := biRank_in_field hp hq hi M hm
  rw [hd,he] at h
  apply mixedPower_of_perturb (projectiveMixed_nonneg P Q) h₀ _ i hij
  intro a ha j hj
  have hmixed : projectiveMixed P Q =
      gridMixed (biSpaceRank ((linearSeries P).map f) ((linearSeries Q).map f)) r := by
    funext k
    rw [projectiveMixed,hd,he]
    rfl
  rw [hmixed]
  exact mixedPerturb_logConcave hU hV h ha hj

theorem projectiveMixed_majorant (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ)
    {r : ℕ} (hd : dimension (diagonalSeries P Q) univ = r)
    (h₀ : 0 < projectiveMixed P Q 0) {t : ℝ} (ht : 0 ≤ t) :
    mixedPolynomial r (fun i => projectiveMixed P Q i) t ≤
      (t * ((projectiveMixed P Q 1:ℝ) / projectiveMixed P Q 0) + 1)^r * projectiveMixed P Q 0 := by
  rw [mixedPolynomial,add_pow,sum_mul]
  refine sum_le_sum fun i hij => ?_
  have he := projectiveMixed_power hp hq hi hd h₀ i (Nat.le_of_lt_succ (mem_range.mp hij))
  refine (mul_le_mul_of_nonneg_left he
    (show 0 ≤ (r.choose i:ℝ) * t^i by positivity)).trans_eq ?_
  rw [one_pow,mul_pow]
  ring

theorem projectiveMixed_bound (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ)
    {r : ℕ} (hd : dimension (diagonalSeries P Q) univ = r) (hr : 0 < r)
    (h₀ : 0 < projectiveMixed P Q 0) {t : ℝ} (ht : 0 ≤ t)
    (htrace : t * projectiveMixed P Q 1 / projectiveMixed P Q 0 ≤ 2 / (r:ℝ)) :
    mixedPolynomial r (fun i => projectiveMixed P Q i) t ≤
      Real.exp 2 * projectiveMixed P Q 0 := by
  apply (projectiveMixed_majorant hp hq hi hd h₀ ht).trans
  have he := Real.add_one_le_exp (2/(r:ℝ))
  rw [mul_div_assoc] at htrace
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [show Real.exp 2 = Real.exp (2/(r:ℝ))^r by
    rw [← Real.exp_natCast_mul,mul_div_cancel₀ _ (by positivity)]]
  have h₁ := projectiveMixed_nonneg P Q 1
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem projectiveMixed_rational_bound (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ)
    {r : ℕ} (hd : dimension (diagonalSeries P Q) univ = r) (hr : 0 < r)
    {e : ℕ} {c : Y → F} (he : RationalSeries Q P e c)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (htrace : (a:ℝ)/b * projectiveMixed P Q 1 / projectiveDegree Q univ ≤ 2 / (r:ℝ)) :
    (projectiveDegree (scaledDiagonal P Q a b) univ:ℝ) / (b:ℝ)^r ≤
      Real.exp 2 * projectiveDegree Q univ := by
  have h₀ := projectiveDegree_pos Q hq hi.1
  rw [← projectiveMixed_right hp hq hi he] at h₀ htrace ⊢
  rw [scaledDiagonal_formula hp hq hi ha hb,hd,mul_div_cancel_left₀ _ (by positivity)]
  exact projectiveMixed_bound hp hq hi hd hr h₀ (by positivity) htrace

end
end Bogomolov
