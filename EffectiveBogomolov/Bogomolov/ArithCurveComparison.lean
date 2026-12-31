import Bogomolov.ArithOrbitGeometry
import Bogomolov.ArithExpansion

/-! Comparison of arithmetic volumes by a homogeneous transition
matrix. The finite error is independent of the degree of the power. -/
namespace Bogomolov
open Set Filter Real Topology
noncomputable section

variable {X I J T F : Type*} [Field F] [Fintype I] [Fintype J] [Fintype T]
    {P : X → I → F} {Q : X → J → F} {d : ℕ}

theorem arith_dilation_limit {u : ℕ → ℝ} {L : ℝ}
    (hu : Tendsto (fun n => u n / n) atTop (𝓝 L)) (hd : 0 < d) :
    Tendsto (fun n => u (n*d) / n) atTop (𝓝 (d*L)) := by
  have h : Tendsto (fun n => n*d) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hd) tendsto_id
  apply ((hu.comp h).const_mul (d:ℝ)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,Nat.cast_mul]
  field_simp

omit [Fintype I] in
theorem seriesPower_flatten (P : X → I → F) (d n : ℕ) (x : X) (i : Fin n → Fin d → I) :
    seriesPower (seriesPower P d) n x i =
      seriesPower P (n*d) x (flattenMonomial I n d i) := by
  change (∏ k, ∏ j, P x (i k j)) = ∏ l, P x (flattenMonomial I n d i l)
  rw [← finProdFinEquiv.prod_comp (fun l => P x (flattenMonomial I n d i l)),
    Fintype.prod_prod_type]
  simp [flattenMonomial]

variable {a : I × T → F} {u : I → T → (Fin d → J)}

omit [Fintype I] [Fintype J] in
theorem ProjectiveExpansion.graded (h : ProjectiveExpansion P (seriesPower Q d) a u) (n : ℕ) :
    ProjectiveExpansion (seriesPower P n) (seriesPower Q (n*d)) (expansionPower a n)
      (fun i t => flattenMonomial J n d (fun l => u (i l) (t l))) := by
  intro x i
  have he := h.power n x i
  simp only [seriesPower_flatten] at he
  exact he

variable [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]

theorem ProjectiveExpansion.curveSlope (h : ProjectiveExpansion P (seriesPower Q d) a u)
    (hd : 0 < d) (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible X (zariski P) univ) (hj : @IsIrreducible X (zariski Q) univ)
    (hP : dimension P univ = 1) (hQ : dimension Q univ = 1)
    (hr : ∀ᶠ n in atTop, (linearSeries P)^n = (linearSeries Q)^(d*n)) :
    curveSlope P ≤ d * curveSlope Q + absHeight a + Real.log (Fintype.card T) := by
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr hi.1
  have ha := h.coeff_ne hp
  have hT : Nonempty T := by
    obtain ⟨⟨_,t⟩,_⟩ := Function.ne_iff.mp ha
    exact ⟨t⟩
  have h₁ := arith_dilation_limit (curveSlope_tendsto hq hj hQ) hd
  have h₂ := ((h₁.add_const (absHeight a)).add_const (Real.log (Fintype.card T))).add
    (powerRank_log_limit hp hP)
  rw [add_zero] at h₂
  apply le_of_tendsto_of_tendsto (curveSlope_tendsto hp hi hP) h₂
  filter_upwards [hr,eventually_gt_atTop 0] with n he hn
  have hn₁ : arithRank (seriesPower P n) = arithRank (seriesPower Q (n*d)) := by
    change powerRank P n = powerRank Q (n*d)
    rw [powerRank_series,powerRank_series,Nat.mul_comm]
    exact congrArg (fun W : Submodule F (X → F) => Module.finrank F W) he
  have hne := (h.graded n).coeff_ne (fun x => veronese_ne n (hp x))
  have h₃ := (h.graded n).average hne (powerRank_pos hp n) hn₁
  rw [expansionPower_height ha,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
    log_mul (Nat.cast_ne_zero.mpr (show arithRank (seriesPower P n) ≠ 0 from (powerRank_pos hp n).ne')) (by positivity),log_pow] at h₃
  change powerSlope P n ≤ powerSlope Q (n*d) +
    ((n:ℝ)*absHeight a + (log (powerRank P n)+n*log (Fintype.card T))) at h₃
  have hn' : 0 < (n:ℝ) := by positivity
  rw [div_le_iff₀ hn',add_mul,add_mul,add_mul,div_mul_cancel₀ _ hn'.ne',div_mul_cancel₀ _ hn'.ne']
  linarith


theorem curveSlope_add (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible X (zariski (diagonalSeries P Q)) univ)
    (hd : dimension P univ = 1) (he : dimension Q univ = 1)
    (hf : dimension (diagonalSeries P Q) univ = 1)
    (heq : projectiveDegree (diagonalSeries P Q) univ =
      projectiveDegree P univ + projectiveDegree Q univ) :
    curveSlope P + curveSlope Q ≤ curveSlope (diagonalSeries P Q) := by
  have h := curveVolume_mixed hp hq hi hd he hf
  have hp' := projectiveDegree_pos P hp hi.1
  have hq' := projectiveDegree_pos Q hq hi.1
  rw [curveVolume,heq,Int.cast_add] at h
  exact le_of_mul_le_mul_left h (by positivity)

theorem curveSlope_transfer {u : I → J} (h : ∀ x i, P x i = Q x (u i))
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible X (zariski P) univ) (hj : @IsIrreducible X (zariski Q) univ)
    (hP : dimension P univ = 1) (hQ : dimension Q univ = 1)
    (hr : linearSeries P = linearSeries Q) : curveSlope P ≤ curveSlope Q := by
  have he : ProjectiveExpansion P (seriesPower Q 1) (1 : I × Unit → F)
      (fun i _ _ => u i) := by
    intro x i
    simp [seriesPower,veronese,h]
  have h' := he.curveSlope (by decide) hp hq hi hj hP hQ
    (Eventually.of_forall fun _ => by rw [hr,one_mul])
  simpa only [arith_unit_height,Fintype.card_unit,Nat.cast_one,Real.log_one,one_mul,add_zero] using h'

end
end Bogomolov
