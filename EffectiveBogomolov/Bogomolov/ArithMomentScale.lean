import Bogomolov.ProductMixed
import Bogomolov.ArithNormalizedIndex

/-! Normalization of the analytic moments of the two cuts. On the
product cell, the factor 2 in the Segre degree is exactly canceled by
the dimension factorial in the cell measure. -/
namespace Bogomolov
open Set MeasureTheory
noncomputable section

variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A}

theorem arith_cell_mass (S : Set A) :
    geoMass H e S = ((dimension P S).factorial:ℝ) * (metricCellMeasure H e S).real univ := by
  rw [geoMass,metricCellMeasure,Measure.real_def,Measure.real_def,Measure.restrict_apply_univ]

theorem arith_pair_cell_mass (hs : IntegralProper P S) :
    (metricCellMeasure H.squareModel (squareAxes H e) (S ×ˢ S)).real univ =
      ((metricCellMeasure H e S).real univ)^2 := by
  have _ := metricCellMeasure_finite H e hs
  have h := pairCell_periodic_integral H e hs (fun _ => 1) (fun _ _ _ => rfl)
  have hμ : ((metricCellMeasure H e S).prod (metricCellMeasure H e S)) univ =
      (metricCellMeasure H e S) univ * (metricCellMeasure H e S) univ := by
    rw [← univ_prod_univ,Measure.prod_prod]
  simpa only [integral_const,smul_eq_mul,mul_one,Measure.real_def,hμ,
    ENNReal.toReal_mul,pow_two] using h

theorem arith_orbit_normalize {r : ℕ} {M C X Y z D δ : ℝ}
    (hD : 0 < D) (hM : ((1+r).factorial:ℝ) * M = D)
    (hC : C = z * D) (he : |X / z - r.factorial * Y| ≤ δ * D) :
    |X / C - Y / (((1+r:ℕ):ℝ)*M)| ≤ δ := by
  have hZ : |(X / z - r.factorial * Y) / D| ≤ δ := by
    rwa [abs_div,abs_of_pos hD,div_le_iff₀ hD]
  rw [Nat.add_comm,Nat.factorial_succ,Nat.cast_mul,mul_comm _ (r.factorial:ℝ),
    mul_assoc] at hM
  rw [hC,← div_div,show Y / (((1+r:ℕ):ℝ)*M) = (r.factorial:ℝ) * Y / D by
    rw [← hM,Nat.add_comm]; exact (mul_div_mul_left _ _ (by positivity)).symm,
    ← sub_div]
  exact hZ

theorem arith_square_normalize (W : SquareWeights) {r k l l' : ℕ}
    (hl : 0 < l) (hl' : 0 < l') {x y M X D R Z δ : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hD : 0 < D)
    (hM : M = l * graphScale k ^ r * D)
    (he : |X / (l' * graphScale k) - M^2 * R| ≤ δ * M^2)
    (hf : |R-Z| ≤ δ) :
    |graphScale k ^ 2 * X / arithIndexScale W (1+r) k l l' x y -
      D^2 * Z / horizontalScale W x y| ≤ D^2 * (δ+δ) / horizontalScale W x y := by
  have hg := graphScale_pos k
  have hw := arith_horizontalScale_pos W hx hy
  have hM' : 0 < M^2 := by rw [hM];positivity
  let Y := X / (l' * graphScale k) / M^2
  have hY : |Y - R| ≤ δ := by
    have he' : |(X / (l' * graphScale k) - M^2 * R) / M^2| ≤ δ := by
      rwa [abs_div,abs_of_pos hM',div_le_iff₀ hM']
    rwa [sub_div,mul_div_cancel_left₀ _ hM'.ne'] at he'
  have heq : graphScale k ^ 2 * X / arithIndexScale W (1+r) k l l' x y =
      D^2 * Y / horizontalScale W x y := by
    unfold Y arithIndexScale
    rw [hM,show 2*(1+r)+1 = r*2+3 by omega,pow_add,pow_mul]
    field_simp
  rw [heq,← sub_div,← mul_sub,abs_div,abs_of_pos hw,abs_mul,abs_of_pos (sq_pos_of_pos hD)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((abs_sub_le Y R Z).trans (add_le_add hY hf)) (sq_nonneg D)) hw.le

end
end Bogomolov
