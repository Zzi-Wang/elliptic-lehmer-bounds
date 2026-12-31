import Bogomolov.ArithCurveComparison

/-! A uniform bound for the change of the normalized section slope
when the graph embedding is advanced by one step of doubling. -/
namespace Bogomolov
open Filter Set
noncomputable section
variable {X I F : Type*} [Field F] [Fintype I] {P : X → I → F}
    {m : ℕ} (L : QuarticLift I F m)

def QuarticLift.padded (P : X → I → F) (k : ℕ) :=
  diagonalSeries (seriesPower P 3) (L.graphSeries P (k+1))

def QuarticLift.paddedCoefficients (a : ((Fin 3 → I) × I × I) × (Fin 4 → I)) : F :=
  L.coeff (a.1.2.2,a.2)

theorem QuarticLift.padded_transition (P : X → I → F) (k : ℕ) :
    ProjectiveExpansion (L.padded P k) (seriesPower (L.graphSeries P k) 4)
      L.paddedCoefficients (fun i j l =>
        (Fin.cons (α := fun _ => I) i.2.1 i.1 l,j l)) := by
  intro x i
  change (∏ j, P x (i.1 j)) * (P x i.2.1 * L.step^[k+1] (P x) i.2.2) = _
  rw [Function.iterate_succ_apply']
  change (∏ j, P x (i.1 j)) * (P x i.2.1 *
    (∑ a, L.coeff (i.2.2,a) * ∏ j, L.step^[k] (P x) (a j))) = _
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [seriesPower,veronese,graphSeries,diagonalSeries,outerVector,orbitSeries,
    paddedCoefficients,Finset.prod_mul_distrib]
  rw [Fin.prod_univ_succ (fun l => P x (Fin.cons (α := fun _ => I) i.2.1 i.1 l))]
  simp only [Fin.cons_zero,Fin.cons_succ]
  ring

theorem QuarticLift.padded_ne (hp : ∀ x, L.valid (P x)) (k : ℕ) (x : X) :
    L.padded P k x ≠ 0 := outerVector_ne (veronese_ne 3 (hp x).1) (L.graph_ne hp _ x)

theorem QuarticLift.padded_irreducible (hi : @IsIrreducible X (zariski P) univ) (k : ℕ) :
    @IsIrreducible X (zariski (L.padded P k)) univ :=
  series_irreducible (series_diagonal_le (linearSeries_pow P 3).le (L.graph_le P _)) hi

theorem QuarticLift.padded_series (hp : ∀ x, L.valid (P x)) (k : ℕ) :
    ∀ᶠ n in atTop, (linearSeries (L.padded P k))^n =
      (linearSeries P)^((3+(1+4^(k+1)))*n) := by
  filter_upwards [L.graph_eventually hp (k+1)] with n hn
  rw [padded,linearSeries_diagonal,linearSeries_pow,mul_pow,hn,← pow_mul,← pow_add,
    Nat.add_mul 3]

theorem QuarticLift.padded_power (hp : ∀ x, L.valid (P x)) (k : ℕ) :
    ∀ᶠ n in atTop, (linearSeries (L.padded P k))^n =
      (linearSeries (L.graphSeries P k))^(4*n) := by
  have ht : Tendsto (fun n : ℕ => 4*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n (by decide)) tendsto_id
  filter_upwards [L.padded_series hp k,ht.eventually (L.graph_eventually hp k)] with n hn hn'
  rw [hn,hn']
  congr 1
  ring


variable [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]

def QuarticLift.interpolationCost := absHeight L.paddedCoefficients +
  Real.log (Fintype.card (Fin 4 → I))

omit [IsAlgClosed F] in
theorem QuarticLift.cost_nonneg : 0 ≤ L.interpolationCost :=
  add_nonneg (absHeight_nonneg _) (Real.log_natCast_nonneg _)

theorem QuarticLift.padded_slope (hp : ∀ x, L.valid (P x))
    (hi : @IsIrreducible X (zariski P) univ) (hd : dimension P univ = 1) (k : ℕ) :
    curveSlope (L.graphSeries P (k+1)) ≤ curveSlope (L.padded P k) := by
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr hi.1
  obtain ⟨hg,hg'⟩ := L.graph_degree hp (k+1)
  obtain ⟨ht,ht'⟩ := arith_degree_of_series (fun x => (hp x).1)
    (show 0 < 3+(1+4^(k+1)) by positivity) (L.padded_series hp k)
  have hp₃ (x : X) : seriesPower P 3 x ≠ 0 := veronese_ne 3 (hp x).1
  have hr : ∀ᶠ n in atTop, (linearSeries (seriesPower P 3))^n = (linearSeries P)^(3*n) :=
    Eventually.of_forall fun n => by rw [linearSeries_pow,pow_mul]
  obtain ⟨hf,hf'⟩ := arith_degree_of_series (fun x => (hp x).1)
    (show (0:ℕ) < 3 by decide) hr
  have he : projectiveDegree (L.padded P k) univ = projectiveDegree (seriesPower P 3) univ +
      projectiveDegree (L.graphSeries P (k+1)) univ := by
    rw [ht',hf',hg',hd,pow_one,pow_one,pow_one,Nat.cast_add,add_mul]
  have h := curveSlope_add hp₃ (L.graph_ne hp (k+1)) (L.padded_irreducible hi k)
    (hf.trans hd) (hg.trans hd) (ht.trans hd) he
  exact (le_add_of_nonneg_left (curveSlope_nonneg hp₃ (seriesPower_irreducible hi 3)
    (hf.trans hd))).trans h

theorem QuarticLift.graph_step_slope (hp : ∀ x, L.valid (P x))
    (hi : @IsIrreducible X (zariski P) univ) (hd : dimension P univ = 1) (k : ℕ) :
    curveSlope (L.graphSeries P (k+1)) ≤
      4 * curveSlope (L.graphSeries P k) + L.interpolationCost := by
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr hi.1
  have hg := (L.graph_degree hp k).1.trans hd
  have ht := arith_degree_of_series (L.graph_ne hp k) (show (0:ℕ) < 4 by decide)
    (L.padded_power hp k)
  have h := (L.padded_transition P k).curveSlope (by decide) (L.padded_ne hp k)
    (L.graph_ne hp k) (L.padded_irreducible hi k) (L.graph_irreducible hi k)
    (ht.1.trans hg) hg (L.padded_power hp k)
  rw [Nat.cast_ofNat,add_assoc] at h
  exact (L.padded_slope hp hi hd k).trans h

end
end Bogomolov
