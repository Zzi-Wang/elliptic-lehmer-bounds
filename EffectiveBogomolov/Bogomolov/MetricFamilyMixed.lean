import Bogomolov.MetricFamilyMix
import Bogomolov.MetricMixedJet

/-! The first mixed degree from a sequence of degree equalities on
positive tensor powers. All dimensions and degrees refer to the
Hilbert functions of the original presentations. -/

open Set Filter Topology Module LinearMap
namespace Bogomolov
noncomputable section

variable {I J A F : Type*} [Field F] [Fintype I] [Fintype J] {P : A → I → F}
    {Q : A → J → F} {d : ℕ}

theorem metricSeries_first_mixed (h : RegularSeries Q P d)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible A (zariski Q) univ) (hd : 0 < dimension Q univ)
    (he : ∀ n : ℕ, 0 < n → projectiveDegree (scaledDiagonal P Q 1 n) univ =
      projectiveDegree (seriesPower Q (1+n)) univ) :
    projectiveMixed P Q 1 = projectiveDegree Q univ := by
  let r := dimension Q univ
  let D := projectiveDegree Q univ
  let f := mixedPolynomial r (fun i => projectiveMixed P Q i)
  let g := fun t : ℝ => (1+t)^r * (D:ℝ)
  have hf : HasDerivAt f ((r:ℝ) * projectiveMixed P Q 1) 0 := metric_mixed_derivative _ _
  have hg : HasDerivAt g ((r:ℝ)*D) 0 := by
    simpa [g] using ((((hasDerivAt_id' (0:ℝ)).const_add 1).pow r).mul_const (D:ℝ))
  have hdim := h.diagonal_dimension hq hp hi
  have hirr := (h.diagonal (RegularSeries.refl Q)).irreducible hi
  have hfg (n : ℕ) (hn : 0 < n) : f (1/n) = g (1/n) := by
    have h₀ := scaledDiagonal_formula hp hq hirr Nat.one_pos hn
    dsimp only at h₀
    have hv : projectiveDegree (seriesPower Q (1+n)) univ = ((1+n:ℕ):ℤ)^r * D :=
      (projective_veronese hq hi.1 (by omega : 0 < 1+n)).2
    rw [hdim,he n hn,hv,Nat.cast_one,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
      Nat.cast_add,Nat.cast_one] at h₀
    apply mul_left_cancel₀ (by positivity : (n:ℝ)^r ≠ 0)
    refine h₀.symm.trans ?_
    unfold g
    rw [← mul_assoc,← mul_pow,mul_add,mul_one,mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne',
      add_comm (n:ℝ)]
  exact Int.cast_injective (α := ℝ) (mul_left_cancel₀
    (Nat.cast_pos.mpr hd : 0 < (r:ℝ)).ne' (metric_sparse_derivative hf hg hfg))

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup A]

omit [Fintype I] in
theorem metricFamily_identity (P : A → I → F) (c : ℕ) :
    metricFamily P (fun _ : Fin c => (1 : AddMonoid.End A)) = seriesPower P c := rfl

theorem metricFamilyGram_identity (c : ℕ) :
    metricFamilyGram (fun _ : Fin c => (1 : Module.End ℝ E)) = (c:ℝ) • (1 : Module.End ℝ E) := by
  simp [metricFamilyGram,Nat.cast_smul_eq_nsmul]

end
end Bogomolov
