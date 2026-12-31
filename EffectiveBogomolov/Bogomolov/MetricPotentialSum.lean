import Bogomolov.MetricShiftAverage

/-! The Levi form of the graph embedding built from symmetric pairs
of translates. Additive constants from rigidification disappear. -/

open MvPolynomial
open scoped ContDiff
namespace Bogomolov
noncomputable section

variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] {f g : E → ℝ}

theorem hermitianLevi_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x u v : E) :
    hermitianLevi (fun z => f z + g z) x u v =
      hermitianLevi f x u v + hermitianLevi g x u v := by
  have he : ∀ᶠ y in nhds x, f y + g y = f y - (-1) * g y :=
    Filter.Eventually.of_forall fun y => by ring
  have h := hermitianLevi_change ((hf.of_le (by simp : (2:ℕ∞ω) ≤ ∞)).contDiffAt)
    ((hg.of_le (by simp : (2:ℕ∞ω) ≤ ∞)).contDiffAt) he u v
  simpa using h

omit [IsScalarTower ℝ ℂ E] in
theorem hermitianLevi_const (c : ℝ) (x u v : E) :
    hermitianLevi (fun _ => c) x u v = 0 := by
  apply Complex.ext <;> simp [hermitianLevi,leviPair]

omit [IsScalarTower ℝ ℂ E] in
theorem hermitianLevi_shift (f : E → ℝ) (y x u v : E) :
    hermitianLevi (fun z => f (z+y)) x u v = hermitianLevi f (x+y) u v := by
  have hd : fderiv ℝ (fun z => f (z+y)) = fun z => fderiv ℝ f (z+y) :=
    funext fun _ => fderiv_comp_add_right y
  unfold hermitianLevi leviPair
  rw [hd,fderiv_comp_add_right]

theorem hermitianLevi_sum (s : Finset α) {F : α → E → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (F i)) (x u v : E) :
    hermitianLevi (fun z => ∑ i ∈ s, F i z) x u v =
      ∑ i ∈ s, hermitianLevi (F i) x u v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hermitianLevi_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [hermitianLevi_add (hf i) (ContDiff.sum (fun j _ => hf j)),ih]

theorem pairedLevi (s : α → E) (c : α → ℝ) (hf : ContDiff ℝ ∞ f)
    (t : Finset α) (x u v : E) :
    hermitianLevi (fun z => f z + ∑ i ∈ t, (f (z+s i) + f (z-s i) + c i)) x u v =
      hermitianLevi f x u v +
        ∑ i ∈ t, (hermitianLevi f (x+s i) u v + hermitianLevi f (x-s i) u v) := by
  have hp (a : E) : ContDiff ℝ ∞ (fun z => f (z+a)) :=
    hf.comp (contDiff_id.add contDiff_const)
  have h (i : α) : ContDiff ℝ ∞ (fun z => f (z+s i) + f (z + -s i) + c i) :=
    ((hp _).add (hp _)).add contDiff_const
  simp only [sub_eq_add_neg]
  rw [hermitianLevi_add hf (ContDiff.sum fun i _ => h i),hermitianLevi_sum _ h]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [hermitianLevi_add ((hp _).add (hp _)) contDiff_const,hermitianLevi_const,add_zero,
    hermitianLevi_add (hp _) (hp _),hermitianLevi_shift,hermitianLevi_shift]

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {m : ℕ} (H : PolarizedModel P) (Q : QuarticLift I ℂ m)
    [Fintype α] [DecidableEq α]

theorem shiftSystem_levi (hQ : Q.represents P) (s : α → polarizationSpace H)
    (x u v : polarizationSpace H) :
    let B := basePotential H Q
    hermitianLevi (fsDifference H Q (shiftSystem H s) (shiftDegree α)) x u v =
      hermitianLevi B x u v +
      ∑ i, (hermitianLevi B (x+s i) u v + hermitianLevi B (x-s i) u v) := by
  rw [funext (shiftSystem_potential H Q s hQ)]
  exact pairedLevi s _ (basePotential_smooth H Q hQ) _ _ _ _

end
end Bogomolov
