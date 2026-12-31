import Bogomolov.Eigenframe
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
open Module Polynomial
namespace Bogomolov
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The real determinant is the square of the complex volume ratio.
It suffices to compare integral members nL+B of the pencil. -/
theorem charpoly_of_volumes {P Q : Module.End ℝ E}
    (h : ∀ n : ℕ, ((n:ℝ) • (1 : Module.End ℝ E) + P).det =
      ((n:ℝ) • (1 : Module.End ℝ E) + Q).det) : P.charpoly = Q.charpoly := by
  have hi : Function.Injective (fun n : ℕ => -(n:ℝ)) := by
    intro n m he
    exact_mod_cast neg_injective he
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨n,rfl⟩
  have he (R : Module.End ℝ E) : R.charpoly.eval (-(n:ℝ)) =
      (-1:ℝ) ^ finrank ℝ E * ((n:ℝ) • (1 : Module.End ℝ E) + R).det := by
    rw [LinearMap.eval_charpoly,Algebra.algebraMap_eq_smul_one,← LinearMap.det_smul,
      neg_one_smul,neg_smul,sub_eq_add_neg,neg_add]
  exact (he P).trans ((congrArg (fun x => (-1:ℝ)^finrank ℝ E * x) (h n)).trans (he Q).symm)

open MeasureTheory
variable {X ι κ V : Type*} [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
    [Fintype ι] [Fintype κ] [Nonempty V]

theorem simultaneous_frames_of_volumes [TopologicalSpace X]
    (M : V → TorusSample E X ι κ) [∀ v, (M v).ρ.IsOpenPosMeasure]
    {n : ℕ} (hn : finrank ℝ E = n)
    (hc : ∀ v (u : E), Continuous fun x => ∑ k, (inner ℝ u ((M v).T x k))^2)
    (hs : ∀ v, Submodule.span ℝ (Set.range (fun p : X × κ => (M v).T p.1 p.2)) = ⊤)
    (a : ℕ → ℝ)
    (h : ∀ v (m : ℕ), ((m:ℝ) • (1 : Module.End ℝ E) + (M v).mean).det = a m ^ 2) :
    ∃ q : Fin n → ℝ, (∀ i, 0 < q i) ∧ (∀ i, q i ≤ 1) ∧
      (∑ i, q i = (Fintype.card κ : ℝ)) ∧
      ∀ v, MeanDiagonal ((M v).frame hn) (M v).ρ (M v).T q :=
  simultaneous_frames M hn (fun v => (M v).full_tangent (hc v) (hs v))
    (fun v w => charpoly_of_volumes (fun m => (h v m).trans (h w m).symm))

end
end Bogomolov

