import Bogomolov.ArithBiEvaluation
import Bogomolov.ArithSliceVolume
import Bogomolov.ArithRegularCurve

/-! On integral rays the bivariate determinant is exactly a usual
Hilbert determinant after a permutation of the monomials. -/
namespace Bogomolov
open Set Filter Module Topology
noncomputable section

variable {Y I J F : Type*} [Field F]

def biFlatten (I J : Type*) (a b n : ℕ) :
    (Fin n → (Fin a → I) × (Fin b → J)) ≃ ((Fin (n*a) → I) × (Fin (n*b) → J)) :=
  (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin a → I) (fun _ => Fin b → J)).trans
    (Equiv.prodCongr (flattenMonomial I n a) (flattenMonomial J n b))

theorem biFlatten_apply (P : Y → I → F) (Q : Y → J → F) (a b n : ℕ)
    (y : Y) (i : Fin n → (Fin a → I) × (Fin b → J)) :
    seriesPower (scaledDiagonal P Q a b) n y i =
      scaledDiagonal P Q (n*a) (n*b) y (biFlatten I J a b n i) := by
  have h := seriesPower_diagonal (seriesPower P a) (seriesPower Q b) n y
    (fun j => (i j).1) (fun j => (i j).2)
  rw [seriesPower_flatten,seriesPower_flatten] at h
  exact h.symm

theorem biEvaluation_ray (P : Y → I → F) (Q : Y → J → F) (a b n : ℕ) :
    evaluationSpace (scaledDiagonal P Q a b) n =
      (biEvaluation P Q (n*a,n*b)).map
        (LinearEquiv.funCongrLeft F F (biFlatten I J a b n)).toLinearMap := by
  rw [evaluationSpace,biEvaluation,Submodule.map_span,← Set.range_comp]
  exact congrArg (Submodule.span F) (congrArg Set.range
    (funext fun y => funext fun i => biFlatten_apply P Q a b n y i))

variable [Fintype I] [Fintype J] [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem biHeight_ray (P : Y → I → F) (Q : Y → J → F) (a b n : ℕ) :
    biHeight P Q (a*n,b*n) = grassHeight (evaluationSpace (scaledDiagonal P Q a b) n) := by
  rw [biEvaluation_ray,grassHeight_reindex,Nat.mul_comm n a,Nat.mul_comm n b]
  rfl

variable [IsAlgClosed F] {P : Y → I → F} {Q : Y → J → F} {a b e r : ℕ}

omit [Fintype I] [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem scaledDiagonal_integral (h : RegularSeries Q P e)
    (hi : @IsIrreducible Y (zariski Q) univ) (a b : ℕ) :
    @IsIrreducible Y (zariski (scaledDiagonal P Q a b)) univ := by
  exact ((h.power a).diagonal ((RegularSeries.refl Q).power b)).irreducible hi

theorem biHeight_ray_limit (h : RegularSeries Q P e)
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski Q) univ) (hr : dimension Q univ = r)
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ => biHeight P Q (a*n,b*n)/(n:ℝ)^(r+1))
      atTop (𝓝 (projectiveVolume (scaledDiagonal P Q a b)/(r+1).factorial)) := by
  let R := scaledDiagonal P Q a b
  have h₁ := scaledDiagonal_nonzero hp hq a b
  have h₂ := scaledDiagonal_integral h hi a b
  have h₃ := (scaledDiagonal_dimension hp hq
    ((h.diagonal (RegularSeries.refl Q)).irreducible hi) ha hb).trans
    ((h.diagonal_dimension hq hp hi).trans hr)
  have h₄ := pieceHeight_tendsto h₁ h₂ h₃
  have he : Function.Surjective (fun x : (univ : Set Y) => x.val) :=
    fun x => ⟨⟨x,mem_univ _⟩,rfl⟩
  have h₅ (n : ℕ) : pieceHeight R univ n = grassHeight (evaluationSpace R n) :=
    congrArg (fun W => grassHeight W) (evaluation_onto R he n)
  have h₆ : locusVolume R univ = projectiveVolume R := by
    rw [locusVolume_formula h₁ h₂,projectiveVolume_formula h₁ h₂]
    have hm : hilbertMean (fun x : (univ : Set Y) => R x) = hilbertMean R :=
      funext (hilbertMean_surjective R he)
    rw [projectiveMean,projectiveMean,hm]
  change Tendsto (fun n : ℕ => pieceHeight R univ n / (n:ℝ)^(r+1))
    atTop (𝓝 (locusVolume R univ / (r+1).factorial)) at h₄
  simp only [h₅,h₆] at h₄
  simp only [biHeight_ray]
  exact h₄

end
end Bogomolov
