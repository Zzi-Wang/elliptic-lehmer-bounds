import Bogomolov.ArithBiEvaluation
import Bogomolov.ArithGeometricIndex
import Bogomolov.ArithDenseVolume

/-! A multiplier of two bihomogeneous series gives a height inequality
on a nonempty Zariski open subset. -/
namespace Bogomolov
open Set Module
noncomputable section
variable {Y I J F : Type*} [Field F] [Fintype I] [Fintype J]
    {P : Y → I → F} {Q : Y → J → F}

section Height
variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

theorem linear_height_witness {f g : Y → F}
    (h : ∀ j, ∃ w ∈ linearSeries P, f * (fun y => Q y j) = g * w) :
    ∃ C : ℝ, ∀ y, f y ≠ 0 → g y ≠ 0 → absHeight (Q y) ≤ C + absHeight (P y) := by
  classical
  choose w hw he using h
  have hex (j) := (Submodule.mem_span_range_iff_exists_fun F).mp (hw j)
  choose c hc using hex
  let A := fun t : J × I => c t.1 t.2
  refine ⟨Real.log (Nat.card I) + absHeight A,fun y hf hg => ?_⟩
  have ha : (f y / g y) • Q y = fun j => ∑ i, A (j,i) * P y i := by
    funext j
    have h₁ : f y * Q y j = g y * w j y := congrFun (he j) y
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,h₁,mul_div_cancel_left₀ _ hg,← hc j]
    simp [A,Finset.sum_apply]
  rw [← absHeight_smul (Q y) (div_ne_zero hf hg),ha]
  exact absHeight_linear A _

end Height

def BiWitness (P : Y → I → F) (Q : Y → J → F) (a b : Grid) : Prop :=
  ∃ f ∈ biSeries P Q a, f ≠ 0 ∧ ∃ g ∈ biSeries P Q b, g ≠ 0 ∧
    ∀ z ∈ biSeries P Q b, ∃ w ∈ biSeries P Q a, f*z = g*w

theorem BiWitness.height [CharZero F] [Algebra.IsAlgebraic ℚ F]
    (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ)
    {a b : Grid} (h : BiWitness P Q a b) :
    ∃ (U : Set Y) (C : ℝ), @IsOpen _ (zariski (diagonalSeries P Q)) U ∧ U.Nonempty ∧
      ∀ y ∈ U, b.1 * absHeight (P y) + b.2 * absHeight (Q y) ≤
        C + (a.1 * absHeight (P y) + a.2 * absHeight (Q y)) := by
  let _ := zariski (diagonalSeries P Q)
  have : PreirreducibleSpace Y := ⟨hi.2⟩
  obtain ⟨f,hf,hf',g,hg,hg',hw⟩ := h
  have ho := biSeries_open hp hq hf
  have ho' := biSeries_open hp hq hg
  have hn := nonempty_preirreducible_inter ho ho' (Function.ne_iff.mp hf') (Function.ne_iff.mp hg')
  rw [← scaledDiagonal_series P Q b.1 b.2,← scaledDiagonal_series P Q a.1 a.2] at hw
  obtain ⟨C,hC⟩ := linear_height_witness (P := scaledDiagonal P Q a.1 a.2)
    (Q := scaledDiagonal P Q b.1 b.2) (fun j => hw _ (coordinate_section _ j))
  refine ⟨_,C,ho.inter ho',hn,fun y hy => ?_⟩
  simpa only [scaledDiagonal_height hp hq] using hC y hy.1 hy.2

end
end Bogomolov

