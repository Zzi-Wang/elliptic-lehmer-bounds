import Bogomolov.MetricPlaces
import Mathlib.RingTheory.Polynomial.GaussNorm

/-! Normalized Green functions on the projective line. We use the affine
chart with infinity represented by none. At a repeated point, the tangent
frame of the chart supplies the regularized determinant one. -/
namespace Bogomolov
open Filter NumberField Real Polynomial
noncomputable section
variable {K : Type*} [Field K]

def lineLift (p : Option K) : Fin 2 → K :=
  match p with
  | none => ![0,1]
  | some a => ![1,a]

theorem lineLift_nonzero (p : Option K) : lineLift p ≠ 0 := by
  cases p with
  | none => exact Function.ne_iff.mpr ⟨1,one_ne_zero⟩
  | some a => exact Function.ne_iff.mpr ⟨0,one_ne_zero⟩

def lineBracket (p q : Option K) :=
  lineLift p 0 * lineLift q 1 - lineLift p 1 * lineLift q 0

theorem lineBracket_zero (p q : Option K) : lineBracket p q = 0 ↔ p = q := by
  cases p <;> cases q <;> simp [lineBracket,lineLift,sub_eq_zero,eq_comm]

open scoped Classical in
def lineFrame (p q : Option K) := if p = q then (1:K) else lineBracket p q

theorem lineFrame_nonzero (p q : Option K) : lineFrame p q ≠ 0 := by
  classical
  by_cases h : p = q
  · simp [lineFrame,h]
  · simp [lineFrame,h,lineBracket_zero]

def linePolynomial : Option K → K[X]
  | none => 1
  | some a => X - C a

variable (v : AbsoluteValue K ℝ)

def lineModulus (p : Option K) (t : ℝ) : ℝ :=
  match p with
  | none => 0
  | some a => log (max (exp t) (v a))

def lineGreen (p q : Option K) :=
  lineModulus v p 0 + lineModulus v q 0 - log (v (lineFrame p q))

def lineGreenMean (p : Option K) (t : ℝ) :=
  lineModulus v p 0 + max t 0 - lineModulus v p t

theorem lineModulus_zero (p : Option K) : lineModulus v p 0 = coordLog v (lineLift p) := by
  have he : coordNorm v (lineLift p) = max (v (lineLift p 0)) (v (lineLift p 1)) := by
    apply le_antisymm
    · apply coordNorm_le v (le_max_of_le_left (v.nonneg _))
      exact Fin.forall_fin_two.mpr ⟨le_max_left _ _,le_max_right _ _⟩
    · exact max_le (Finite.le_ciSup_of_le 0 le_rfl) (Finite.le_ciSup_of_le 1 le_rfl)
  rw [coordLog,he]
  cases p <;> simp [lineModulus,lineLift]

theorem lineGreenMean_zero (p : Option K) : lineGreenMean v p 0 = 0 := by
  simp [lineGreenMean]

theorem gauss_affine (a : K) (r : ℝ) (hr : 0 ≤ r) :
    (X - C a).gaussNorm v r = max r (v a) := by
  have he (i : ℕ) := Polynomial.le_gaussNorm v (X - C a) hr i
  apply le_antisymm
  · obtain ⟨i,h⟩ := Polynomial.exists_eq_gaussNorm v r (X - C a)
    rw [h]
    by_cases h0 : i = 0
    · subst i
      simp
    by_cases h1 : i = 1
    · subst i
      simp
    simp only [coeff_sub,coeff_X,coeff_C,ite_eq_right h0,ite_eq_right h1,
      sub_zero,map_zero,zero_mul]
    exact le_max_of_le_left hr
  · apply max_le
    · simpa using he 1
    · simpa using he 0

theorem lineModulus_gauss (p : Option K) (t : ℝ) :
    lineModulus v p t = log ((linePolynomial p).gaussNorm v (exp t)) := by
  cases p with
  | none =>
    rw [linePolynomial,← Polynomial.C_1,Polynomial.gaussNorm_C,map_one,Real.log_one]
    rfl
  | some a => rw [linePolynomial,gauss_affine v a _ (exp_pos _).le];rfl

theorem lineGreenMean_gauss (p : Option K) (t : ℝ) :
    lineGreenMean v p t = coordLog v (lineLift p) + max t 0 -
      log ((linePolynomial p).gaussNorm v (exp t)) := by
  rw [lineGreenMean,lineModulus_zero,lineModulus_gauss]


variable [NumberField K]

theorem lineModulus_support (p : Option K) :
    finiteLocalSupport (fun w => lineModulus w p 0) := by
  simp_rw [lineModulus_zero]
  exact coordLog_support (lineLift_nonzero _)

theorem lineFrame_support (p q : Option K) :
    finiteLocalSupport (fun w => log (w (lineFrame p q))) :=
  (unit_outside (lineFrame_nonzero p q)).mono fun _ h => (congrArg Real.log h).trans Real.log_one

theorem lineGreen_support (p q : Option K) :
    finiteLocalSupport (fun w => lineGreen w p q) :=
  ((lineModulus_support p).add (lineModulus_support q)).sub (lineFrame_support p q)

theorem lineGreen_product (p q : Option K) :
    placeMean (fun w => lineGreen w p q) =
      normalizedHeight (lineLift p) + normalizedHeight (lineLift q) := by
  unfold lineGreen
  rw [placeMean_sub ((lineModulus_support p).add (lineModulus_support q)) (lineFrame_support p q),
    placeMean_add (lineModulus_support p) (lineModulus_support q),
    placeMean_principal (lineFrame_nonzero p q),sub_zero]
  simp_rw [lineModulus_zero]
  rw [placeMean_coordLog (lineLift_nonzero _),placeMean_coordLog (lineLift_nonzero _)]

end
end Bogomolov
