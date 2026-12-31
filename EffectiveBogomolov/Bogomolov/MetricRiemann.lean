import Bogomolov.MetricPositive
import Bogomolov.GeoTanEuclidean

/-! The positive Hermitian form of the canonical metric. We use the
convention conjugate linear in the first variable. The alternating
real form is its imaginary part, so Ω(u,iu) is positive. -/

open Module InnerProductSpace
open scoped ComplexConjugate RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {m : ℕ} (H : PolarizedModel P) (Q : QuarticLift I ℂ m)

abbrev polarizationSpace := ↥(geoLie H.toKummerPresentation)

theorem canonicalLevi_add (u v w : (polarizationSpace H)) :
    canonicalLevi H Q (u+v) w = canonicalLevi H Q u w + canonicalLevi H Q v w :=
  leviPair_add _ _ _ _ _

theorem canonicalLevi_smul (a : ℝ) (u v : (polarizationSpace H)) :
    canonicalLevi H Q (a • u) v = a * canonicalLevi H Q u v := by
  let f := Q.green complexValue ∘ metricOriginFrame H
  let T := fderiv ℝ (fderiv ℝ f) 0
  have he (u v : (polarizationSpace H)) : T (a • u) v = a * T u v := by rw [map_smul]; rfl
  change (T (a • u) v + T (Complex.I • (a • u)) (Complex.I • v))/(2*Real.pi) =
    a * ((T u v + T (Complex.I • u) (Complex.I • v))/(2*Real.pi))
  rw [smul_comm Complex.I a,he,he]
  ring

theorem canonicalLevi_zero (u : (polarizationSpace H)) : canonicalLevi H Q 0 u = 0 := by
  simpa using canonicalLevi_smul H Q 0 u u

theorem canonicalLevi_neg (u v : (polarizationSpace H)) : canonicalLevi H Q (-u) v = -canonicalLevi H Q u v := by
  have h := canonicalLevi_add H Q (-u) u v
  rw [neg_add_cancel,canonicalLevi_zero] at h
  exact eq_neg_iff_add_eq_zero.mpr h.symm

theorem canonicalLevi_rotate (u v : (polarizationSpace H)) :
    canonicalLevi H Q (Complex.I • u) (Complex.I • v) = canonicalLevi H Q u v :=
  leviPair_rotate _ _ _ _

theorem canonicalLevi_complex (u v : (polarizationSpace H)) :
    canonicalLevi H Q (Complex.I • u) v = -canonicalLevi H Q u (Complex.I • v) := by
  have h := canonicalLevi_rotate H Q (Complex.I • u) v
  rw [smul_smul,Complex.I_mul_I,neg_smul,one_smul,canonicalLevi_neg] at h
  exact h.symm

def metricOmega (u v : (polarizationSpace H)) := canonicalLevi H Q (Complex.I • u) v

def metricHermitian (u v : (polarizationSpace H)) : ℂ :=
  ⟨canonicalLevi H Q u v, metricOmega H Q u v⟩

theorem metricOmega_rotate (u v : (polarizationSpace H)) :
    metricOmega H Q (Complex.I • u) (Complex.I • v) = metricOmega H Q u v :=
  canonicalLevi_rotate H Q _ _

theorem metricOmega_mixed (u v : (polarizationSpace H)) :
    metricOmega H Q u (Complex.I • v) = canonicalLevi H Q u v :=
  canonicalLevi_rotate H Q u v

theorem metricHermitian_add (u v w : (polarizationSpace H)) :
    metricHermitian H Q (u+v) w = metricHermitian H Q u w + metricHermitian H Q v w := by
  apply Complex.ext <;> simp [metricHermitian,metricOmega,smul_add,canonicalLevi_add]

theorem metricHermitian_smul (a : ℂ) (u v : (polarizationSpace H)) :
    metricHermitian H Q (a • u) v = conj a * metricHermitian H Q u v := by
  have e : a • u = a.re • u + a.im • (Complex.I • u) := by
    conv_lhs => rw [← Complex.re_add_im a,add_smul,mul_smul]
    exact congrArg₂ (· + ·) (IsScalarTower.algebraMap_smul ℂ a.re u)
      (IsScalarTower.algebraMap_smul ℂ a.im (Complex.I • u))
  rw [e,metricHermitian_add]
  apply Complex.ext <;> simp [metricHermitian,metricOmega,canonicalLevi_smul,smul_comm Complex.I (_:ℝ),
    smul_smul,Complex.I_mul_I,canonicalLevi_neg]

variable (hQ : Q.represents P)

include hQ

theorem canonicalLevi_symm (u v : (polarizationSpace H)) :
    canonicalLevi H Q u v = canonicalLevi H Q v u :=
  leviPair_symmetric (((metricOriginFrame_spec H).green_smooth H Q hQ
    (metricOriginFrame_spec H)).of_le (by simp)) _ _

theorem metricOmega_skew (u v : (polarizationSpace H)) : metricOmega H Q u v = -metricOmega H Q v u := by
  rw [metricOmega,metricOmega,canonicalLevi_complex,canonicalLevi_symm H Q hQ u]

theorem metricOmega_self (u : (polarizationSpace H)) : metricOmega H Q u u = 0 := by
  linarith [metricOmega_skew H Q hQ u u]

theorem metricOmega_pos (u : (polarizationSpace H)) (hu : u ≠ 0) : 0 < metricOmega H Q u (Complex.I • u) := by
  rw [metricOmega_mixed]
  exact canonicalLevi_pos H Q hQ u hu

theorem metricHermitian_symm (u v : (polarizationSpace H)) :
    conj (metricHermitian H Q v u) = metricHermitian H Q u v := by
  apply Complex.ext
  · exact canonicalLevi_symm H Q hQ v u
  · exact (metricOmega_skew H Q hQ u v).symm

theorem canonicalLevi_nonneg (u : (polarizationSpace H)) : 0 ≤ canonicalLevi H Q u u := by
  by_cases hu : u = 0
  · rw [hu,canonicalLevi_zero]
  exact (canonicalLevi_pos H Q hQ _ hu).le

theorem canonicalLevi_definite (u : (polarizationSpace H)) (h : canonicalLevi H Q u u = 0) : u = 0 := by
  by_contra hu
  exact (canonicalLevi_pos H Q hQ _ hu).ne' h

@[instance_reducible] def canonicalRealCore (hQ : Q.represents P) : InnerProductSpace.Core ℝ (polarizationSpace H) where
  inner := canonicalLevi H Q
  conj_inner_symm x y := canonicalLevi_symm H Q hQ y x
  re_inner_nonneg x := canonicalLevi_nonneg H Q hQ x
  add_left x y z := canonicalLevi_add H Q x y z
  smul_left x y r := canonicalLevi_smul H Q r x y
  definite := canonicalLevi_definite H Q hQ

@[instance_reducible] def canonicalComplexCore (hQ : Q.represents P) : InnerProductSpace.Core ℂ (polarizationSpace H) where
  inner := metricHermitian H Q
  conj_inner_symm := metricHermitian_symm H Q hQ
  re_inner_nonneg x := canonicalLevi_nonneg H Q hQ x
  add_left := metricHermitian_add H Q
  smul_left x y r := metricHermitian_smul H Q r x y
  definite x hx := canonicalLevi_definite H Q hQ x (congrArg Complex.re hx)

end
end Bogomolov
