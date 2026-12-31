import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp

/-! Radial cutoff and first variation of a stationary measure.
All tangent planes are real; the real dimension is 2d. -/
open MeasureTheory Filter Topology Metric Set
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

def cutoff (c u : ℝ) := Real.smoothTransition ((1-u)/(1-c))

theorem cutoff_smooth (c : ℝ) : ContDiff ℝ 1 (cutoff c) := by
  unfold cutoff
  exact (Real.smoothTransition.contDiff (n := 1)).comp (by fun_prop)

theorem cutoff_one {c u : ℝ} (hc : c < 1) (hu : u ≤ c) : cutoff c u = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by linarith : 0 < 1-c)]
  linarith

theorem cutoff_zero {c u : ℝ} (hc : c < 1) (hu : 1 ≤ u) : cutoff c u = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem cutoff_deriv_zero {c u : ℝ} (hc : c < 1) (hu : 1 < u) : deriv (cutoff c) u = 0 := by
  have he : cutoff c =ᶠ[𝓝 u] (fun _ => 0) :=
    (eventually_gt_nhds hu).mono fun _ h => cutoff_zero hc h.le
  rw [he.deriv_eq,deriv_const]

theorem cutoff_antitone {c : ℝ} (hc : c < 1) : Antitone (cutoff c) := by
  intro x y h
  exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right
    (sub_le_sub_left h 1) (by linarith))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} {c s : ℝ}

def radial (d : ℕ) (z : E) (c s : ℝ) (y : E) :=
  s^d * cutoff c (s * ‖y-z‖^2)

def radialRate (d : ℕ) (z : E) (c s : ℝ) (y : E) :=
  (d:ℝ)*s^(d-1)*cutoff c (s*‖y-z‖^2) +
    s^d * (deriv (cutoff c) (s*‖y-z‖^2) * ‖y-z‖^2)

def radialField (z : E) (c s : ℝ) (y : E) :=
  cutoff c (s*‖y-z‖^2) • (y-z)

def tangentialDiv (T : E → Fin (2*d) → E) (V : E → E) (y : E) :=
  ∑ i, ⟪T y i, fderiv ℝ V y (T y i)⟫

omit [InnerProductSpace ℝ E] in
theorem radial_deriv (d : ℕ) (z : E) (c s : ℝ) (y : E) :
    HasDerivAt (fun a => radial d z c a y) (radialRate d z c s y) s := by
  have ha : HasDerivAt (fun a => a*‖y-z‖^2) (‖y-z‖^2) s := by
    simpa using (hasDerivAt_id' s).mul_const (‖y-z‖^2)
  exact (hasDerivAt_pow d s).mul
    (((cutoff_smooth c).differentiable one_ne_zero _).hasDerivAt.comp s ha)

omit [InnerProductSpace ℝ E] in
theorem radial_continuous (d : ℕ) (z : E) (c : ℝ) :
    Continuous (fun p : ℝ × E => radial d z c p.1 p.2) := by
  unfold radial
  have := (cutoff_smooth c).continuous
  fun_prop

omit [InnerProductSpace ℝ E] in
theorem rate_continuous (d : ℕ) (z : E) (c : ℝ) :
    Continuous (fun p : ℝ × E => radialRate d z c p.1 p.2) := by
  have := (cutoff_smooth c).continuous_deriv le_rfl
  have := (cutoff_smooth c).continuous
  unfold radialRate
  fun_prop

theorem field_smooth (z : E) (c s : ℝ) : ContDiff ℝ 1 (radialField z c s) := by
  have h : ContDiff ℝ 1 (fun y : E => y-z) := contDiff_id.sub contDiff_const
  exact ((cutoff_smooth c).comp ((contDiff_const (c := s)).mul (h.norm_sq ℝ))).smul h

theorem field_derivative (z y v : E) (c s : ℝ) :
    ⟪v,fderiv ℝ (radialField z c s) y v⟫ =
      cutoff c (s*‖y-z‖^2)*‖v‖^2 +
        (2*s*deriv (cutoff c) (s*‖y-z‖^2))*⟪v,y-z⟫^2 := by
  have hy := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const z
  have hu := hy.norm_sq.const_smul s
  have hk := ((cutoff_smooth c).differentiable one_ne_zero
    (s*‖y-z‖^2)).hasDerivAt.comp_hasFDerivAt y hu
  have ht := (hk.fun_smul hy).fderiv
  unfold radialField
  rw [show fderiv ℝ (fun x => cutoff c (s*‖x-z‖^2) • (x-z)) y = _ from ht]
  change ⟪v,cutoff c (s*‖y-z‖^2) • v +
    (deriv (cutoff c) (s*‖y-z‖^2) * (s * ((2:ℕ) • ⟪y-z,v⟫))) • (y-z)⟫ = _
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_comm (y-z) v,two_smul]
  ring

theorem rate_le_divergence (T : E → Fin (2*d) → E) (z y : E) (hc : c < 1)
    (hs : 0 < s) (ho : Orthonormal ℝ (T y)) :
    radialRate d z c s y ≤ s^d / (2*s) * tangentialDiv T (radialField z c s) y := by
  have he : tangentialDiv T (radialField z c s) y =
      (2*d:ℝ)*cutoff c (s*‖y-z‖^2) + (2*s*deriv (cutoff c) (s*‖y-z‖^2)) *
        ∑ i, ⟪T y i,y-z⟫^2 := by
    unfold tangentialDiv
    simp_rw [field_derivative, ho.norm_eq_one, one_pow, mul_one]
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum]
    simp
  have hb := ho.sum_inner_products_le (s := Finset.univ) (y-z)
  simp only [Real.norm_eq_abs,sq_abs] at hb
  have hl := mul_le_mul_of_nonpos_left hb ((cutoff_antitone hc).deriv_nonpos
    (x := s * ‖y-z‖^2))
  have hd : (d:ℝ)*s^(d-1) = (d:ℝ)*s^d/s := by
    cases d with
    | zero => simp
    | succ d => rw [Nat.succ_sub_one,pow_succ]; field_simp
  rw [he,radialRate,hd]
  apply le_trans (b := (d:ℝ)*s^d/s*cutoff c (s*‖y-z‖^2) +
    s^d*(deriv (cutoff c) (s*‖y-z‖^2) * ∑ i, ⟪T y i,y-z⟫^2))
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (by positivity))
  · exact le_of_eq (by field_simp)

end
end Bogomolov
