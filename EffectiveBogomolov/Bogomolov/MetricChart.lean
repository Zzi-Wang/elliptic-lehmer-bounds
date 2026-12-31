import Bogomolov.MetricConnection

/-! Transition functions in the coordinate trivializations of O(1).
The quotients are holomorphic even though the fixed representatives
of projective points need not vary continuously. -/

open Filter Topology MvPolynomial
open scoped ContDiff
namespace Bogomolov
noncomputable section

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {m : ℕ} (H : PolarizedModel P) (Q : QuarticLift I ℂ m)

def metricCoordinate (i : I) (x : polarizationSpace H) := P (geoExp H x) i

def metricChart (i : I) : Set (polarizationSpace H) := {x | metricCoordinate H i x ≠ 0}

def metricTransition (i j : I) (x : polarizationSpace H) :=
  metricCoordinate H i x / metricCoordinate H j x

def metricChartPotential (i : I) := metricPotential H Q (X i) 1

def metricChartForm (i : I) := metricConnection (metricChartPotential H Q i)

variable {i j : I} {x : polarizationSpace H}

theorem metricChart_open (i : I) : IsOpen (metricChart H i) := by
  let _ := geoTopology H.toKummerPresentation
  have h := (geo_basic_open H.toKummerPresentation (isHomogeneous_X ℂ i)).preimage
    (geoExp_continuous H)
  simpa [metricChart,metricCoordinate,Set.preimage] using h

theorem metricChart_cover (x : polarizationSpace H) : ∃ i, x ∈ metricChart H i :=
  Function.ne_iff.mp (H.nonzero _)

theorem metricCoordinate_periodic (i : I) (u : polarizationSpace H) (hu : u ∈ (geoExp H).ker)
    (x : polarizationSpace H) : metricCoordinate H i (x+u) = metricCoordinate H i x := by
  rw [metricCoordinate,metricCoordinate,map_add,show geoExp H u = 0 from hu,add_zero]

theorem metricTransition_analytic (hj : x ∈ metricChart H j) (i : I) :
    AnalyticAt ℂ (metricTransition H i j) x := by
  obtain ⟨p,hp,he⟩ := geoExp_holomorphic H x
  obtain ⟨a,ha,hx⟩ := he.self_of_nhds
  have hn : p x j ≠ 0 := by
    rw [hx,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero ha hj
  apply ((geo_analytic_coord hp i).fun_div (geo_analytic_coord hp j) hn).congr
  filter_upwards [he] with z hz
  obtain ⟨b,hb,hz⟩ := hz
  rw [hz,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_div_mul_left _ _ hb]
  rfl

theorem metricChartPotential_periodic (i : I) (u : polarizationSpace H) (hu : u ∈ (geoExp H).ker)
    (x : polarizationSpace H) : metricChartPotential H Q i (x+u) = metricChartPotential H Q i x := by
  unfold metricChartPotential metricPotential metricLocalSection
  rw [map_add,show geoExp H u = 0 from hu,add_zero]

theorem metricChartForm_periodic (i : I) (u : polarizationSpace H) (hu : u ∈ (geoExp H).ker)
    (v x : polarizationSpace H) : metricChartForm H Q i v (x+u) = metricChartForm H Q i v x := by
  unfold metricChartForm metricConnection
  rw [← fderiv_comp_add_right (𝕜 := ℝ) (f := metricChartPotential H Q i) u]
  simp_rw [metricChartPotential_periodic H Q i u hu]

variable (hQ : Q.represents P)
include hQ

theorem metricChartPotential_smooth (hi : x ∈ metricChart H i) :
    ContDiffAt ℝ ∞ (metricChartPotential H Q i) x :=
  metricPotential_smooth H Q hQ (isHomogeneous_X _ i) (by rw [eval_X]; exact hi)

theorem metricChartPotential_eq (hi : x ∈ metricChart H i) :
    metricChartPotential H Q i x =
      Q.green complexValue (P (geoExp H x)) - Real.log ‖metricCoordinate H i x‖ := by
  rw [metricChartPotential,metricPotential,metricLocalSection,geoClass,
    Q.sectionLog_mk complexValue (isHomogeneous_X _ i)
      (Q.valid_of_represents hQ (geoExp H x)) (by rw [eval_X]; exact hi),
    eval_X,Nat.cast_one,one_mul]
  rfl

theorem metricChartPotential_change (hi : x ∈ metricChart H i) (hj : x ∈ metricChart H j) :
    metricChartPotential H Q i x =
      metricChartPotential H Q j x - Real.log ‖metricTransition H i j x‖ := by
  rw [metricChartPotential_eq H Q hQ hi,metricChartPotential_eq H Q hQ hj,metricTransition,
    norm_div,Real.log_div (norm_ne_zero_iff.mpr hi) (norm_ne_zero_iff.mpr hj)]
  ring

theorem metricChartForm_change (hi : x ∈ metricChart H i) (hj : x ∈ metricChart H j)
    (v : polarizationSpace H) :
    metricChartForm H Q i v x - metricChartForm H Q j v x =
      (metricTransition H i j x)⁻¹ * fderiv ℂ (metricTransition H i j) x v := by
  apply metricConnection_change
    ((metricChartPotential_smooth H Q hQ hj).differentiableAt (by simp))
    (metricTransition_analytic H hj i) (div_ne_zero hi hj)
  filter_upwards [(metricChart_open H i).eventually_mem hi,
    (metricChart_open H j).eventually_mem hj] with z h₁ h₂
  exact metricChartPotential_change H Q hQ h₁ h₂

theorem metricChartForm_contDiff (hi : x ∈ metricChart H i) (u : polarizationSpace H) :
    ContDiffAt ℝ 1 (metricChartForm H Q i u) x :=
  metricConnection_contDiff ((metricChartPotential_smooth H Q hQ hi).of_le (by simp)) _

theorem metricChartForm_curl (hi : x ∈ metricChart H i) (u v : polarizationSpace H) :
    fderiv ℝ (metricChartForm H Q i v) x u - fderiv ℝ (metricChartForm H Q i u) x v =
      Complex.mk 0 (-2 * Real.pi * metricOmega H Q u v) := by
  have h := metricConnection_curl ((metricChartPotential_smooth H Q hQ hi).of_le
    (by simp : (2:ℕ∞ω) ≤ ∞)) u v
  unfold metricChartPotential at h
  rw [metricPotential_levi H Q hQ (isHomogeneous_X _ i)
    (by rw [eval_X]; exact hi),Nat.cast_one,one_mul] at h
  exact h

end
end Bogomolov
