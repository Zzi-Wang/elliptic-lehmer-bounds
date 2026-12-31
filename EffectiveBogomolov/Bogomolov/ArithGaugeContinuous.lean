import Bogomolov.ArithComplexGauge
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Every complex gauge in finite dimension has bounded distortion
against the coordinate sup norm. -/
namespace Bogomolov
open Set Module Finset Metric
noncomputable section

variable {J : Type*} (N : ComplexGauge J)

theorem ComplexGauge.sum_le {I : Type*} (s : Finset I) (z : I → J → ℂ) :
    N.size (∑ i ∈ s, z i) ≤ ∑ i ∈ s, N.size (z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [N.zero]
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (N.triangle _ _).trans (add_le_add le_rfl ih)

theorem ComplexGauge.dist_le (x y : J → ℂ) :
    dist (N.size x) (N.size y) ≤ N.size (x-y) := by
  have h₁ := N.triangle (x-y) y
  have h₂ := N.triangle ((-1:ℂ) • (x-y)) x
  rw [sub_add_cancel] at h₁
  rw [N.scale,neg_one_smul,neg_sub,sub_add_cancel,norm_neg,norm_one,one_mul] at h₂
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith

variable [Fintype J]

theorem ComplexGauge.upper :
    ∃ C : ℝ, 0 < C ∧ ∀ z, N.size z ≤ C*‖z‖ := by
  let B := Pi.basisFun ℂ J
  have hc : 0 ≤ ∑ i, N.size (B i) := sum_nonneg fun _ _ => N.nonneg _
  refine ⟨(∑ i, N.size (B i))+1,by positivity,fun z => ?_⟩
  have he : (∑ i, z i • B i) = z := B.sum_repr _
  calc
    N.size z = N.size (∑ i, z i • B i) := by rw [he]
    _ ≤ ∑ i, N.size (z i • B i) := N.sum_le _ _
    _ ≤ ∑ i, N.size (B i)*‖z‖ := by
      refine sum_le_sum fun i _ => ?_
      rw [N.scale,mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z i) (N.nonneg _)
    _ ≤ _ := by rw [← sum_mul];gcongr;linarith

theorem ComplexGauge.continuous : Continuous N.size := by
  obtain ⟨C,hC,h⟩ := N.upper
  have hl : LipschitzWith ⟨C,hC.le⟩ N.size := LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm x y]
    exact (N.dist_le x y).trans (h _)
  exact hl.continuous

theorem ComplexGauge.lower : ∃ C : ℝ, 0 < C ∧ ∀ z, ‖z‖ ≤ C*N.size z := by
  rcases isEmpty_or_nonempty J with h|h
  · refine ⟨1,one_pos,fun z => ?_⟩
    rw [Subsingleton.elim z 0,N.zero,norm_zero,mul_zero]
  obtain ⟨x,hx,hm⟩ := (isCompact_sphere (0 : J → ℂ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) N.continuous.continuousOn
  have hnx : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hp := N.positive x (norm_ne_zero_iff.mp (hnx.trans_ne one_ne_zero))
  refine ⟨(N.size x)⁻¹,inv_pos.mpr hp,fun z => ?_⟩
  by_cases hz : z = 0
  · rw [hz,N.zero,norm_zero,mul_zero]
  have h₀ := norm_pos_iff.mpr hz
  have h₁ : N.size x ≤ N.size (((‖z‖:ℂ))⁻¹ • z) := hm (show ((‖z‖:ℂ))⁻¹ • z ∈
      sphere (0 : J → ℂ) 1 from mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg h₀.le,inv_mul_cancel₀ h₀.ne']))
  rw [N.scale,norm_inv,Complex.norm_real,Real.norm_of_nonneg h₀.le,
    le_inv_mul_iff₀ h₀] at h₁
  rw [le_inv_mul_iff₀ hp,mul_comm]
  exact h₁

theorem ComplexGauge.compact : IsCompact {z | N.size z ≤ 1} := by
  obtain ⟨C,hC,h⟩ := N.lower
  refine (isCompact_closedBall (0 : J → ℂ) C).of_isClosed_subset
    (isClosed_le N.continuous continuous_const) fun z hz => ?_
  rw [mem_closedBall,dist_zero_right]
  exact (h z).trans (mul_le_of_le_one_right hC.le hz)

end
end Bogomolov
