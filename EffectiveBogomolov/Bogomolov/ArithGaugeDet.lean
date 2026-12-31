import Bogomolov.ArithGaugeContinuous
import Mathlib.Topology.Instances.Matrix

/-! The local unit determinant is positive and attained. -/
namespace Bogomolov
open Set Matrix Real
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J] (N : ComplexGauge J)

theorem ComplexGauge.compact_det : IsCompact N.determinants := by
  let A := {z | N.size z ≤ 1}
  let S := Set.pi (univ : Set J) (fun _ => A)
  let m (x : J → J → ℂ) := Matrix.of fun i j => x j i
  have hs : IsCompact S := isCompact_univ_pi fun _ => N.compact
  have hm : Continuous m := continuous_matrix (fun i j =>
    (continuous_apply i).comp (continuous_apply j))
  have he : N.determinants = (fun x => ‖(m x).det‖) '' S := by
    ext r
    constructor
    · rintro ⟨Z,hZ,rfl⟩
      exact ⟨fun j i => Z i j,fun j _ => hZ j,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨m x,fun j => hx j (mem_univ _),rfl⟩
  rw [he]
  exact hs.image hm.matrix_det.norm

theorem ComplexGauge.det_le {Z : Matrix J J ℂ} (h : N.unitColumns Z) :
    ‖Z.det‖ ≤ N.unitDet := le_csSup N.compact_det.bddAbove (N.det_mem h)

theorem ComplexGauge.unitDet_exists :
    ∃ Z : Matrix J J ℂ, N.unitColumns Z ∧ ‖Z.det‖ = N.unitDet := by
  have h : N.unitColumns 0 := by
    intro j
    change N.size 0 ≤ 1
    rw [N.zero]
    exact zero_le_one
  exact N.compact_det.sSup_mem ⟨_,N.det_mem h⟩

theorem ComplexGauge.unitDet_pos : 0 < N.unitDet := by
  obtain ⟨C,hC,h⟩ := N.upper
  let Z := (C:ℂ)⁻¹ • (1 : Matrix J J ℂ)
  have hZ : N.unitColumns Z := by
    intro j
    have he : (fun i => Z i j) = (C:ℂ)⁻¹ • (fun i => (1 : Matrix J J ℂ) i j) := rfl
    rw [he,N.scale,norm_inv,Complex.norm_real,Real.norm_of_nonneg hC.le,
      inv_mul_le_iff₀ hC,mul_one]
    apply (h _).trans
    apply mul_le_of_le_one_right hC.le
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Matrix.one_apply]
    split <;> simp
  apply lt_of_lt_of_le _ (N.det_le hZ)
  rw [norm_pos_iff]
  unfold Z
  rw [Matrix.det_smul,Matrix.det_one,mul_one]
  exact pow_ne_zero _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hC.ne'))

theorem ComplexGauge.logDet_le {C : ℝ} (h : ∀ Z : Matrix J J ℂ, N.unitColumns Z →
    ‖Z.det‖ ≤ Real.exp C) : N.logDet ≤ C := by
  obtain ⟨Z,hZ,he⟩ := N.unitDet_exists
  exact (Real.log_le_iff_le_exp N.unitDet_pos).mpr (he ▸ h Z hZ)

end
end Bogomolov
