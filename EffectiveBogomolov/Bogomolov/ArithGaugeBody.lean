import Bogomolov.ArithRealRows
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Algebra.Algebra.Hom.Rat

/-! Simultaneous real sections in the Minkowski space. Conjugation
takes the archimedean unit ball to the conjugate unit ball, including
at real places. -/
namespace Bogomolov
open Set Matrix Module
noncomputable section

variable {K L J T : Type*} [Field K] [Fintype L]

def archRow (v : K →+* ℂ) (B : L → J → K) (z : L → ℂ) (j : J) :=
  ∑ l, z l * v (B l j)

def archCombination (v : K →+* ℂ) (B : L → J → K) (z : L → ℝ) :=
  archRow v B (fun l => (z l:ℂ))

theorem archRow_conjugate (v : K →+* ℂ) (B : L → J → K) (z : L → ℂ) (b : Bool) :
    (2:ℂ) • archCombination v B (fun l => rowComponent b (z l)) =
      starRingEnd ℂ (rowUnit b) • archRow v B z +
      rowUnit b • ((starRingEnd ℂ) ∘ (archRow ((starRingEnd ℂ).comp v) B z)) := by
  funext j
  simp only [archCombination,archRow,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Function.comp_apply,
    map_sum,map_mul,RingHom.comp_apply,Complex.conj_conj,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_assoc,arith_component_pair,add_mul,mul_assoc,mul_assoc]

theorem ConjugateGauge.component_bound (G : ConjugateGauge K J)
    (B : L → J → K) (z : L → ℂ) (b : Bool)
    (h : ∀ v, (G.gauge v).size (archRow v B z) ≤ 1) (v : K →+* ℂ) :
    (G.gauge v).size (archCombination v B (fun l => rowComponent b (z l))) ≤ 1 := by
  apply arith_gauge_average (G.gauge v) b (h v) _ (archRow_conjugate v B z b)
  have he := G.conjugate v ((starRingEnd ℂ) ∘ (archRow ((starRingEnd ℂ).comp v) B z))
  rw [← he]
  simpa [Function.comp_def] using h ((starRingEnd ℂ).comp v)

variable [Fintype J] [DecidableEq J] [Fintype T] [DecidableEq T]
    [NumberField K]

def archBasisMatrix (e : T ≃ (K →ₐ[ℚ] ℂ)) (B : J × T → J → K) : Matrix (J × T) (J × T) ℂ :=
  Matrix.of fun i j => e j.2 (B i j.1)

omit [DecidableEq J] [DecidableEq T] in
theorem archBasisMatrix_apply (e : T ≃ (K →ₐ[ℚ] ℂ)) (B : J × T → J → K)
    (C : Matrix (J × T) (J × T) ℂ) (t : T) (i : J × T) (j : J) :
    (C * archBasisMatrix e B) i (j,t) = archRow (e t).toRingHom B (fun l => C i l) j := rfl

theorem ConjugateGauge.block_rows (G : ConjugateGauge K J) (e : T ≃ (K →ₐ[ℚ] ℂ))
    (B : J × T → J → K) (hB : (archBasisMatrix e B).det ≠ 0) :
    ∃ C : Matrix (J × T) (J × T) ℂ,
      (∀ i v, (G.gauge v).size (archRow v B (fun l => C i l)) ≤ 1) ∧
      ‖C.det‖ * ‖(archBasisMatrix e B).det‖ =
        ∏ t, (G.gauge (e t).toRingHom).unitDet := by
  choose Z hz he using fun t => (G.gauge (e t).toRingHom).unitDet_exists
  let V := Matrix.blockDiagonal (fun t => (Z t)ᵀ)
  let C := V * (archBasisMatrix e B)⁻¹
  have hc : C * archBasisMatrix e B = V := by
    rw [show C = V * (archBasisMatrix e B)⁻¹ from rfl,Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB),Matrix.mul_one]
  refine ⟨C,fun i v => ?_,?_⟩
  · obtain ⟨t,ht⟩ := e.surjective v.toRatAlgHom
    have hv : (e t).toRingHom = v := by rw [ht]; rfl
    rw [← hv]
    have h₀ : archRow (e t).toRingHom B (fun l => C i l) =
        fun j => if i.2 = t then Z t j i.1 else 0 := by
      funext j
      rw [← archBasisMatrix_apply,hc]
      simp only [V,Matrix.blockDiagonal_apply,Matrix.transpose_apply]
      split <;> simp_all only
    rw [h₀]
    by_cases hn : i.2 = t
    · simp only [hn,ite_true]
      exact hz _ _
    · simp only [hn,ite_false]
      exact ((G.gauge _).zero.le.trans zero_le_one)
  · rw [← norm_mul,← Matrix.det_mul,hc]
    unfold V
    rw [Matrix.det_blockDiagonal,norm_prod]
    exact Finset.prod_congr rfl fun t _ => by rw [Matrix.det_transpose,he]

theorem ConjugateGauge.real_rows (G : ConjugateGauge K J) (e : T ≃ (K →ₐ[ℚ] ℂ))
    (B : J × T → J → K) (hB : (archBasisMatrix e B).det ≠ 0) :
    ∃ M : Matrix (J × T) (J × T) ℝ,
      (∀ i v, (G.gauge v).size (archCombination v B (fun l => M i l)) ≤ 1) ∧
      (∏ t, (G.gauge (e t).toRingHom).unitDet) ≤
        2^Fintype.card (J × T) * |M.det| * ‖(archBasisMatrix e B).det‖ := by
  obtain ⟨C,hc,hc'⟩ := G.block_rows e B hB
  obtain ⟨p,hp⟩ := arith_choose_real_rows C
  refine ⟨componentRows C p,fun i v => G.component_bound B _ (p i) (hc i) v,?_⟩
  rw [← hc']
  exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

end
end Bogomolov
