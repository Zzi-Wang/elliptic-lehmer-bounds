import Bogomolov.ArithGaugeIntegral
import Bogomolov.ArithLatticeProfile

/-! Real simultaneous unit rows and dyadic counting give integral
number-field sections with controlled norms at every embedding. -/
namespace Bogomolov
open Set Module Matrix Real
noncomputable section

variable {J L K : Type*} [Field K] [NumberField K] [Fintype L]
    {M : Submodule ℤ (J → K)} (B : Basis L ℤ M)

def latticeRows (Z : Matrix L L ℤ) (i : L) : M := ∑ l, Z i l • B l

omit [NumberField K] in
theorem latticeRows_det [DecidableEq L] (Z : Matrix L L ℤ) :
    B.det (latticeRows B Z) = Z.det := by
  have h : B.toMatrix (latticeRows B Z) = Zᵀ := by
    ext i j
    rw [Basis.toMatrix_apply,latticeRows,map_sum]
    simp [Finsupp.single_apply]
  rw [Basis.det_apply,h,Matrix.det_transpose]

omit [NumberField K] in
theorem latticeRows_arch (Z : Matrix L L ℤ) (i : L) (v : K →+* ℂ) :
    v ∘ (latticeRows B Z i).val = archCombination v (fun k => (B k).val)
      (fun l => (Z i l:ℝ)) := by
  funext j
  simp [latticeRows,archCombination,archRow,zsmul_eq_mul]

omit [NumberField K] in
theorem arch_rational_sum [CharZero K] (N : ComplexGauge J)
    (v : K →+* ℂ) (w : L → J → K) {D : ℝ} (hd : 0 < D)
    (hw : ∀ l, N.size (v ∘ w l) ≤ D)
    (q : L → ℚ) {k : ℕ} (hq : ∀ l, |q l| ≤ ((2:ℚ)^k)⁻¹) :
    N.size (v ∘ (∑ l, (q l:K) • w l)) ≤ Fintype.card L * D * ((2:ℝ)^k)⁻¹ := by
  have he : v ∘ (∑ l, (q l:K) • w l) = ∑ l, (q l:ℂ) • (v ∘ w l) := by
    ext j
    simp [Finset.sum_apply]
  rw [he]
  apply (N.sum_le _ _).trans
  rw [mul_assoc,← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [N.scale,Complex.norm_ratCast,mul_comm]
  have h := Rat.cast_le (K := ℝ) |>.mpr (hq l)
  push_cast at h
  exact mul_le_mul (hw _) h (abs_nonneg _) hd.le

variable [Fintype J] [DecidableEq L] [Module.Finite ℤ M] [Module.Free ℤ M]

theorem ConjugateGauge.select (G : ConjugateGauge K J) {Z : Matrix L L ℤ} {D : ℝ}
    (hd : 0 < D) (hz : Z.det ≠ 0) (hl : Fintype.card L = finrank ℚ K * Fintype.card J)
    (hu : ∀ i v, (G.gauge v).size (archCombination v (fun k => (B k).val)
      (fun l => (Z i l:ℝ))) ≤ D) :
    ∃ (p : Fin (Fintype.card J) → ℕ) (x : Fin (Fintype.card J) → J → K),
      Antitone p ∧ LinearIndependent K x ∧
      (∀ i, x i ∈ M ∧ ∀ v, (G.gauge v).size (v ∘ x i) ≤
        Fintype.card L * D * ((2:ℝ)^(p i))⁻¹) ∧
      log (Z.det.natAbs:ℝ) ≤ finrank ℚ K *
        (((∑ i, (p i:ℝ)) + Fintype.card J) * log 2) := by
  obtain ⟨p,x,hp,hx,he,hm⟩ := arith_lattice_select M B (latticeRows B Z)
    ((latticeRows_det B Z).trans_ne hz) hl
  rw [latticeRows_det] at hm
  refine ⟨p,x,hp,hx,fun i => ⟨(he i).1,fun v => ?_⟩,hm⟩
  obtain ⟨q,hq,h⟩ := (he i).2
  rw [h]
  exact arch_rational_sum (G.gauge v) v _ hd (fun l => by rw [latticeRows_arch];exact hu l v) q hq

end
end Bogomolov
