import Bogomolov.ArithArchPivot
import Bogomolov.ArithAbsoluteSiegel

/-! Comparison of the real covolume of the integral columns with
the original reference determinants. The constant from the field
is uniform in the number of columns and the defining matrix. -/
namespace Bogomolov
open Set Matrix Module Real
noncomputable section

variable {K I J T : Type*} [Field K] [NumberField K] [Fintype I] [Fintype J]
    [DecidableEq J] [Fintype T] [DecidableEq T] {A : J → I → K}
    (w : Basis T ℚ K) (e : T ≃ (K →ₐ[ℚ] ℂ)) (B : Basis (J × T) ℤ (columnLattice A w))

def archBasisHeight :=
  log ‖(archBasisMatrix e (fun k => (B k).val)).det‖

def archColumnBound :=
  1 + ∑ t, ∑ i, ‖e t (w i)‖

omit [DecidableEq T] in
theorem archColumnBound_one : 1 ≤ archColumnBound w e :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)

omit [DecidableEq T] in
theorem archColumnBound_ge (t i : T) : ‖e t (w i)‖ ≤ archColumnBound w e := by
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  exact (Finset.single_le_sum (f := fun i => ‖e t (w i)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun t => ∑ i, ‖e t (w i)‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ t))

omit [Fintype I] in
theorem lattice_embeddings_det (b : J × T → T × I) :
    let M := Matrix.of (fun i j : J × T => e j.2 (w (b i).1) * e j.2 (A j.1 (b i).2))
    M.det = (B.det (latticeColumn A w ∘ b) : ℂ) * (embeddingBasis w e B).det := by
  intro M
  let U := Matrix.of (fun i j => latticeEntries w B ℂ j (b i))
  have h₁ : U * embeddingBasis w e B = M := by
    ext i j
    exact embeddingBasis_expand w e B (b i) j
  have h₂ : U.det = (B.det (latticeColumn A w ∘ b) : ℂ) :=
    congrFun (latticeEntries_minors (F := ℂ) w B) b
  rw [← h₁,Matrix.det_mul,h₂]

omit [Fintype I] [DecidableEq J] in
theorem arch_pivot_factor (b : J × T → T × I) (a : T → J → I)
    (c : T → I → J → ℂ)
    (hc : ∀ t i j, (∑ k, c t i k * e t (A j (a t k))) = e t (A j i)) :
    Matrix.of (fun i j : J × T => e j.2 (w (b i).1) * e j.2 (A j.1 (b i).2)) =
      Matrix.of (fun i j : J × T => e j.2 (w (b i).1) * c j.2 (b i).2 j.1) *
        Matrix.blockDiagonal (fun t => Matrix.of fun i j => e t (A j (a t i))) := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.of_apply]
  simp only [Matrix.of_apply,Matrix.blockDiagonal_apply,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,mul_assoc,← Finset.mul_sum,hc]

theorem arch_lattice_minor_bound (hA : minors A ≠ 0) (b : J × T → T × I) :
    ((B.det (latticeColumn A w ∘ b)).natAbs:ℝ) * ‖(embeddingBasis w e B).det‖ ≤
      (Fintype.card (J × T)).factorial * (archColumnBound w e)^Fintype.card (J × T) *
        ∏ t, archChartDet (e t).toRingHom A := by
  choose a c ha hc he using fun t => archChartDet_column (e t).toRingHom hA
  let U := Matrix.of (fun i j : J × T => e j.2 (w (b i).1) * c j.2 (b i).2 j.1)
  have hu : ∀ i j, ‖U i j‖ ≤ archColumnBound w e := by
    intro i j
    rw [show U i j = e j.2 (w (b i).1) * c j.2 (b i).2 j.1 from rfl,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hc _ _ _)).trans (archColumnBound_ge _ _ _ _)
  have h₀ := lattice_embeddings_det w e B b
  dsimp only at h₀
  rw [arch_pivot_factor w e b a c he,Matrix.det_mul,Matrix.det_blockDiagonal] at h₀
  have h₁ := congrArg norm h₀
  rw [norm_mul,norm_mul,norm_prod,Complex.norm_intCast] at h₁
  have h₂ (t : T) : ‖(Matrix.of (fun i j => e t (A j (a t i)))).det‖ =
      archChartDet (e t).toRingHom A := by
    rw [← ha t]
    exact congrArg norm ((e t).toRingHom.map_det _).symm
  simp_rw [h₂] at h₁
  rw [show ((B.det (latticeColumn A w ∘ b)).natAbs:ℝ) =
      |(B.det (latticeColumn A w ∘ b):ℝ)| by simp,← h₁]
  exact mul_le_mul_of_nonneg_right (arch_det_uniform U hu)
    (Finset.prod_nonneg fun _ _ => (archChartDet_pos _ hA).le)

omit [Fintype I] in
theorem lattice_basis_minor_exists (hA : minors A ≠ 0) :
    ∃ b : J × T → T × I, B.det (latticeColumn A w ∘ b) ≠ 0 := by
  let e := conjugateEquiv K ℂ
  have ht : Fintype.card T = Module.finrank ℚ K := (Module.finrank_eq_card_basis w).symm
  let e' := (Fintype.equivFinOfCardEq ht).trans e
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hA
  have h := conjugateRows_det w e' B (fun _ => a)
  by_contra! hz
  have he : (conjugateRows w e' B (fun _ => a)).det = 0 := by
    rw [conjugateRows,weightedRows_det,latticeEntries_minors]
    exact Finset.sum_eq_zero fun b _ => by simp only [hz,Int.cast_zero,zero_mul]
  rw [he,zero_mul] at h
  exact (Finset.prod_ne_zero_iff.mpr fun t _ =>
    (map_ne_zero (e' t)).mpr (show minors A a ≠ 0 from ha)) h.symm

theorem arch_lattice_log (hA : minors A ≠ 0) (b : J × T → T × I)
    (hb : B.det (latticeColumn A w ∘ b) ≠ 0) :
    log ((B.det (latticeColumn A w ∘ b)).natAbs:ℝ) + archBasisHeight w e B ≤
      (∑ t, archChartLog (e t).toRingHom A) + Fintype.card (J × T) *
        (log (Fintype.card (J × T)) + log (archColumnBound w e)) := by
  have h₁ := norm_pos_iff.mpr (embeddingBasis_det_ne w e B hA)
  have h₂ := Nat.cast_pos (α := ℝ) |>.mpr (Int.natAbs_pos.mpr hb)
  have h₃ := zero_lt_one.trans_le (archColumnBound_one w e)
  have h₄ := Finset.prod_pos (s := Finset.univ) (fun t _ => archChartDet_pos (e t).toRingHom hA)
  have h := log_le_log (mul_pos h₂ h₁) (arch_lattice_minor_bound w e B hA b)
  rw [log_mul h₂.ne' h₁.ne',log_mul (by positivity) h₄.ne',log_mul (by positivity)
    (by positivity),log_pow,log_prod (fun t _ => (archChartDet_pos (e t).toRingHom hA).ne')] at h
  let n := Fintype.card (J × T)
  have hf := log_factorial_bound (h := n) (N := n) (n := 1) (by rw [pow_one])
  rw [Nat.cast_one,mul_one] at hf
  change _ + log ‖(embeddingBasis w e B).det‖ ≤ _
  unfold archChartLog n at *
  linarith

theorem arch_lattice_height {F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    (hA : minors A ≠ 0) :
    absHeight (fun b : J × T → T × I => (B.det (latticeColumn A w ∘ b) : F)) +
      archBasisHeight w e B ≤ (∑ t, archChartLog (e t).toRingHom A) + Fintype.card (J × T) *
        (log (Fintype.card (J × T)) + log (archColumnBound w e)) := by
  rw [← le_sub_iff_add_le]
  apply arith_integer_height
  · obtain ⟨b,hb⟩ := lattice_basis_minor_exists w B hA
    exact (log_natCast_nonneg _).trans (le_sub_iff_add_le.mpr (arch_lattice_log w e B hA b hb))
  · exact fun b hb => le_sub_iff_add_le.mpr (arch_lattice_log w e B hA b hb)

end
end Bogomolov
