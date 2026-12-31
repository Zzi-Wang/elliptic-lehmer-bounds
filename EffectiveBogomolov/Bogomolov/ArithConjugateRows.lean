import Bogomolov.ArithFullLattice
import Bogomolov.ArithSparseDet
import Mathlib.RingTheory.Discriminant

/-! Extracting the minors of all conjugate matrices at once from the
integral coefficient matrix of the underlying rational lattice. -/
namespace Bogomolov
open Matrix Module NumberField Algebra
noncomputable section
variable {T I J K F : Type*} [Field K] [NumberField K] [Field F] [CharZero F]
    [IsAlgClosed F] [Fintype T] [DecidableEq T]
    (w : Basis T ℚ K) (e : T ≃ (K →ₐ[ℚ] F))

def inverseEmbeddings (a : T × T) :=
  (embeddingsMatrixReindex ℚ F w e)⁻¹ a.1 a.2

theorem inverseEmbeddings_sum (i j : T) :
    ∑ t, inverseEmbeddings w e (i,t) * e j (w t) = if i = j then 1 else 0 := by
  have h : IsUnit (embeddingsMatrixReindex ℚ F w e).det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    have h₀ := discr_eq_det_embeddingsMatrixReindex_pow_two ℚ F w e
    rw [h,zero_pow (by decide)] at h₀
    exact discr_not_zero_of_basis ℚ w ((algebraMap ℚ F).injective (h₀.trans (map_zero _).symm))
  have h₁ := Matrix.ext_iff.mpr (Matrix.nonsing_inv_mul _ h) i j
  rw [Matrix.mul_apply,Matrix.one_apply] at h₁
  exact h₁

theorem inverseEmbeddings_ne [Nonempty T] : inverseEmbeddings w e ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty T›
  intro he
  have h := inverseEmbeddings_sum w e i i
  simp [he] at h

variable {v : J → I → K} [Fintype J] [DecidableEq J]
    (B : Basis (J × T) ℤ (columnLattice v w))

def latticeEntries (F : Type*) [Field F] (j : J × T) (a : T × I) : F :=
  B.repr (latticeColumn v w a) j

def embeddingBasis : Matrix (J × T) (J × T) F :=
  Matrix.of fun i j => e j.2 ((B i).val j.1)

omit [IsAlgClosed F] [DecidableEq J] [DecidableEq T] in
theorem embeddingBasis_expand (a : T × I) (j : J × T) :
    ∑ l, latticeEntries w B F l a * embeddingBasis w e B l j =
      e j.2 (w a.1) * e j.2 (v j.1 a.2) := by
  have h := congrArg (fun z : columnLattice v w => e j.2 (z.val j.1))
    (B.sum_repr (latticeColumn v w a))
  simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
    zsmul_eq_mul,Pi.mul_apply,Pi.intCast_apply,latticeColumn_val,integralColumns,coefficientColumn,smul_eq_mul,
    map_sum,map_mul,map_intCast] at h
  exact h

def conjugateRows (a : T → J → I) :=
  weightedRows (latticeEntries w B F) (inverseEmbeddings w e) Prod.snd
    (fun i t => (t,a i.2 i.1))

omit [DecidableEq J] in
theorem conjugateRows_entry (a : T → J → I) (i j : J × T) :
    (conjugateRows w e B a * embeddingBasis w e B) i j =
      (if i.2 = j.2 then 1 else 0) * e j.2 (v j.1 (a i.2 i.1)) := by
  rw [Matrix.mul_apply,← inverseEmbeddings_sum w e,Finset.sum_mul]
  simp only [conjugateRows,weightedRows,Matrix.of_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [mul_assoc,← Finset.mul_sum]
  rw [embeddingBasis_expand]


omit [DecidableEq J] in
theorem conjugateRows_blocks (a : T → J → I) :
    conjugateRows w e B a * embeddingBasis w e B =
      Matrix.blockDiagonal (fun t => Matrix.of fun i j => e t (v j (a t i))) := by
  ext i j
  rw [conjugateRows_entry,Matrix.blockDiagonal_apply]
  by_cases h : i.2 = j.2
  · rw [ite_eq_left h,ite_eq_left h,one_mul,Matrix.of_apply,h]
  · rw [ite_eq_right h,ite_eq_right h,zero_mul]

theorem conjugateRows_det (a : T → J → I) :
    (conjugateRows w e B a).det * (embeddingBasis w e B).det =
      ∏ t, e t (minors v (a t)) := by
  rw [← Matrix.det_mul,conjugateRows_blocks,Matrix.det_blockDiagonal]
  refine Finset.prod_congr rfl fun t _ => ?_
  exact ((e t).toRingHom.map_det _).symm

theorem embeddingBasis_det_ne (hv : minors v ≠ 0) : (embeddingBasis w e B).det ≠ 0 := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hv
  intro h
  have he := conjugateRows_det w e B (fun _ => a)
  rw [h,mul_zero] at he
  exact (Finset.prod_ne_zero_iff.mpr fun t _ => (show e t (minors v a) ≠ 0 from
    fun h₀ => ha ((e t).injective (h₀.trans (map_zero _).symm)))) he.symm

omit [IsAlgClosed F] [CharZero F] in
theorem latticeEntries_minors :
    minors (latticeEntries w B F) =
      fun a => (B.det (latticeColumn v w ∘ a) : F) := by
  funext a
  rw [minors,Basis.det_apply,← Matrix.det_transpose]
  exact ((Int.castRingHom F).map_det _).symm


variable [Fintype I] [Algebra.IsAlgebraic ℚ F]

theorem conjugateRows_height (hv : minors v ≠ 0) :
    absHeight (fun a => (conjugateRows w e B a).det) =
      Fintype.card T * normalizedHeight (minors v) := by
  let A (t : T) := (e t).toRingHom ∘ minors v
  have h₀ (t : T) : A t ≠ 0 := by
    obtain ⟨a,ha⟩ := Function.ne_iff.mp hv
    intro h
    have h' : e t (minors v a) = 0 := congrFun h a
    exact ha ((e t).injective (h'.trans (map_zero _).symm))
  have he : (embeddingBasis w e B).det • (fun a => (conjugateRows w e B a).det) =
      (fun a => ∏ t, A t (a t)) := by
    funext a
    rw [Pi.smul_apply,smul_eq_mul,mul_comm,conjugateRows_det]
    rfl
  have h₁ (t : T) : absHeight (A t) = normalizedHeight (minors v) :=
    absHeight_embedding _ _
  rw [← absHeight_smul _ (embeddingBasis_det_ne w e B hv),he,absHeight_outer A h₀]
  simp only [h₁,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem conjugateRows_bound [Nonempty T] (hv : minors v ≠ 0) :
    Fintype.card T * normalizedHeight (minors v) ≤
      Fintype.card (J × T) * Real.log (Fintype.card T) +
        absHeight (fun a => (B.det (latticeColumn v w ∘ a) : F)) +
        Fintype.card (J × T) * absHeight (inverseEmbeddings w e) := by
  have h := weightedRows_height (latticeEntries w B F)
    (inverseEmbeddings_ne w e) Prod.snd
    (fun (a : T → J → I) (i : J × T) t => (t,a i.2 i.1))
  rw [← conjugateRows_height w e B hv,← latticeEntries_minors]
  exact h

end
end Bogomolov
