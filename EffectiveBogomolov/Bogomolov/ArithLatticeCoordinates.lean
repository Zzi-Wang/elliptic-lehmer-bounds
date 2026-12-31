import Bogomolov.ArithLatticeSlope

/-! The rational coordinates of an integral lattice in a full-rank
system, used for the fundamental parallelepiped estimate. -/
namespace Bogomolov
open Matrix Module
noncomputable section

variable {M J V K : Type*} [AddCommGroup M] [Fintype J] [DecidableEq J]
    (B : Basis J ℤ M) (v : J → M)

def latticeRat (x : M) (i : J) : ℚ := B.repr x i

def latticeMatrix := (B.toMatrix v).map (Int.castRingHom ℚ)

def latticeCoordinates (i : J) : M →ₗ[ℤ] ℚ where
  toFun x := ((latticeMatrix B v)⁻¹ *ᵥ latticeRat B x) i
  map_add' x y := by
    have h : latticeRat B (x+y) = latticeRat B x + latticeRat B y := by
      ext j
      simp [latticeRat]
    rw [h,mulVec_add,Pi.add_apply]
  map_smul' a x := by
    have h : latticeRat B (a • x) = (a:ℚ) • latticeRat B x := by
      ext j
      simp [latticeRat]
    rw [h,mulVec_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,zsmul_eq_mul]

theorem latticeMatrix_unit (hb : B.det v ≠ 0) : IsUnit (latticeMatrix B v).det := by
  change IsUnit ((Int.castRingHom ℚ).mapMatrix (B.toMatrix v)).det
  rw [← RingHom.map_det,← Basis.det_apply]
  exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hb)

theorem latticeCoordinates_apply (hb : B.det v ≠ 0) (i j : J) :
    latticeCoordinates B v i (v j) = if i = j then 1 else 0 := by
  change ((latticeMatrix B v)⁻¹ *ᵥ (latticeMatrix B v).col j) i = _
  rw [← mulVec_single_one,mulVec_mulVec,nonsing_inv_mul _ (latticeMatrix_unit _ _ hb),
    one_mulVec,Pi.single_apply]

theorem latticeCoordinates_independent (hb : B.det v ≠ 0) : LinearIndependent ℤ v := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have he := congrArg (latticeCoordinates B v i) ha
  simp only [map_sum,map_zsmul,latticeCoordinates_apply _ _ hb,zsmul_eq_mul,mul_ite,
    mul_zero,mul_one,Finset.sum_ite_eq,Finset.mem_univ,ite_true,map_zero,Int.cast_eq_zero] at he
  exact he

theorem latticeCoordinates_sum (hb : B.det v ≠ 0) (x : M) (i : J) :
    ∑ j, (B.repr (v j) i : ℚ) * latticeCoordinates B v j x = B.repr x i := by
  have he : latticeMatrix B v *ᵥ ((latticeMatrix B v)⁻¹ *ᵥ latticeRat B x) =
      latticeRat B x := by
    rw [mulVec_mulVec,mul_nonsing_inv _ (latticeMatrix_unit _ _ hb),one_mulVec]
  exact congrFun he i

variable [Field K] [CharZero K] [AddCommGroup V] [Module K V]

theorem latticeCoordinates_evaluate (hb : B.det v ≠ 0) (x : M) (f : M →ₗ[ℤ] V) :
    f x = ∑ j, (latticeCoordinates B v j x : K) • f (v j) := by
  have expand (y : M) : f y = ∑ i, (B.repr y i:K) • f (B i) := by
    have h := congrArg f (B.sum_repr y)
    simpa only [map_sum,map_zsmul,Int.cast_smul_eq_zsmul] using h.symm
  rw [expand x]
  simp_rw [fun j => expand (v j),Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul]
  have h := congrArg (fun z : ℚ => (z:K)) (latticeCoordinates_sum B v hb x i)
  push_cast at h
  rw [← h]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end
end Bogomolov
