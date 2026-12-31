import Bogomolov.ArithTensorBasis

/-! A determinant estimate for a simultaneous sparse change of
coordinates. Each row is allowed to use a different coefficient row
from a common finite table. -/
namespace Bogomolov
open Matrix Module
noncomputable section
variable {I J T E A F : Type*} [Field F] [Fintype J] [DecidableEq J] [Fintype T]

def weightedRows (v : J → I → F) (c : E × T → F) (u : J → E)
    (p : J → T → I) : Matrix J J F :=
  Matrix.of fun i j => ∑ t, c (u i,t) * v j (p i t)

theorem weightedRows_det (v : J → I → F) (c : E × T → F) (u : J → E) (p : J → T → I) :
    (weightedRows v c u p).det =
      ∑ a : J → T, minors v (fun i => p i (a i)) * ∏ i, c (u i,a i) := by
  let L := (Matrix.detRowAlternating (n := J) (R := F)).toMultilinearMap
  let r (i : J) (t : T) : J → F := c (u i,t) • (fun j => v j (p i t))
  have he : weightedRows v c u p = Matrix.of (fun i => ∑ t, r i t) := by
    ext i j
    rw [Matrix.of_apply,Finset.sum_apply]
    rfl
  rw [he]
  change L (fun i => ∑ t, r i t) = _
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold r
  rw [MultilinearMap.map_smul_univ,smul_eq_mul,mul_comm]
  rfl

variable [CharZero F] [Algebra.IsAlgebraic ℚ F] [Finite I] [Finite E] [Finite A]

theorem weightedRows_height (v : J → I → F) {c : E × T → F}
    (hc : c ≠ 0) (u : J → E) (p : A → J → T → I) :
    absHeight (fun a => (weightedRows v c u (p a)).det) ≤
      (Fintype.card J:ℝ) * Real.log (Fintype.card T) +
      absHeight (minors v) + Fintype.card J * absHeight c := by
  let x (a : J → T) := ∏ i, c (u i,a i)
  have hx : absHeight x ≤ Fintype.card J * absHeight c := by
    have h := absHeight_select (fun z : J → E × T => ∏ i, c (z i))
      (fun a : J → T => fun j => (u j,a j))
    rw [absHeight_outer (fun _ : J => c) (fun _ => hc),
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
    exact h
  let B (z : A × (J → T)) := minors v (fun i => p z.1 i (z.2 i))
  have hB : absHeight B ≤ absHeight (minors v) :=
    absHeight_select (minors v) (fun z : A × (J → T) => fun i => p z.1 i (z.2 i))
  simp_rw [weightedRows_det]
  apply (absHeight_linear B x).trans
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Nat.cast_pow,Real.log_pow]
  exact add_le_add (add_le_add le_rfl hB) hx

end
end Bogomolov
