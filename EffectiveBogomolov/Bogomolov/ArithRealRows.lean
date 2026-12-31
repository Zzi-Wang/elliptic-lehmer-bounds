import Bogomolov.ArithGaugeDet

/-! From a complex matrix choose the real or imaginary part in each
row, losing at most the expected factor two per row in determinant. -/
namespace Bogomolov
open Set Matrix Complex Finset
noncomputable section

def rowComponent (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re
def rowUnit (b : Bool) : ℂ := if b then Complex.I else 1

theorem arith_sum_components (z : ℂ) :
    (∑ b : Bool, rowUnit b * (rowComponent b z:ℂ)) = z := by
  simp [rowUnit,rowComponent,add_comm]
  rw [mul_comm Complex.I,Complex.re_add_im]

theorem rowUnit_norm (b : Bool) : ‖rowUnit b‖ = 1 := by cases b <;> simp [rowUnit]

variable {L : Type*} [Fintype L] [DecidableEq L]

def componentRows (C : Matrix L L ℂ) (p : L → Bool) : Matrix L L ℝ :=
  Matrix.of fun i j => rowComponent (p i) (C i j)

theorem arith_component_expansion (C : Matrix L L ℂ) :
    C.det = ∑ p : L → Bool, (∏ i, rowUnit (p i)) * ((componentRows C p).det:ℂ) := by
  have h (A : Matrix L L ℂ) : A.det =
      ∑ σ : Equiv.Perm L, (Equiv.Perm.sign σ:ℤ) * ∏ i, A i (σ i) := by
    rw [← Matrix.det_transpose,Matrix.det_apply'];rfl
  have he (p : L → Bool) : ((componentRows C p).det:ℂ) =
      (Matrix.of fun i j => (rowComponent (p i) (C i j):ℂ)).det :=
    Complex.ofRealHom.map_det _
  have hx : C = Matrix.of (fun i j => ∑ b, rowUnit b * (rowComponent b (C i j):ℂ)) :=
    Matrix.ext fun _ _ => (arith_sum_components _).symm
  nth_rw 1 [hx]
  simp_rw [he,h,Matrix.of_apply]
  simp_rw [Fintype.prod_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_mul_distrib,mul_left_comm]

theorem arith_choose_real_rows (C : Matrix L L ℂ) :
    ∃ p : L → Bool, ‖C.det‖ ≤ 2^Fintype.card L * |(componentRows C p).det| := by
  obtain ⟨p,_,hm⟩ := Finset.exists_max_image (univ : Finset (L → Bool))
    (fun p => |(componentRows C p).det|) univ_nonempty
  refine ⟨p,?_⟩
  rw [arith_component_expansion]
  apply (norm_sum_le _ _).trans
  have h₁ : ∀ q ∈ (univ : Finset (L → Bool)),
      ‖(∏ i, rowUnit (q i)) * ((componentRows C q).det:ℂ)‖ ≤ |(componentRows C p).det| := by
    intro q hq
    simp only [norm_mul,norm_prod,rowUnit_norm,Finset.prod_const_one,one_mul,Complex.norm_real,
      Real.norm_eq_abs]
    exact hm q hq
  apply (Finset.sum_le_sum h₁).trans_eq
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem arith_component_pair (b : Bool) (z : ℂ) :
    (2:ℂ)*(rowComponent b z:ℂ) =
      starRingEnd ℂ (rowUnit b)*z + rowUnit b*starRingEnd ℂ z := by
  cases b <;> apply Complex.ext <;> simp [rowUnit,rowComponent] <;> ring

theorem arith_gauge_average {J : Type*} (N : ComplexGauge J)
    {v w z : J → ℂ} (b : Bool) (hv : N.size v ≤ 1) (hw : N.size w ≤ 1)
    (he : (2:ℂ) • z = starRingEnd ℂ (rowUnit b) • v + rowUnit b • w) :
    N.size z ≤ 1 := by
  have h := N.triangle (starRingEnd ℂ (rowUnit b) • v) (rowUnit b • w)
  rw [← he,N.scale,N.scale,N.scale,Complex.norm_conj,rowUnit_norm,norm_ofNat] at h
  linarith

end
end Bogomolov
