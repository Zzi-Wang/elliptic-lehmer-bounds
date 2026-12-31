import Bogomolov.ComplexPlanes
import Bogomolov.MixedSlot

/-! A recurring mixed intersection computes all powers of the mean.
For a complex line in the first factor, contract the two cross terms
against the tangent frame in the second factor. Replacing the first
cross term by the form of Q^n yields Q^(n+1). -/
namespace Bogomolov
open MeasureTheory Module Matrix
open scoped RealInnerProductSpace
noncomputable section
variable {E X ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
    [Fintype ι] [Fintype κ]
    (M : TorusSample E X ι κ) (J : E ≃ₗᵢ[ℝ] E)

def TorusSample.planeRows (x : X) (u : E) : Matrix (Fin 2) κ ℝ :=
  Matrix.of fun i k => ⟪if i = 0 then u else J u, M.T x k⟫

def TorusSample.planeCross (x : X) (u : E) :=
  offMatrix (M.planeRows J x u) (M.planeRows J x u)ᵀ

theorem TorusSample.plane_trace (x : X) (u v : E) :
    ((M.planeRows J x u)ᵀ * M.planeRows J x v).trace =
      (∑ k, ⟪u,M.T x k⟫ * ⟪v,M.T x k⟫) + ∑ k, ⟪J u,M.T x k⟫ * ⟪J v,M.T x k⟫ := by
  simp [Matrix.trace,Matrix.mul_apply,planeRows,Function.swap,Fin.sum_univ_two,Finset.sum_add_distrib]

variable [DecidableEq κ]

theorem TorusSample.plane_volume (x : X) (u v : E) :
    mixedSlot (M.planeCross J x u) (M.planeCross J x v) =
      -((∑ k, ⟪u,M.T x k⟫ * ⟪v,M.T x k⟫) + ∑ k, ⟪J u,M.T x k⟫ * ⟪J v,M.T x k⟫) := by
  rw [planeCross,planeCross,mixedSlot_off,off_cross,M.plane_trace,M.plane_trace]
  simp only [mul_comm (inner ℝ v _) (inner ℝ u _),mul_comm (inner ℝ (J v) _) (inner ℝ (J u) _)]
  ring

theorem TorusSample.plane_integral (hJ : ∀ z, J (J z) = -z) (h : M.complexPlanes J)
    (u v : E) :
    (∫ x, mixedSlot (M.planeCross J x u) (M.planeCross J x v) ∂M.ρ) = -2 * ⟪u,M.mean v⟫ := by
  simp_rw [M.plane_volume]
  rw [integral_neg, integral_add (M.proj_correlation_integrable u v)
    (M.proj_correlation_integrable (J u) (J v)),← M.mean_inner,← M.mean_inner,
    M.mean_J_inner J hJ h]
  ring

/-- Local pushforward computation. Each factor on the right comes from
the determinant of the restricted two-block forms. -/
theorem TorusSample.mixed_power (hJ : ∀ z, J (J z) = -z) (h : M.complexPlanes J)
    (n : ℕ) {r D : ℝ} (hr : 0 < r) (hD : 0 < D) (u v : E) :
    -(r/(2*D)) * (D/r * ∫ x,
      mixedSlot (M.planeCross J x ((M.mean^n) u)) (M.planeCross J x v) ∂M.ρ) =
        ⟪u,(M.mean^(n+1)) v⟫ := by
  rw [M.plane_integral J hJ h,(M.mean_symmetric.pow n) u (M.mean v),
    pow_succ,mul_apply_eq_comp]
  field_simp


omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem symmetric_of_quadratic {T U : Module.End ℝ E} (ht : T.IsSymmetric) (hu : U.IsSymmetric)
    (he : ∀ u, ⟪u,T u⟫ = ⟪u,U u⟫) : T = U := by
  have h (u v) : ⟪u,T v⟫ = ⟪u,U v⟫ := by
    have ha := he (u+v)
    simp only [map_add,inner_add_left,inner_add_right] at ha
    linarith [he u,he v,ht u v,hu u v,real_inner_comm v (T u),real_inner_comm v (U u)]
  ext v
  have hz : ⟪T v - U v,T v - U v⟫ = 0 := by rw [inner_sub_right,h,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

/-- A sequence of invariant symmetric forms obtained by the same
mixed pushforward at each step has the required powers as its operators. -/
theorem TorusSample.identify_powers (hJ : ∀ z, J (J z) = -z) (h : M.complexPlanes J)
    {r D : ℝ} (hr : 0 < r) (hD : 0 < D)
    (T : ℕ → Module.End ℝ E) (hs : ∀ n, (T n).IsSymmetric) (h0 : T 0 = 1)
    (hstep : ∀ n u, ⟪u,T (n+1) u⟫ = -(r/(2*D)) * (D/r * ∫ x,
      mixedSlot (M.planeCross J x (T n u)) (M.planeCross J x u) ∂M.ρ)) :
    ∀ n, T n = M.mean^n := by
  intro n
  induction n with
  | zero => rw [h0,pow_zero]
  | succ n ih =>
    apply symmetric_of_quadratic (hs _) (M.mean_symmetric.pow _)
    intro u
    rw [hstep,ih,M.mixed_power J hJ h n hr hD u u]


theorem TorusSample.plane_volume_smul (x : X) (t : ℝ) (u v : E) :
    mixedSlot (M.planeCross J x (t • u)) (M.planeCross J x v) =
      t * mixedSlot (M.planeCross J x u) (M.planeCross J x v) := by
  rw [M.plane_volume,M.plane_volume]
  simp only [map_smul,real_inner_smul_left,mul_assoc,← Finset.mul_sum,← mul_add,mul_neg]

theorem TorusSample.plane_integral_smul (t : ℝ) (u v : E) :
    (∫ x, mixedSlot (M.planeCross J x (t • u)) (M.planeCross J x v) ∂M.ρ) =
      t * (∫ x, mixedSlot (M.planeCross J x u) (M.planeCross J x v) ∂M.ρ) := by
  simp_rw [M.plane_volume_smul]
  rw [integral_const_mul]

end
end Bogomolov
