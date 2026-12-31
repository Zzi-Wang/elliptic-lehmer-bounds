import Bogomolov.GeoTanTraceTransport

/-! Self-adjoint endomorphisms represented rationally in the same
endomorphism ring are distinguished by the pullback degree traces. -/
namespace Bogomolov
open Module LinearMap
noncomputable section
variable {E R : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Ring R] {Q T : Module.End ℝ E} {c : ℝ}

theorem arith_weighted_trace_linear (A : R →+* Module.End ℝ E)
    (hQ : Q.IsSymmetric) (hT : T.IsSymmetric)
    (h : ∀ u, trace ℝ E (Q * (adjoint (A u) * A u)) =
      c * trace ℝ E (T * (adjoint (A u) * A u))) (u : R) :
    trace ℝ E ((Q-c • T) * A u) = 0 := by
  have h₀ := h 1
  rw [map_one,adjoint_one,one_mul,mul_one,mul_one] at h₀
  have h₁ := h (u+1)
  rw [map_add,map_one,geo_trace_polarize hQ,geo_trace_polarize hT,h u,h₀] at h₁
  rw [sub_mul,smul_mul_assoc,map_sub,map_smul,smul_eq_mul]
  linarith

theorem arith_weighted_trace_unique (A : R →+* Module.End ℝ E)
    (hQ : Q.IsSymmetric) (hT : T.IsSymmetric)
    (hq : ∃ (n : ℕ) (u : R), 0 < n ∧ A u = (n:ℝ) • Q)
    (ht : ∃ (n : ℕ) (u : R), 0 < n ∧ A u = (n:ℝ) • T)
    (h : ∀ u, trace ℝ E (Q * (adjoint (A u) * A u)) =
      c * trace ℝ E (T * (adjoint (A u) * A u))) :
    Q = c • T := by
  let D := Q - c • T
  have hd : D.IsSymmetric := by
    intro x y
    change inner ℝ (Q x-c • T x) y = inner ℝ x (Q y-c • T y)
    rw [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      hQ x y,hT x y]
  have he (U : Module.End ℝ E)
      (hu : ∃ (n : ℕ) (u : R), 0 < n ∧ A u = (n:ℝ) • U) : trace ℝ E (D*U) = 0 := by
    obtain ⟨n,u,hn,he⟩ := hu
    have h₁ : trace ℝ E (D * A u) = 0 := arith_weighted_trace_linear A hQ hT h u
    rw [he,mul_smul_comm,map_smul,smul_eq_mul] at h₁
    exact (mul_eq_zero.mp h₁).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
  apply sub_eq_zero.mp
  apply geoSquareTrace_zero
  change geoSquareTrace D = 0
  rw [geoSquareTrace,hd.adjoint_eq]
  change trace ℝ E (D*(Q-c • T)) = 0
  rw [mul_sub,mul_smul_comm,map_sub,map_smul,he Q hq,he T ht,smul_zero,sub_zero]

end
end Bogomolov
