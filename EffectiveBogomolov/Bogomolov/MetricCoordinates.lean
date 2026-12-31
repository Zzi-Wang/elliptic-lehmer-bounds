import Bogomolov.MetricRiemann

/-! Polarization-orthonormal coordinates without changing the topology
of the given tangent space. The real rotation is transported from
multiplication by i on the complex universal cover. -/

open Module InnerProductSpace
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

theorem metric_core_coordinates {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V]
    [Module 𝕜 V] [FiniteDimensional 𝕜 V] (b : InnerProductSpace.Core 𝕜 V) {n : ℕ}
    (hn : finrank 𝕜 V = n) :
    ∃ e : V ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin n), ∀ x y, inner 𝕜 (e x) (e y) = b.inner x y := by
  subst n
  let _ := b.toNormedAddCommGroup
  let _ := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core 𝕜 V)
  let e := (stdOrthonormalBasis 𝕜 V).repr
  exact ⟨e.toLinearEquiv,e.inner_map_map⟩

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {m : ℕ} (H : PolarizedModel P) (Q : QuarticLift I ℂ m)
    (hQ : Q.represents P)

include hQ in
theorem canonicalRealCoordinates {n : ℕ} (hn : 2 * ambientDim P = n) :
    ∃ e : polarizationSpace H ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      ∀ x y, ⟪e x,e y⟫ = canonicalLevi H Q x y :=
  metric_core_coordinates (canonicalRealCore H Q hQ) ((geoLie_real_rank H).trans hn)

include hQ in
theorem canonicalComplexCoordinates {n : ℕ} (hn : ambientDim P = n) :
    ∃ e : polarizationSpace H ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n),
      ∀ x y, inner ℂ (e x) (e y) = metricHermitian H Q x y :=
  metric_core_coordinates (canonicalComplexCore H Q hQ) ((geoLie_rank H).trans hn)

def canonicalCoordinates (hQ : Q.represents P) :
    polarizationSpace H ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (2 * ambientDim P)) :=
  (canonicalRealCoordinates H Q hQ rfl).choose

theorem canonicalCoordinates_inner (u v : polarizationSpace H) :
    ⟪canonicalCoordinates H Q hQ u,canonicalCoordinates H Q hQ v⟫ = canonicalLevi H Q u v :=
  (canonicalRealCoordinates H Q hQ rfl).choose_spec u v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : polarizationSpace H ≃ₗ[ℝ] E) (he : ∀ u v, ⟪e u,e v⟫ = canonicalLevi H Q u v)

def tangentRotation (e : polarizationSpace H ≃ₗ[ℝ] E) : E ≃ₗ[ℝ] E where
  toFun x := e (Complex.I • e.symm x)
  invFun x := e (-(Complex.I • e.symm x))
  left_inv x := by simp [smul_smul]
  right_inv x := by simp [smul_smul]
  map_add' x y := by simp [smul_add]
  map_smul' r x := by rw [RingHom.id_apply,map_smul e.symm,smul_comm Complex.I r,map_smul e]

omit [Fintype I] [DecidableEq I] in
theorem tangentRotation_apply (u : polarizationSpace H) :
    tangentRotation H e (e u) = e (Complex.I • u) := by
  change e (Complex.I • e.symm (e u)) = _
  rw [e.symm_apply_apply]

def canonicalRotation (he : ∀ u v, ⟪e u,e v⟫ = canonicalLevi H Q u v) : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv := tangentRotation H e
  norm_map' := by
    intro x
    obtain ⟨u,rfl⟩ := e.surjective x
    rw [tangentRotation_apply]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,he,he,canonicalLevi_rotate]

theorem canonicalRotation_apply (u : polarizationSpace H) :
    canonicalRotation H Q e he (e u) = e (Complex.I • u) :=
  tangentRotation_apply H e u

theorem canonicalRotation_sq (x : E) :
    canonicalRotation H Q e he (canonicalRotation H Q e he x) = -x := by
  obtain ⟨u,rfl⟩ := e.surjective x
  rw [canonicalRotation_apply,canonicalRotation_apply,smul_smul,Complex.I_mul_I,neg_smul,
    one_smul,map_neg]

theorem canonicalRotation_area (x y : E) :
    ⟪canonicalRotation H Q e he x,y⟫ = metricOmega H Q (e.symm x) (e.symm y) := by
  obtain ⟨u,rfl⟩ := e.surjective x
  obtain ⟨v,rfl⟩ := e.surjective y
  rw [canonicalRotation_apply,he,e.symm_apply_apply,e.symm_apply_apply,metricOmega]

end
end Bogomolov
