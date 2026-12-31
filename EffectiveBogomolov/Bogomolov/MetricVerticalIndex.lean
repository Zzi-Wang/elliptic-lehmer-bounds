import Bogomolov.MetricGradient

/-! The vertical part of the arithmetic index inequality on a
self-product. Arbitrary finite linear combinations of product weights
are allowed. The estimate follows from pointwise positivity of the
Dirichlet form and integration by parts, including all cross terms. -/

open MeasureTheory Real
namespace Bogomolov
noncomputable section

variable {E X ι κ A : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
    (M : TorusSample E X ι κ) (J : E ≃ₗᵢ[ℝ] E) (B : Finset ι)
    (s : Finset A) (a : A → ℝ) (f : A → E → ℝ)

theorem TorusSample.signedKernel_sum (t : ℝ) (z : X × X) :
    (∑ i ∈ s, ∑ j ∈ s, a i * (a j * M.signedKernel J B t (f i) (f j) z)) =
      let u := ∑ i ∈ s, a i • M.testGradient (f i) z
      M.dirichletForm J B t z u u := by
  dsimp only
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    Finset.mul_sum,signedKernel]

theorem TorusSample.signedKernel_nonneg (hJ : ∀ z, J (J z) = -z) (hp : M.complexPlanes J)
    {t : ℝ} (ht : |t| ≤ 1) (hf : ∀ i, Trig M.periods (f i)) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, a i * (a j *
      ∫ z, M.signedKernel J B t (f i) (f j) z ∂M.ρ.prod M.ρ) := by
  have hi (i j : A) : Integrable
      (fun z => a i * (a j * M.signedKernel J B t (f i) (f j) z)) (M.ρ.prod M.ρ) :=
    ((M.signedKernel_integrable J B t (hf i) (hf j)).const_mul _).const_mul _
  have h : 0 ≤ ∫ z, ∑ i ∈ s, ∑ j ∈ s, a i * (a j *
      M.signedKernel J B t (f i) (f j) z) ∂M.ρ.prod M.ρ := by
    apply integral_nonneg_of_ae
    filter_upwards [M.dirichletForm_nonneg J B hJ hp ht] with z hz
    rw [M.signedKernel_sum]
    exact hz _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))] at h
  simp_rw [fun i => integral_finsetSum s (fun j _ => hi i j),integral_const_mul] at h
  exact h

variable [DecidableEq κ] (D r : ℝ)

theorem TorusSample.vertical_index (hJ : ∀ z, J (J z) = -z) (hp : M.complexPlanes J)
    {t : ℝ} (ht : |t| ≤ 1) (hf : ∀ i, Trig M.periods (f i)) :
    (∑ i ∈ s, ∑ j ∈ s, a i * (a j * M.verticalSigned J B D r t (f i) (f j))) ≤ 0 := by
  have h := M.signedKernel_nonneg J B s a f hJ hp ht hf
  rw [← neg_nonneg]
  refine (mul_nonneg (by positivity : 0 ≤ D^2/(4*π*r^2)) h).trans_eq ?_
  simp only [Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_neg,← mul_neg,M.verticalSigned_integral J B D r hJ hp t (hf i) (hf j)]
  ring

end
end Bogomolov
