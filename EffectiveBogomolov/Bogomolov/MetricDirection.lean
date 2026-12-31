import Bogomolov.MetricFrame

/-! Tangential derivatives in a fixed ambient direction. Stationarity
makes them skew-adjoint, including in the directions obtained by the
ambient complex structure. -/

open MeasureTheory
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E X ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype ι] [Fintype κ]
    (M : TorusSample E X ι κ) (u : E) {f g : E → ℝ}

def TorusSample.tangentDerivative (g : E → ℝ) (x : X) :=
  ∑ k, ⟪u,M.T x k⟫ * direction (M.T x k) g (M.p x)

def TorusSample.weightedDerivative (f g : E → ℝ) (x : X) :=
  f (M.p x) * M.tangentDerivative u g x

def TorusSample.directionMoment (f g : E → ℝ) :=
  ∫ x, M.weightedDerivative u f g x ∂M.ρ

theorem TorusSample.derivative_expansion (g : E → ℝ) (x : X) :
    M.tangentDerivative u g x = ∑ j,
      (∑ k, ⟪u,M.T x k⟫ * ⟪M.b j,M.T x k⟫) * direction (M.b j) g (M.p x) := by
  unfold tangentDerivative
  have he (k : κ) := expand_direction M.b (M.T x k) g (M.p x)
  simp only [he,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

theorem TorusSample.derivative_integrable (hg : Trig M.periods g) :
    Integrable (M.tangentDerivative u g) M.ρ := by
  rw [funext (M.derivative_expansion u g)]
  apply integrable_finsetSum
  intro j _
  obtain ⟨C,hC⟩ := (hg.direction (M.b j)).bounded
  exact (M.proj_correlation_integrable u (M.b j)).mul_bdd
    ((hg.direction _).integrable_comp M.hp).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC _)

theorem TorusSample.weightedDerivative_integrable (hf : Trig M.periods f)
    (hg : Trig M.periods g) : Integrable (M.weightedDerivative u f g) M.ρ := by
  obtain ⟨C,hC⟩ := hf.bounded
  have h := (M.derivative_integrable u hg).mul_bdd (hf.integrable_comp M.hp).aestronglyMeasurable
    (c := C) (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC _)
  exact h.congr (ae_of_all _ fun _ => mul_comm ..)

theorem TorusSample.derivative_integral (hg : Trig M.periods g) :
    (∫ x, M.tangentDerivative u g x ∂M.ρ) = 0 := by
  have hd : ContDiff ℝ 1 g := hg.smooth.of_le (by simp)
  have h := M.stat (fun z => g z • u) (hd.smul contDiff_const)
    (fun _ hy z => by rw [hg.periodic hy z])
  refine Eq.trans ?_ h
  apply integral_congr_ae
  refine ae_of_all _ fun x => Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_smul_const (hg.diff (M.p x)),ContinuousLinearMap.smulRight_apply,
    real_inner_smul_right,real_inner_comm (M.T x k) u]
  exact mul_comm ..

theorem TorusSample.derivative_product (hf : Trig M.periods f) (hg : Trig M.periods g)
    (x : X) : M.tangentDerivative u (fun z => f z * g z) x =
      M.weightedDerivative u f g x + M.weightedDerivative u g f x := by
  unfold weightedDerivative tangentDerivative
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : direction (M.T x k) (fun z => f z * g z) (M.p x) =
      f (M.p x) * direction (M.T x k) g (M.p x) +
      g (M.p x) * direction (M.T x k) f (M.p x) := by
    unfold direction
    rw [fderiv_fun_mul (hf.diff _) (hg.diff _)]
    rfl
  rw [he]
  ring

theorem TorusSample.moment_skew (hf : Trig M.periods f) (hg : Trig M.periods g) :
    M.directionMoment u f g = -M.directionMoment u g f := by
  have h := M.derivative_integral u (hf.mul hg)
  simp_rw [M.derivative_product u hf hg] at h
  rw [integral_add (M.weightedDerivative_integrable u hf hg)
    (M.weightedDerivative_integrable u hg hf)] at h
  exact eq_neg_iff_add_eq_zero.mpr h

theorem TorusSample.moment_zero (hf : Trig M.periods f) : M.directionMoment u f f = 0 := by
  linarith [M.moment_skew u hf hf]

theorem TorusSample.projectedDerivative (g : E → ℝ) (x : X) :
    direction (M.tangentProjection u x) g (M.p x) = M.tangentDerivative u g x := by
  unfold direction tangentProjection tangentDerivative
  rw [map_sum]
  simp only [map_smul,smul_eq_mul,direction]

theorem TorusSample.rotatedDerivative (J : E ≃ₗᵢ[ℝ] E) (hJ : ∀ z, J (J z) = -z)
    {x : X} (ho : Orthonormal ℝ (M.T x)) (hp : ∀ z ∈ M.plane x, J z ∈ M.plane x)
    (g : E → ℝ) :
    (∑ k, ⟪u,M.T x k⟫ * direction (J (M.T x k)) g (M.p x)) =
      M.tangentDerivative (J u) g x := by
  rw [← M.projectedDerivative,← M.projection_on_plane ho,projection_complex J _ hJ hp,
    M.projection_on_plane ho]
  unfold tangentProjection direction
  rw [map_sum,map_sum]
  simp only [map_smul,smul_eq_mul]

end
end Bogomolov
