import Bogomolov.MetricDirichlet

/-! Dirichlet expression of a pair of vertical intersections, against
either of the two signed pullbacks. The pointwise form is evaluated on
the true product gradients. -/

open MeasureTheory Real
namespace Bogomolov
noncomputable section

variable {E X ι κ : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
    (M : TorusSample E X ι κ) (J : E ≃ₗᵢ[ℝ] E) (B : Finset ι)
    {f g : E → ℝ}

def TorusSample.testGradient (f : E → ℝ) (z : X × X) : SquareGradient κ :=
  (fun k => f (M.p z.2) * direction (M.T z.1 k) f (M.p z.1),
   fun k => f (M.p z.1) * direction (M.T z.2 k) f (M.p z.2))

def TorusSample.axisKernel (f g : E → ℝ) (z : X × X) :=
  M.tangentPair f g z.1 * M.weightedPair B f g z.2 +
    M.weightedPair B f g z.1 * M.tangentPair f g z.2

theorem TorusSample.testGradient_fst (f : E → ℝ) (u : E) (z : X × X) :
    M.frameDirection z.1 u (M.testGradient f z).1 =
      f (M.p z.2) * M.tangentDerivative u f z.1 := by
  change (∑ k, _ * (f (M.p z.2) * _)) = _
  rw [tangentDerivative,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem TorusSample.testGradient_snd (f : E → ℝ) (u : E) (z : X × X) :
    M.frameDirection z.2 u (M.testGradient f z).2 =
      f (M.p z.1) * M.tangentDerivative u f z.2 := by
  change (∑ k, _ * (f (M.p z.1) * _)) = _
  rw [tangentDerivative,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem TorusSample.offDirichlet_test (f g : E → ℝ) (z : X × X) :
    M.offDirichlet J B z.1 z.2 (M.testGradient g z) (M.testGradient f z) =
      M.momentKernel J B f g g f z := by
  unfold offDirichlet frameCrossForm momentKernel
  simp only [LinearMap.mk₂_apply,M.testGradient_fst,M.testGradient_snd,weightedDerivative]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem TorusSample.diagonalDirichlet_test (f g : E → ℝ) (z : X × X) :
    M.diagonalDirichlet B z.1 z.2 (M.testGradient g z) (M.testGradient f z) =
      M.axisKernel B f g z := by
  simp only [diagonalDirichlet,LinearMap.mk₂_apply,dirDot,testGradient,axisKernel,tangentPair,
    weightedPair,Finset.sum_mul,Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

theorem TorusSample.axisKernel_integrable (hf : Trig M.periods f) (hg : Trig M.periods g) :
    Integrable (M.axisKernel B f g) (M.ρ.prod M.ρ) :=
  ((M.pair_integrable hf hg).mul_prod (M.weightedPair_integrable B hf hg)).add
    ((M.weightedPair_integrable B hf hg).mul_prod (M.pair_integrable hf hg))

def TorusSample.signedKernel (t : ℝ) (f g : E → ℝ) (z : X × X) :=
  M.dirichletForm J B t z (M.testGradient g z) (M.testGradient f z)

theorem TorusSample.signedKernel_expansion (t : ℝ) (f g : E → ℝ) (z : X × X) :
    M.signedKernel J B t f g z =
      M.axisKernel B f g z - 2*t * M.momentKernel J B f g g f z := by
  rw [signedKernel,dirichletForm_apply,diagonalDirichlet_test,offDirichlet_test]

theorem TorusSample.signedKernel_integrable (t : ℝ)
    (hf : Trig M.periods f) (hg : Trig M.periods g) :
    Integrable (M.signedKernel J B t f g) (M.ρ.prod M.ρ) := by
  rw [funext (M.signedKernel_expansion J B t f g)]
  exact (M.axisKernel_integrable B hf hg).sub
    ((M.momentKernel_integrable J B hf hg hg hf).const_mul _)

variable [DecidableEq κ] (D r : ℝ)

theorem TorusSample.axisDirichlet (hp : M.complexPlanes J)
    (hf : Trig M.periods f) (hg : Trig M.periods g) :
    -M.verticalLocal D r (M.verticalWeight f f)
      (M.verticalDdc (M.frameRotation J) g g) (M.diagonalBlock B) =
      D^2/(4*π*r^2) * ∫ z, M.axisKernel B f g z ∂M.ρ.prod M.ρ := by
  have he : M.verticalLocal D r (M.verticalWeight f f)
      (M.verticalDdc (M.frameRotation J) g g) (M.diagonalBlock B) =
      M.verticalLocal D r (M.verticalWeight f f) (M.verticalHessian g g) (M.diagonalBlock B) := by
    unfold verticalLocal
    apply congrArg (fun a : ℝ => D^2/r^2 * a)
    apply integral_congr_ae
    have h := M.frameRotation_orthogonal J hp
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
      Measure.quasiMeasurePreserving_snd.ae h] with z hx hy
    exact congrArg (fun t => M.verticalWeight f f z.1 z.2 * t)
      (complexPart_slot _ _ hx hy (M.verticalHessian g g z.1 z.2)
        (M.rowBlock B z.1 z.1) (M.rowBlock B z.2 z.2))
  have ha := M.pair_integrable hf hg
  have hb := M.weightedPair_integrable B hf hg
  unfold axisKernel
  rw [he,M.verticalLocal_pair D r B hf hf hg hg,
    integral_add (ha.mul_prod hb) (hb.mul_prod ha),
    integral_prod_mul (M.tangentPair f g) (M.weightedPair B f g),
    integral_prod_mul (M.weightedPair B f g) (M.tangentPair f g)]

def TorusSample.verticalSigned (t : ℝ) (f g : E → ℝ) :=
  M.verticalLocal D r (M.verticalWeight f f) (M.verticalDdc (M.frameRotation J) g g)
    (M.diagonalBlock B) + t *
  M.verticalLocal D r (M.verticalWeight f f) (M.verticalDdc (M.frameRotation J) g g)
    (M.curvatureBlock B)

theorem TorusSample.verticalSigned_integral (hJ : ∀ z, J (J z) = -z) (hp : M.complexPlanes J)
    (t : ℝ) (hf : Trig M.periods f) (hg : Trig M.periods g) :
    -M.verticalSigned J B D r t f g =
      D^2/(4*π*r^2) * ∫ z, M.signedKernel J B t f g z ∂M.ρ.prod M.ρ := by
  unfold verticalSigned
  simp_rw [M.signedKernel_expansion]
  rw [neg_add,M.axisDirichlet J B D r hp hf hg,M.vertical_off_dirichlet J B D r hJ hp hf hg,
    integral_sub (M.axisKernel_integrable B hf hg)
      ((M.momentKernel_integrable J B hf hg hg hf).const_mul (2*t)),integral_const_mul]
  ring

end
end Bogomolov
