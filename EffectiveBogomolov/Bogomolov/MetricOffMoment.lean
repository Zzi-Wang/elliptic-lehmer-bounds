import Bogomolov.MetricOffTrace

/-! Fubini for the off-diagonal term of the vertical Dirichlet form.
A pure square has vanishing contribution; mixed pairs of distinct
square weights contribute products of first derivative moments. -/

open MeasureTheory Matrix Real
namespace Bogomolov
noncomputable section

variable {E X ι κ : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
    (M : TorusSample E X ι κ) (J : E ≃ₗᵢ[ℝ] E) (B : Finset ι)
    {f g h k : E → ℝ}

def TorusSample.momentKernel (f g h k : E → ℝ) (z : X × X) :=
  ∑ i ∈ B, (M.weightedDerivative (M.b i) f g z.1 * M.weightedDerivative (M.b i) h k z.2 +
    M.weightedDerivative (J (M.b i)) f g z.1 * M.weightedDerivative (J (M.b i)) h k z.2)

theorem TorusSample.momentKernel_integrable (hf : Trig M.periods f) (hg : Trig M.periods g)
    (hh : Trig M.periods h) (hk : Trig M.periods k) :
    Integrable (M.momentKernel J B f g h k) (M.ρ.prod M.ρ) :=
  integrable_finsetSum B fun i _ =>
    ((M.weightedDerivative_integrable (M.b i) hf hg).mul_prod
      (M.weightedDerivative_integrable (M.b i) hh hk)).add
        ((M.weightedDerivative_integrable (J (M.b i)) hf hg).mul_prod
          (M.weightedDerivative_integrable (J (M.b i)) hh hk))

theorem TorusSample.momentKernel_integral (hf : Trig M.periods f) (hg : Trig M.periods g)
    (hh : Trig M.periods h) (hk : Trig M.periods k) :
    (∫ z, M.momentKernel J B f g h k z ∂M.ρ.prod M.ρ) =
      ∑ i ∈ B, (M.directionMoment (M.b i) f g * M.directionMoment (M.b i) h k +
        M.directionMoment (J (M.b i)) f g * M.directionMoment (J (M.b i)) h k) := by
  have hi (u : E) := (M.weightedDerivative_integrable u hf hg).mul_prod
    (M.weightedDerivative_integrable u hh hk)
  unfold momentKernel
  rw [integral_finsetSum B]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_add (hi _) (hi _),integral_prod_mul (M.weightedDerivative _ f g)
      (M.weightedDerivative _ h k),integral_prod_mul (M.weightedDerivative _ f g)
      (M.weightedDerivative _ h k)]
    rfl
  · exact fun i _ => (hi (M.b i)).add (hi (J (M.b i)))

theorem TorusSample.momentKernel_skew (hf : Trig M.periods f) (hg : Trig M.periods g) :
    (∫ z, M.momentKernel J B f g f g z ∂M.ρ.prod M.ρ) =
      -∫ z, M.momentKernel J B f g g f z ∂M.ρ.prod M.ρ := by
  rw [M.momentKernel_integral J B hf hg hf hg,M.momentKernel_integral J B hf hg hg hf,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [M.moment_skew (M.b i) hg hf,M.moment_skew (J (M.b i)) hg hf]
  ring

variable [DecidableEq κ] (D r : ℝ)

theorem TorusSample.vertical_off_integral (hJ : ∀ z, J (J z) = -z) (hp : M.complexPlanes J)
    (_hf : Trig M.periods f) (hg : Trig M.periods g) :
    M.verticalLocal D r (M.verticalWeight f f)
      (M.verticalDdc (M.frameRotation J) g g) (M.curvatureBlock B) =
      -(D^2/(2*π*r^2)) * ∫ z, M.momentKernel J B f g f g z ∂M.ρ.prod M.ρ := by
  have he : (fun z : X × X => M.verticalWeight f f z.1 z.2 *
      mixedSlot (M.verticalDdc (M.frameRotation J) g g z.1 z.2) (M.curvatureBlock B z.1 z.2))
      =ᵐ[M.ρ.prod M.ρ] fun z => -(1/(2*π)) * M.momentKernel J B f g f g z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae M.ortho,
      Measure.quasiMeasurePreserving_snd.ae M.ortho,Measure.quasiMeasurePreserving_fst.ae hp,
      Measure.quasiMeasurePreserving_snd.ae hp] with z ox oy hx hy
    rw [M.verticalDdc_off J B hJ ox oy hx hy hg hg]
    simp only [momentKernel,weightedDerivative,verticalWeight,metricProductWeight,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [verticalLocal,integral_congr_ae he,integral_const_mul]
  ring

theorem TorusSample.vertical_off_dirichlet (hJ : ∀ z, J (J z) = -z)
    (hp : M.complexPlanes J) (hf : Trig M.periods f) (hg : Trig M.periods g) :
    M.verticalLocal D r (M.verticalWeight f f)
      (M.verticalDdc (M.frameRotation J) g g) (M.curvatureBlock B) =
      D^2/(2*π*r^2) * ∫ z, M.momentKernel J B f g g f z ∂M.ρ.prod M.ρ := by
  rw [M.vertical_off_integral J B D r hJ hp hf hg,M.momentKernel_skew J B hf hg,neg_mul_neg]

theorem TorusSample.vertical_off_symm (hJ : ∀ z, J (J z) = -z) (hp : M.complexPlanes J)
    (hf : Trig M.periods f) (hg : Trig M.periods g) :
    M.verticalLocal D r (M.verticalWeight f f)
      (M.verticalDdc (M.frameRotation J) g g) (M.curvatureBlock B) =
    M.verticalLocal D r (M.verticalWeight g g)
      (M.verticalDdc (M.frameRotation J) f f) (M.curvatureBlock B) := by
  rw [M.vertical_off_dirichlet J B D r hJ hp hf hg,M.vertical_off_dirichlet J B D r hJ hp hg hf,
    M.momentKernel_integral J B hf hg hg hf,M.momentKernel_integral J B hg hf hf hg]
  simp only [mul_comm (M.directionMoment _ g f)]

theorem TorusSample.vertical_off_self (hJ : ∀ z, J (J z) = -z)
    (hp : M.complexPlanes J) (hf : Trig M.periods f) :
    M.verticalLocal D r (M.verticalWeight f f)
      (M.verticalDdc (M.frameRotation J) f f) (M.curvatureBlock B) = 0 := by
  rw [M.vertical_off_integral J B D r hJ hp hf hf,M.momentKernel_integral J B hf hf hf hf]
  simp [M.moment_zero _ hf]

end
end Bogomolov
