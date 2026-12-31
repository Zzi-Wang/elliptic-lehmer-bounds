import Bogomolov.MetricVariation

/-! Two vertical slots. Fubini and integration by parts give the
negative Dirichlet pairing with the normalization ddᶜ = (i/π)∂∂̄. -/

open MeasureTheory Matrix Real
namespace Bogomolov
noncomputable section

variable {E X ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype ι] [Fintype κ]
    (M : TorusSample E X ι κ) (D r : ℝ) (B : Finset ι) {f g h k : E → ℝ}

def TorusSample.weightedPair (f g : E → ℝ) (x : X) :=
  M.partialTrace B x * (f (M.p x) * g (M.p x))

theorem TorusSample.weightedPair_symm (f g : E → ℝ) :
    M.weightedPair B f g = M.weightedPair B g f := by
  ext; simp [weightedPair,mul_comm]

theorem TorusSample.weightedPair_integrable (hf : Trig M.periods f) (hg : Trig M.periods g) :
    Integrable (M.weightedPair B f g) M.ρ := by
  obtain ⟨C,hC⟩ := (hf.mul hg).bounded
  exact (trace_integrable M B).mul_bdd ((hf.mul hg).integrable_comp M.hp).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC _)

theorem TorusSample.vertical_fubini (hf : Trig M.periods f) :
    verticalIntegral M B f =
      2 * (∫ x, tangentSq M.T M.p f x ∂M.ρ) * (∫ x, M.weightedPair B f f x ∂M.ρ) := by
  have hj := M.weightedPair_integrable B hf hf
  have hi := M.vertical_square_integrable hf
  unfold verticalIntegral
  simp only [sq]
  change (∫ z : X × X, tangentSq M.T M.p f z.1 * M.weightedPair B f f z.2 +
    M.weightedPair B f f z.1 * tangentSq M.T M.p f z.2 ∂M.ρ.prod M.ρ) = _
  rw [integral_add (hi.mul_prod hj) (hj.mul_prod hi),
    integral_prod_mul (tangentSq M.T M.p f) (M.weightedPair B f f),
    integral_prod_mul (M.weightedPair B f f) (tangentSq M.T M.p f)]
  ring

theorem TorusSample.verticalIntegral_nonneg (f : E → ℝ) : 0 ≤ verticalIntegral M B f := by
  unfold verticalIntegral
  apply integral_nonneg
  intro z
  have hx := trace_nonneg M B z.1
  have hy := trace_nonneg M B z.2
  unfold tangentSq
  positivity

variable [DecidableEq κ]

theorem TorusSample.verticalLocal_pair (hf : Trig M.periods f) (hg : Trig M.periods g)
    (hh : Trig M.periods h) (hk : Trig M.periods k) :
    -M.verticalLocal D r (M.verticalWeight f g) (M.verticalHessian h k) (M.diagonalBlock B) =
      D^2/(4*π*r^2) *
        ((∫ x, M.tangentPair f h x ∂M.ρ) * (∫ x, M.weightedPair B g k x ∂M.ρ) +
         (∫ x, M.weightedPair B f h x ∂M.ρ) * (∫ x, M.tangentPair g k x ∂M.ρ)) := by
  let a (x : X) := f (M.p x) * M.tangentLaplacian h x
  let b (y : X) := g (M.p y) * M.tangentLaplacian k y
  have h₁ : Integrable a M.ρ := M.laplacian_integrable hf hh
  have h₂ : Integrable b M.ρ := M.laplacian_integrable hg hk
  have h₃ := M.weightedPair_integrable B hf hh
  have h₄ := M.weightedPair_integrable B hg hk
  have he (x y : X) : M.verticalWeight f g x y *
      mixedSlot (M.verticalHessian h k x y) (M.diagonalBlock B x y) =
      (a x * M.weightedPair B g k y + M.weightedPair B f h x * b y) / (4*π) := by
    rw [M.verticalHessian_axis]
    unfold verticalWeight metricProductWeight weightedPair a b
    ring
  unfold verticalLocal
  simp_rw [he]
  rw [integral_div,integral_add (h₁.mul_prod h₄) (h₃.mul_prod h₂),
    integral_prod_mul a (M.weightedPair B g k),integral_prod_mul (M.weightedPair B f h) b]
  unfold a b
  rw [M.integration_by_parts hf hh,M.integration_by_parts hg hk]
  ring

theorem TorusSample.verticalLocal_symmetry (hf : Trig M.periods f) (hg : Trig M.periods g)
    (hh : Trig M.periods h) (hk : Trig M.periods k) :
    M.verticalLocal D r (M.verticalWeight f g) (M.verticalHessian h k) (M.diagonalBlock B) =
    M.verticalLocal D r (M.verticalWeight h k) (M.verticalHessian f g) (M.diagonalBlock B) := by
  apply neg_injective
  rw [M.verticalLocal_pair D r B hf hg hh hk,M.verticalLocal_pair D r B hh hk hf hg,
    M.tangentPair_symm f h,M.tangentPair_symm g k,M.weightedPair_symm B g k,
    M.weightedPair_symm B f h]

theorem TorusSample.verticalLocal_energy (hf : Trig M.periods f) :
    -M.verticalLocal D r (M.verticalWeight f f) (M.verticalHessian f f) (M.diagonalBlock B) =
      D^2/(4*π*r^2) * verticalIntegral M B f := by
  rw [M.verticalLocal_pair D r B hf hf hf hf,M.tangentPair_self,M.vertical_fubini B hf]
  ring

theorem TorusSample.verticalLocal_nonpos (hf : Trig M.periods f) :
    M.verticalLocal D r (M.verticalWeight f f) (M.verticalHessian f f) (M.diagonalBlock B) ≤ 0 := by
  rw [← neg_nonneg,M.verticalLocal_energy D r B hf]
  exact mul_nonneg (by positivity) (M.verticalIntegral_nonneg B f)

end
end Bogomolov
