import Bogomolov.MomentTest
import Bogomolov.ProductProjection
import Bogomolov.MetricStokes

/-! Operator moments of periodic tests in a measured tangent frame. -/
open Set Module MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E X ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype ι] [Fintype κ]
    (M : TorusSample E X ι κ) {f : E → ℝ}

def TorusSample.moment (f : E → ℝ) :=
  ∫ x, f (M.p x) • pairProjection (M.T x) ∂M.ρ

theorem TorusSample.moment_integrable (hf : Trig M.periods f) :
    Integrable (fun x => f (M.p x) • pairProjection (M.T x)) M.ρ := by
  obtain ⟨B,hB⟩ := hf.bounded
  have hi : Integrable (fun x => pairProjection (M.T x)) M.ρ := by
    have h := pairProjection_continuous.measurable.comp (Measurable.of_eval M.hT)
    apply Integrable.of_bound h.aestronglyMeasurable (Fintype.card κ)
    filter_upwards [M.ortho] with x hx
    unfold pairProjection
    exact (norm_sum_le _ _).trans (by simp [hx.norm_eq_one])
  exact hi.bdd_smul B
    (hf.smooth.continuous.measurable.comp M.hp).aestronglyMeasurable
    (ae_of_all _ fun x => hB (M.p x))

theorem TorusSample.moment_inner (hf : Trig M.periods f) (u v : E) :
    ⟪u,M.moment f v⟫ = ∫ x, f (M.p x) *
      (∑ k, ⟪u,M.T x k⟫ * ⟪v,M.T x k⟫) ∂M.ρ := by
  have hi := M.moment_integrable hf
  let a := ContinuousLinearMap.apply ℝ E v
  have ha := a.integrable_comp hi
  rw [TorusSample.moment,ContinuousLinearMap.integral_apply hi]
  refine (integral_inner (𝕜 := ℝ) ha u).symm.trans (integral_congr_ae ?_)
  filter_upwards with x
  change ⟪u,f (M.p x) • pairProjection (M.T x) v⟫ = _
  simp only [pairProjection_apply,real_inner_smul_right,inner_sum]
  apply congrArg (f (M.p x) * ·)
  exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm v,mul_comm]

theorem TorusSample.moment_symmetric (hf : Trig M.periods f) :
    (M.moment f).toLinearMap.IsSymmetric := by
  intro u v
  change ⟪M.moment f u,v⟫ = ⟪u,M.moment f v⟫
  rw [real_inner_comm,M.moment_inner hf,M.moment_inner hf]
  simp only [mul_comm (inner ℝ v _) (inner ℝ u _)]

theorem TorusSample.moment_entry (hf : Trig M.periods f) (i j : ι) :
    ⟪M.b i,M.moment f (M.b j)⟫ = pairing M.b M.ρ M.p M.T i j f := by
  rw [M.moment_inner hf,pairing]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

end
end Bogomolov
