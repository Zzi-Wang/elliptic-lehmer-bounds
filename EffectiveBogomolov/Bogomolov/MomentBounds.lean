import Bogomolov.MomentSample
import Bogomolov.Archimedean

/-! Bounds for the two coefficients of a spectral test. -/
open Set Module MeasureTheory Filter Topology
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E X ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype ι] [Fintype κ]
    (M : TorusSample E X ι κ) {f : E → ℝ}

def TorusSample.linearMoment (A B : Finset ι) (f : E → ℝ) :=
  momentBand M.b (M.moment f).toLinearMap A B

def TorusSample.energyMoment (B : Finset ι) (f : E → ℝ) :=
  (∫ x, tangentSq M.T M.p f x ∂M.ρ) *
    momentAxis M.b (M.moment (fun x => f x ^ 2)).toLinearMap B

theorem TorusSample.linearMoment_lower (hf : Trig M.periods f) {A B : Finset ι}
    {i j : ι} (hi : i ∈ A) (hj : j ∈ B) :
    |pairing M.b M.ρ M.p M.T i j f|^2 ≤ M.linearMoment A B f := by
  rw [sq_abs,← M.moment_entry hf]
  unfold TorusSample.linearMoment momentBand
  exact (Finset.single_le_sum (f := fun k => ⟪M.b i,M.moment f (M.b k)⟫^2)
    (fun _ _ => sq_nonneg _) hj).trans (Finset.single_le_sum
      (f := fun a => ∑ k ∈ B, ⟪M.b a,M.moment f (M.b k)⟫^2) (fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) hi)

theorem TorusSample.momentAxis_sq (hf : Trig M.periods f) (B : Finset ι) :
    momentAxis M.b (M.moment (fun x => f x ^ 2)).toLinearMap B =
      ∫ x, M.partialTrace B x * f (M.p x)^2 ∂M.ρ := by
  have h : Trig M.periods (fun x => f x ^ 2) := by simpa only [sq] using hf.mul hf
  unfold momentAxis TorusSample.partialTrace TorusSample.entry
  simp only [ContinuousLinearMap.coe_coe,M.moment_entry h,pairing,Finset.sum_mul]
  rw [integral_finsetSum B (fun i _ => projection_pair_integrable M.b M.hp M.hT M.ortho h i i)]

theorem TorusSample.energyMoment_bounds [DecidableEq ι] {q : ι → ℝ}
    (hQ : MeanDiagonal M.b M.ρ M.T q) {g : ℝ} (hn : (Fintype.card ι : ℝ) = 2*g)
    (hf : Trig M.periods f) {A : ℝ} (ha : ∀ x, |f x| ≤ A) (j : ι) (hj : 0 ≤ q j) :
    M.energyMoment (band q j) f ∈ Icc 0
      (2*g*q j*A^2 * ∫ x, tangentSq M.T M.p f x ∂M.ρ) := by
  let B := band q j
  have he : 0 ≤ ∫ x, tangentSq M.T M.p f x ∂M.ρ :=
    integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [energyMoment,M.momentAxis_sq hf]
  have hb (x : X) : f (M.p x)^2 ≤ A^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha _) 2
  have hi := (trace_integrable M B).mul_const (A^2)
  refine ⟨mul_nonneg he (integral_nonneg fun x =>
    mul_nonneg (trace_nonneg M B x) (sq_nonneg _)),?_⟩
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ he
  refine (integral_mono_of_nonneg (ae_of_all _ fun x =>
    mul_nonneg (trace_nonneg M B x) (sq_nonneg _)) hi (ae_of_all _ fun x =>
      mul_le_mul_of_nonneg_left (hb x) (trace_nonneg M B x))).trans ?_
  rw [integral_mul_const,partialTrace_mean M B hQ (fun _ h => band_eq q h)]
  gcongr
  exact band_card q hn j

end
end Bogomolov
