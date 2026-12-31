import Bogomolov.MetricPotentialSum

/-! The ordinary Fubini--Study potential has a periodic curvature
error with mean zero. This gives a single polynomial embedding of
degree 1+2n for which all normalized matrix entries of the error are
uniformly small throughout the torus. -/

open MeasureTheory Module
open scoped ContDiff
namespace Bogomolov
noncomputable section

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] {Γ : AddSubgroup E} {f : E → ℝ}

theorem metric_periodic_levi (hf : ContDiff ℝ ∞ f) (hp : ∀ y ∈ Γ, ∀ x, f (y+x) = f x)
    (u v : E) : MetricPeriodic Γ (fun x => hermitianLevi f x u v) := by
  have h (x) := leviRow_partial ((hf.of_le (by simp : (2:ℕ∞ω) ≤ ∞)).contDiffAt
    (x := x)) u v
  rw [← funext h]
  exact (leviRow_periodic u hf hp).partial _ _

theorem metric_levi_mean_zero [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [μ.IsAddHaarMeasure] [Countable Γ] {S : Set E}
    (hD : IsAddFundamentalDomain Γ S μ) (hS : Bornology.IsBounded S)
    (hf : ContDiff ℝ ∞ f) (hp : ∀ y ∈ Γ, ∀ x, f (y+x) = f x) (u v : E) :
    (∫ x in S, hermitianLevi f x u v ∂μ) = 0 := by
  simp_rw [fun x => (leviRow_partial ((hf.of_le (by simp : (2:ℕ∞ω) ≤ ∞)).contDiffAt
    (x := x)) u v).symm]
  exact (leviRow_periodic u hf hp).partial_integral hD hS v (Complex.I • v)

section
variable {V I A : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [MeasurableSpace V] [BorelSpace V]
    [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {m : ℕ} (H : PolarizedModel P) (Q : QuarticLift I ℂ m)
    (e : polarizationSpace H ≃ₗ[ℂ] V) [Fintype ι] (b : ι → V)
attribute [local instance] InnerProductSpace.complexToReal

theorem metric_levi_approximation (hQ : Q.represents P) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : Fin n → polarizationSpace H, ∀ i j x,
      ‖hermitianLevi (fsDifference H Q (shiftSystem H s) (shiftDegree (Fin n))) x
        (e.symm (b i)) (e.symm (b j))‖ ≤ (shiftDegree (Fin n) : ℝ) * ε := by
  let E := e.restrictScalars ℝ
  let Λ := geoPeriods H E
  let D := geoCell H E
  have : Countable Λ := geoPeriods_countable H E
  let L := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let g := basePotential H Q ∘ L
  have hg : ContDiff ℝ ∞ g := (basePotential_smooth H Q hQ).comp (L.restrictScalars ℝ).contDiff
  have hp (y) (hy : y ∈ Λ) (x) : g (y+x) = g x := by
    unfold g
    rw [Function.comp_apply,map_add]
    exact fsDifference_periodic H Q MvPolynomial.X 1 (L y) hy (L x)
  let F := fun i : ι × ι => fun x => hermitianLevi g x (b i.1) (b i.2)
  have h (i : ι × ι) : MetricPeriodic Λ (F i) := metric_periodic_levi hg hp (b i.1) (b i.2)
  have hv := geoCell_volume H E volume
  have hm (i : ι × ι) : (∫ x in D, F i x) = 0 := metric_levi_mean_zero
    (geoCell_fundamental H E volume) (geoCell_bounded H E) hg hp (b i.1) (b i.2)
  obtain ⟨n,hn,t,ht⟩ := metric_average_padded (geoPeriodBasis H E)
    (geoPeriodBasis_span H E) F (fun i => (h i).1.continuous) (fun i => (h i).2)
    (geoCell_fundamental H E volume) (geoCell_bounded H E) hv hm hε
  have he (i j) (y : V) : F (i,j) y =
      hermitianLevi (basePotential H Q) (e.symm y) (e.symm (b i)) (e.symm (b j)) :=
    hermitianLevi_linear L (((basePotential_smooth H Q hQ).of_le
      (by simp : (2:ℕ∞ω) ≤ ∞)).contDiffAt) (b i) (b j)
  refine ⟨n,hn,e.symm ∘ t,fun i j x => ?_⟩
  rw [shiftSystem_levi H Q hQ]
  simpa only [he i j,map_add,map_sub,e.symm_apply_apply,Function.comp_apply] using ht (i,j) (e x)

end
end
end Bogomolov
