import Bogomolov.MetricLineConstants

/-! The actual product test on the square torus. Frequencies are
pulled back along the two projections without any choice of a
splitting of either factor's period lattice. -/

open Set Module NumberField MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Bogomolov
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Γ : AddSubgroup E} {Λ : AddSubgroup (WithLp 2 (E × E))}
    {f g : E → ℝ}

def metricSquareWeight (f g : E → ℝ) (z : WithLp 2 (E × E)) := f z.ofLp.1 * g z.ofLp.2

omit [InnerProductSpace ℝ E] in
theorem metricSquareWeight_bound {a b : ℝ}
    (hf : ∀ x, |f x| ≤ a) (hg : ∀ x, |g x| ≤ b) (z : WithLp 2 (E × E)) :
    |metricSquareWeight f g z| ≤ a*b := by
  rw [metricSquareWeight,abs_mul]
  exact mul_le_mul (hf _) (hg _) (abs_nonneg _) ((abs_nonneg _).trans (hf 0))

theorem Trig.square_left (hf : Trig Γ f) (hΛ : ∀ z ∈ Λ, z.ofLp.1 ∈ Γ) :
    Trig Λ (fun z => f z.ofLp.1) := by
  induction hf with
  | @mode k hk a =>
    let u := WithLp.toLp 2 (k,(0:E))
    have h (z : WithLp 2 (E × E)) : ⟪u,z⟫ = ⟪k,z.ofLp.1⟫ := by
      rw [WithLp.prod_inner_apply]
      exact add_eq_left.mpr (inner_zero_left _)
    have hu : Frequency Λ u := by
      intro z hz
      rw [h]
      exact hk _ (hΛ z hz)
    have he : (fun z : WithLp 2 (E × E) => wave k a z.ofLp.1) = wave u a := by
      funext z
      rw [wave,wave,h]
    rw [he]
    exact Trig.mode hu a
  | add _ _ ih ig => exact ih.add ig
  | scale c _ ih => exact ih.scale c

theorem Trig.square_right (hg : Trig Γ g) (hΛ : ∀ z ∈ Λ, z.ofLp.2 ∈ Γ) :
    Trig Λ (fun z => g z.ofLp.2) := by
  induction hg with
  | @mode k hk a =>
    let u := WithLp.toLp 2 ((0:E),k)
    have h (z : WithLp 2 (E × E)) : ⟪u,z⟫ = ⟪k,z.ofLp.2⟫ := by
      rw [WithLp.prod_inner_apply]
      exact add_eq_right.mpr (inner_zero_left _)
    have hu : Frequency Λ u := by
      intro z hz
      rw [h]
      exact hk _ (hΛ z hz)
    have he : (fun z : WithLp 2 (E × E) => wave k a z.ofLp.2) = wave u a := by
      funext z
      rw [wave,wave,h]
    rw [he]
    exact Trig.mode hu a
  | add _ _ ih ig => exact ih.add ig
  | scale c _ ih => exact ih.scale c

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P)
    (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)

theorem metricSquare_periods (z : WithLp 2 (E × E)) :
    z ∈ geoPeriods H.squareModel (squareAxes H e) ↔
      z.ofLp.1 ∈ geoPeriods H e ∧ z.ofLp.2 ∈ geoPeriods H e := by
  rw [geoPeriods,geoPeriods,AddMonoidHom.mem_ker,squareUniform,
    AddMonoidHom.mem_ker,AddMonoidHom.mem_ker,Prod.ext_iff]
  rfl

theorem metricSquareWeight_trig (hf : Trig (geoPeriods H e) f) (hg : Trig (geoPeriods H e) g) :
    Trig (geoPeriods H.squareModel (squareAxes H e)) (metricSquareWeight f g) :=
  (hf.square_left (fun z hz => ((metricSquare_periods H e z).mp hz).1)).mul
    (hg.square_right (fun z hz => ((metricSquare_periods H e z).mp hz).2))

variable {F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    {R : A → I → F} {K : IntermediateField ℚ F} {m : ℕ}
    (D : ProjectiveMetricModel R K m) (G : PolarizedModel R)
    {S : Set A} (hs : IntegralProper R S) (v : InfinitePlace K)

theorem ProjectiveMetricModel.metric_square_trig {f g : archEuclidean R → ℝ}
    (hf : Trig (D.sample G hs v).periods f) (hg : Trig (D.sample G hs v).periods g) :
    Trig (geoPeriods (archFiberModel G v).squareModel
      (squareAxes (archFiberModel G v) (D.archAxes G v))) (metricSquareWeight f g) := by
  rw [D.sample_periods] at hf hg
  exact metricSquareWeight_trig _ _ hf hg


variable [NumberField K] {f : InfinitePlace K → archEuclidean R → ℝ} {B : ℝ}
    (hf : ∀ v, Trig (D.sample G hs v).periods (f v))
    (hb : ∀ v y, |f v y| ≤ B)

include hf hb in
theorem ProjectiveMetricModel.metric_square_constants (W : SquareWeights) (x t : ℝ) :
    let T := fun v => metricSquareWeight (f v) (f v)
    (∀ v, ContDiff ℝ 2 (T v)) ∧
    (∀ v, ∀ g ∈ geoPeriods (archFiberModel G v).squareModel
      (squareAxes (archFiberModel G v) (D.archAxes G v)), ∀ y, T v (g+y) = T v y) ∧
    (∀ v y, |T v y| ≤ B^2) ∧
    ∃ (C : ℝ) (N : ℕ) (a : ℝ), 0 < N ∧ 0 ≤ a ∧
      (∀ v, MetricSecondBound (T v) C) ∧
      (∀ k, |arithTwistScale W k x * t| * C ≤ Real.pi * (graphScale k * (2*(N:ℝ)))) ∧
      (∀ v : InfinitePlace K, metricNodeError (D.lift.map v.embedding) W N ≤ a) ∧
      Filter.Tendsto (fun k => (N:ℝ) * (2*(a+a)) / graphScale k)
        Filter.atTop (nhds 0) := by
  let T := fun v => metricSquareWeight (f v) (f v)
  have ht (v) := D.metric_square_trig G hs v (hf v) (hf v)
  have h₁ (v) : ContDiff ℝ 2 (T v) := (ht v).smooth.of_le (by simp)
  have h₂ (v) : ∀ g ∈ geoPeriods (archFiberModel G v).squareModel
      (squareAxes (archFiberModel G v) (D.archAxes G v)), ∀ y, T v (g+y) = T v y :=
    fun _ hg => (ht v).periodic hg
  exact ⟨h₁,h₂,fun v z => (metricSquareWeight_bound (hb v) (hb v) z).trans_eq
    (pow_two B).symm,D.metric_line_constants G h₁ h₂ W x t⟩

end
end Bogomolov
