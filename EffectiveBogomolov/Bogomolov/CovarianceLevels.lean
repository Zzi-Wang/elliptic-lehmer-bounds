import Bogomolov.TorusObstruction
import Mathlib.Topology.Order.Monotone

/-! Ordered pairs and dense height levels suffice for covariance at
the essential minimum. -/
namespace Bogomolov
open MeasureTheory Module Set
noncomputable section
variable {E X ι κ V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype ι] [Fintype κ] [Fintype V]
    (M : V → TorusSample E X ι κ) (w : V → ℝ)
    {q : ι → ℝ} {g r μ : ℝ}

theorem covariance_of_ordered
    (h : ∀ i j, q i ≤ q j → ∀ (F : V → E → ℝ) (A G : ℝ),
    (∀ v, Trig (M v).periods (F v)) →
    (∀ v, (∫ x, F v ((M v).p x) ∂(M v).ρ) = 0) →
    (∀ v y, |F v y| ≤ A) →
    (∑ v, w v * ∫ x, tangentSq (M v).T (M v).p (F v) x ∂(M v).ρ) ≤ G^2 →
    (∑ v, w v * |pairing (M v).b (M v).ρ (M v).p (M v).T i j (F v)|)^4 ≤
      9*g^2*r^4*(24*g^3)*q i*q j^2*μ*A^2*G^2) :
    PlaceCovariance M w q g r μ := by
  intro i j F A G hf h₀ hA hG
  rcases le_total (q i) (q j) with hij | hji
  · rw [min_eq_left hij,max_eq_right hij]
    exact h i j hij F A G hf h₀ hA hG
  · have he (v : V) : pairing (M v).b (M v).ρ (M v).p (M v).T j i (F v) =
        pairing (M v).b (M v).ρ (M v).p (M v).T i j (F v) := by
      unfold pairing projection
      simp only [mul_comm (inner ℝ ((M v).b j) _) (inner ℝ ((M v).b i) _)]
    rw [min_eq_right hji,max_eq_left hji]
    simpa only [he] using h j i hji F A G hf h₀ hA hG

theorem covariance_at_minimum {A I F : Type*} [AddCommGroup A] [Fintype I]
    [Field F] [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {P : A → I → F} (H : PolarizedModel P) {S : Set A} (hs : IntegralProper P S)
    (h : ∀ t ∈ thresholds P 1 S, PlaceCovariance M w q g r t) :
    PlaceCovariance M w q g r (minimumHeight P 1 S) := by
  have hm : minimumHeight P 1 S ∈ closure (thresholds P 1 S) :=
    csInf_mem_closure (thresholds_nonempty H 1 hs) ⟨0,fun _ ht => threshold_nonneg H hs ht⟩
  intro i j f B G hf h₀ hB hG
  let a := (∑ v, w v * |pairing (M v).b (M v).ρ (M v).p (M v).T i j (f v)|)^4
  let c := 9*g^2*r^4*(24*g^3)*min (q i) (q j)*max (q i) (q j)^2
  let U := {t : ℝ | a ≤ c*t*B^2*G^2}
  have hu : IsClosed U := isClosed_le continuous_const (by fun_prop)
  exact closure_minimal (show thresholds P 1 S ⊆ U from
    fun t ht => h t ht i j f B G hf h₀ hB hG) hu hm

end
end Bogomolov

