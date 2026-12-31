import SchemeBridge.MetricCycle
import Bogomolov.MetricGramTrace
import Bogomolov.MetricPowerExtension
import Bogomolov.ArchTransport

/-! Actual geometry of the first mixed coefficient on the whole
abelian variety and on an arbitrary integral proper subvariety. -/

open Bogomolov Set Module MeasureTheory LinearMap NumberField
open scoped RealInnerProductSpace
noncomputable section
namespace SchemeBridge

variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (H : PolarizedModel P) (u : GeoAlgebraicEnd P)
    {m : ℕ} (Q : QuarticLift I ℂ m) (hQ : Q.represents P)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (e : geoLie H.toKummerPresentation ≃ₗ[ℝ] E)
    (he : ∀ x y, ⟪e x,e y⟫ = canonicalLevi H Q x y)

include hQ he in
theorem metric_graph_ambient :
    (projectiveDegree P univ:ℝ) * (geoSquareTrace (geoConjEnd e (geoRepEnd H u))/2) =
      (ambientDim P:ℝ) * firstDegree (P ∘ u.toAddMonoidHom) P univ := by
  let w := stdOrthonormalBasis ℝ E
  apply metricEnd_firstDegree H u H.integral (metricGramPencil_ambient_deriv _ w)
  intro n hn
  let G := metricEndModel H u Nat.one_pos hn
  obtain ⟨k,D,hD⟩ := G.toKummerPresentation.rigid_lift
  obtain ⟨e',he',h⟩ := metricEndPower_ambient H u Q D hQ hD Nat.one_pos hn e he w
  have hz : @IsClosed _ (zariski P) univ := @isClosed_univ _ (zariski P)
  have hz' : @IsClosed _ (zariski (metricEndPower u 1 n)) univ :=
    @isClosed_univ _ (zariski (metricEndPower u 1 n))
  rw [metric_cycle_real_degree G D hD.1 e' he' hz' G.integral,
    metric_cycle_real_degree H Q hQ e he hz H.integral,Nat.cast_one] at h
  exact h

include hQ he in
theorem metric_graph_cycle (hc : GeoHermitian H.toKummerPresentation e)
    {S : Set A} (hs : IntegralProper P S) {g d : ℕ}
    (hg : ambientDim P = g) (hd : dimension P S = d) :
    let M := geoSampleAt H e hc hs hg hd
    let U := geoConjEnd e (geoRepEnd H u)
    (projectiveDegree P S:ℝ) * (trace ℝ E (M.mean * (adjoint U * U))/2) =
      (dimension P S:ℝ) * firstDegree (P ∘ u.toAddMonoidHom) P S := by
  intro M U
  apply metricEnd_firstDegree H u hs.integral (metricGramPencil_sample_deriv U M)
  intro n hn
  let G := metricEndModel H u Nat.one_pos hn
  obtain ⟨k,D,hD⟩ := G.toKummerPresentation.rigid_lift
  obtain ⟨e',he',h⟩ := metricEndPower_sample H u Q D hQ hD Nat.one_pos hn e he hc hs hg hd
  have hs' := metricEndPower_proper H u 1 hn hs
  rw [metric_cycle_real_degree G D hD.1 e' he' hs'.closed hs'.integral,
    metric_cycle_real_degree H Q hQ e he hs.closed hs.integral,Nat.cast_one] at h
  rw [hd]
  exact h

variable {F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    {T : A → I → F} {K : IntermediateField ℚ F} (D : ProjectiveMetricModel T K m)
    (H : PolarizedModel T) {S : Set A} (hs : IntegralProper T S)

theorem metric_ambient_trace (v : InfinitePlace K) (u : geoEndRing H) :
    (projectiveDegree T univ:ℝ) * (geoSquareTrace (D.realRepresentation H v u)/2) =
      (ambientDim T:ℝ) * firstDegree (T ∘ u.val) T univ := by
  let B := geoExtension (archFiberEmbedding v)
  let U := geoAlgEnd H u
  let M := B.endomorphism H.toKummerPresentation U
  have h := metric_graph_ambient (B.polarized H) M _ (D.arch_doubling H v)
    (D.archAxes H v) (D.archAxes_inner H v)
  have he := B.metricEndPower_first H U H.integral
  dsimp only at he
  rw [B.subvar_univ,geoAlgEnd_eq] at he
  have hd := B.projectiveDegree_eq H.toKummerPresentation univ
  rw [B.subvar_univ] at hd
  rw [hd] at h
  exact h.trans he

include hs in
theorem metric_weighted_trace (v : InfinitePlace K) (u : geoEndRing H) :
    let U := D.realRepresentation H v u
    (projectiveDegree T S : ℝ) *
      (trace ℝ (archEuclidean T) (D.sampleMean H hs v * (adjoint U * U))/2) =
      (dimension T S:ℝ) * firstDegree (T ∘ u.val) T S := by
  let B := geoExtension (archFiberEmbedding v)
  let U := geoAlgEnd H u
  let M := B.endomorphism H.toKummerPresentation U
  have h := metric_graph_cycle (B.polarized H) M _ (D.arch_doubling H v)
    (D.archAxes H v) (D.archAxes_inner H v) (D.archAxes_hermitian H v)
    (B.proper H.toKummerPresentation hs) (B.ambientDim_eq H.toKummerPresentation)
    (B.dimension_eq H.toKummerPresentation S)
  have he := B.metricEndPower_first H U hs.integral
  dsimp only at h he
  rw [geoAlgEnd_eq] at he
  rw [B.projectiveDegree_eq] at h
  exact h.trans he

theorem metric_ambient_invariant : GeoAmbientTrace (D.realRepresentation H) := by
  intro v w u
  have h := (metric_ambient_trace D H v u).trans (metric_ambient_trace D H w u).symm
  have hp : 0 < (projectiveDegree T univ:ℝ) := Int.cast_pos.mpr
    (projectiveDegree_pos T H.nonzero H.integral.1)
  exact (div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)).mp (mul_left_cancel₀ hp.ne' h)

theorem metric_weighted_invariant :
    GeoWeightedTrace (D.realRepresentation H) (D.sampleMean H hs) := by
  intro v w u
  have h := (metric_weighted_trace D H hs v u).trans (metric_weighted_trace D H hs w u).symm
  have hp : 0 < (projectiveDegree T S:ℝ) := Int.cast_pos.mpr
    (projectiveDegree_pos T H.nonzero hs.integral.1)
  exact (div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)).mp (mul_left_cancel₀ hp.ne' h)

end SchemeBridge
end

