import SchemeBridge.CommonMean
import Bogomolov.ArithOrbitMean

/-! Simultaneous equality of normalized mean tangent projections for
a subvariety and an integral curve cut in a doubling graph. -/
open Bogomolov NumberField Set Module
noncomputable section
namespace SchemeBridge
variable {A I F : Type*} [Field F] [Fintype I] [DecidableEq I] [AddCommGroup A]
    [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {P : A → I → F} {S T : Set A} {k r m d : ℕ} {K : IntermediateField ℚ F}
    (D : ProjectiveMetricModel P K d) (H : PolarizedModel P)
    (hs : IntegralProper P S) (ht : IntegralProper P T)

theorem orbit_flag_mean (h : ProjectiveFlag (orbitPair P k) S T r m)
    (hd : dimension P S = 1+r) (v : InfinitePlace K) :
    D.sampleMean H hs v = (dimension P S:ℝ) • D.sampleMean H ht v :=
  h.mean_scale D H hs ht v hd (metric_weighted_trace D H hs v) (metric_weighted_trace D H ht v)

theorem orbit_flag_frame (h : ProjectiveFlag (orbitPair P k) S T r m)
    (hd : dimension P S = 1+r) (v w : InfinitePlace K) (i : Fin (2*ambientDim P)) :
    D.sampleMean H ht v ((D.sample H hs v).b i) =
      (meanSpectrum D H hs w i / dimension P S) • (D.sample H hs v).b i := by
  have h₁ := common_frame D H hs w v i
  rw [orbit_flag_mean D H hs ht h hd v,LinearMap.smul_apply] at h₁
  have h₂ : (dimension P S:ℝ) ≠ 0 := by rw [hd];positivity
  rw [div_eq_inv_mul,mul_smul,← h₁,inv_smul_smul₀ h₂]

theorem orbit_flag_common_mean (h : ProjectiveFlag (orbitPair P k) S T r m)
    (hd : dimension P S = 1+r) (w : InfinitePlace K) :
    ∃ (n : ℕ) (u : geoEndRing H), 0 < n ∧
      ∀ v, D.realRepresentation H v u = (n:ℝ) • D.sampleMean H hs v ∧
        D.realRepresentation H v u = ((n:ℝ)*dimension P S) • D.sampleMean H ht v := by
  obtain ⟨n,u,hn,hu⟩ := common_algebraic_mean D H hs w
  refine ⟨n,u,hn,fun v => ⟨hu v,?_⟩⟩
  rw [hu,orbit_flag_mean D H hs ht h hd v,mul_smul]

end SchemeBridge
end

