import SchemeBridge.CommonMean
import SchemeBridge.MetricFamilyHeight
import Bogomolov.GramBound

/-! Domination of Néron–Tate heights for polynomial contractions
of the mean. Positivity is tested on the actual point, with a
functional supplied by the geometric comparison theorem. -/
open Bogomolov NumberField Set Module
noncomputable section
namespace SchemeBridge
variable {A I F : Type*} [AddCommGroup A] [Fintype I] [DecidableEq I] [Field F]
    [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F] {P : A → I → F}
    {K : IntermediateField ℚ F} {m : ℕ}
    (D : ProjectiveMetricModel P K m) (H : PolarizedModel P)
    {S : Set A} (hs : IntegralProper P S)

variable (w v : InfinitePlace K)

theorem point_functional_bands (x : A) :
    ∃ L : Module.End ℝ (archEuclidean P) →ₗ[ℝ] ℝ,
      (∀ u : geoEndRing H, L (polarizationGram (D.realRepresentation H v u)) =
        canonical P 1 (u.val x)) ∧ L 1 = canonical P 1 x ∧
      ∀ i, 0 ≤ ∑ j ∈ band (meanSpectrum D H hs w) i, L (axisEnd (D.sample H hs v).b j) := by
  obtain ⟨L,hL,h₀⟩ := metric_height_linear D H v (Nat.zero_lt_of_lt (H.dim_lt hs)) x
  obtain ⟨n,u,hn,hu⟩ := common_algebraic_mean D H hs w
  have hp (t : geoEndRing H) : 0 ≤ L (polarizationGram (D.realRepresentation H v t)) := by
    rw [hL]
    exact H.nonneg _ _
  exact ⟨L,hL,h₀,spectral_band_nonneg _ (fun z => (D.sample H hs z).b)
    (common_frame D H hs w) hn hu v L hp⟩

theorem spectral_height_bound (u : geoEndRing H) (f : ℝ → ℝ) (a : ℝ)
    (hf : ∀ i, (f (meanSpectrum D H hs w i))^2 ≤ 1)
    (he : ∀ i, D.realRepresentation H v u ((D.sample H hs v).b i) =
      (a * f (meanSpectrum D H hs w i)) • (D.sample H hs v).b i) (x : A) :
    canonical P 1 (u.val x) ≤ a^2 * canonical P 1 x := by
  obtain ⟨L,hL,h₀,hb⟩ := point_functional_bands D H hs w v x
  rw [← hL,← h₀]
  exact spectral_gram_bound _ L f a hb hf he

end SchemeBridge
end

