import SchemeBridge.ArithMoment
import SchemeBridge.SliceReduction
import SchemeBridge.CutMass
import Bogomolov.GeoTanSelectFlag

/-! Simultaneous arithmetic and analytic slicing. The choice of the
graph level is made before either flag, and the second power may be
taken arbitrarily far out after the first curve has been fixed. -/
open Bogomolov Set NumberField Filter Topology
noncomputable section
namespace SchemeBridge

variable {A I F : Type*} [AddCommGroup A] [Fintype I] [DecidableEq I] [Field F]
    [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F] {P : A → I → F}
    {K : IntermediateField ℚ F} {m : ℕ} [NumberField K]
    {D : ProjectiveMetricModel P K m} {H : PolarizedModel P}
    {S : Set A} {hs : IntegralProper P S} {w : InfinitePlace K} {i j : Fin (2*ambientDim P)}
    (R : SpectralPair D H hs w i j) {r : ℕ}

theorem SpectralPair.lineSlices_exists (h : ActionField H K)
    (hK : ConeOver (fun x : S => P x) K)
    (hr : dimension P S = 1+r) {f : InfinitePlace K → archEuclidean P → ℝ}
    (hf : ∀ v, Trig (D.sample H hs v).periods (f v))
    (σ : Bool) (t : ℝ) (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, R.lineSlices h σ (fun v => metricSquareWeight (f v) (f v)) t
      (R.localMoment f t n) r n k ε := by
  obtain ⟨η,δ,hη,hδ,hq⟩ := R.lineSlices_tolerances h hf σ n t hK hr hε
  have hG : GeoSquareTests D H (R.pairTests σ f n t) :=
    D.metric_mixed_tests H hs hf (R.left.op n) σ (R.weights n)
      ((R.weights n).a*(R.left.scale n:ℝ)^2*t)
  have h₁ := geo_select_orbit D H h (orbitCutMass D H h)
    (D.metric_orbit_tests H hs hf) hη r
  have h₂ := geo_select_square D H h (R.right.op n) (R.weights n) σ
    (squareCutMass D H h (R.right.op n) (R.weights n) σ) hG hδ
  filter_upwards [h₁,h₂] with k ha hb
  obtain ⟨T,l,c,ht,hd,hf',hc,hT⟩ := ha S hs hr
  obtain ⟨U,l',c',hu,_,hl,hc',hU⟩ := hb T ht hd
  exact hq k l l' T U c c' ht hu hf' hl hc hc' hT hU

variable [IsTotallyComplex K]

theorem covariance_unconditional (D : ProjectiveMetricModel P K m) (H : PolarizedModel P)
    (hs : IntegralProper P S) (w : InfinitePlace K)
    (h : ActionField H K) (hK : ConeOver (fun x : S => P x) K)
    (hr : dimension P S = 1+r) (ht : transverse P S) {μ : ℝ} (hμ : μ ∈ thresholds P 1 S) :
    PlaceCovariance (D.sample H hs) archWeight (meanSpectrum D H hs w)
      (ambientDim P) (dimension P S) μ := by
  apply covariance_from_slices D H hs w h hr ht hμ
  intro i j _ R f hf
  exact R.lineSlices_exists h hK hr hf true

end SchemeBridge
end
