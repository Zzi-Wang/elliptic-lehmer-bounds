import SchemeBridge.LocalMoment

/-! Passage to the integral spectral projectors at the archimedean
places, before averaging. -/
open Bogomolov Set NumberField MeasureTheory Module Filter Topology
open scoped RealInnerProductSpace Pointwise
noncomputable section
namespace SchemeBridge

variable {A I F : Type*} [AddCommGroup A] [Fintype I] [DecidableEq I] [Field F]
    [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F] {P : A → I → F}
    {K : IntermediateField ℚ F} {m : ℕ}
    {D : ProjectiveMetricModel P K m} {H : PolarizedModel P}
    {S : Set A} {hs : IntegralProper P S} {w : InfinitePlace K} {i j : Fin (2*ambientDim P)}
    (R : SpectralPair D H hs w i j)
    (f : InfinitePlace K → archEuclidean P → ℝ)

variable (hf : ∀ v, Trig (D.sample H hs v).periods (f v))
    (h₀ : ∀ v, (∫ x, f v ((D.sample H hs v).p x) ∂(D.sample H hs v).ρ) = 0)

include hf h₀ in
theorem SpectralPair.localMoment_eq (t : ℝ) (n : ℕ) (v : InfinitePlace K) :
    R.localMoment f t n v =
      momentTest ((D.sample H hs v).moment (f v))
        ((D.sample H hs v).moment (fun z => f v z ^ 2))
        (-(∫ x, tangentSq (D.sample H hs v).T (D.sample H hs v).p (f v) x ∂(D.sample H hs v).ρ))
        (D.realRepresentation H v (R.left.op n)) (D.realRepresentation H v (R.right.op n))
        (R.weights n) ((R.left.scale n:ℝ)^2) ((R.right.scale n:ℝ)^2)
        (projectiveDegree P S) (dimension P S) t := by
  have hp := D.sample_prob H hs v
  have hx := D.sample_id H hs v
  have ht := D.sample_plane H hs v
  have hQ := metricProjection_sample _ _ _ hp hx ht
  have hm := metricMean_sample _ _ _ hp hx (f v)
  have hl := metricLaplacian_sample _ _ _ hp hx ht (hf v)
  dsimp only [localMoment,momentTest]
  rw [hQ,hQ,hm,h₀,hl]

include hf h₀ in
theorem SpectralPair.localMoment_limit (ht : transverse P S) (t : ℝ) (v : InfinitePlace K) :
    Tendsto (fun n => R.localMoment f t n v) atTop
      (𝓝 ((D.sample H hs v).momentValue (meanSpectrum D H hs w) i j (f v)
        (projectiveDegree P S) (dimension P S) t)) := by
  simp_rw [R.localMoment_eq f hf h₀]
  have h := momentTest_limit (D.sample H hs v).b
    (U := fun n => D.realRepresentation H v (R.left.op n))
    (V := fun n => D.realRepresentation H v (R.right.op n))
    (x := fun n => R.left.scale n) (y := fun n => R.right.scale n)
    (fun n k => R.left.value n (meanSpectrum D H hs w k))
    (fun n k => R.right.value n (meanSpectrum D H hs w k))
    (fun n => Nat.cast_pos.mpr (R.left.positive n))
    (fun n => Nat.cast_pos.mpr (R.right.positive n))
    (fun n => R.left.action n v) (fun n => R.right.action n v)
    R.left.tendsto R.right.tendsto R.limits
    (inv_ne_zero (D.sample_positive H hs w ht j).ne')
    ((D.sample H hs v).moment_symmetric (hf v))
    ((D.sample H hs v).moment (fun z => f v z ^ 2))
    (-(∫ x, tangentSq (D.sample H hs v).T (D.sample H hs v).p (f v) x ∂(D.sample H hs v).ρ))
    (projectiveDegree P S) (dimension P S) t
  rw [neg_mul] at h
  exact h


variable [NumberField K]

include hf h₀ in
theorem SpectralPair.average_limit (ht : transverse P S) (t : ℝ) :
    Tendsto (fun n => archMean (R.localMoment f t n)) atTop
      (𝓝 (archMean (fun v => (D.sample H hs v).momentValue (meanSpectrum D H hs w)
        i j (f v) (projectiveDegree P S) (dimension P S) t))) :=
  tendsto_finsetSum Finset.univ fun v _ =>
    (R.localMoment_limit f hf h₀ ht t v).const_mul (archWeight v)

variable [IsTotallyComplex K]

include hf h₀ in
theorem SpectralPair.moment_bound (h : ActionField H K) {r : ℕ}
    (hr : dimension P S = 1+r) (ht : transverse P S)
    (hij : meanSpectrum D H hs w i ≤ meanSpectrum D H hs w j)
    {μ : ℝ} (hμ : μ ∈ thresholds P 1 S)
    {A₀ : ℝ} (hb : ∀ v z, |f v z| ≤ A₀) (t : ℝ) {σ : Bool}
    (hcuts : ∀ n, ∀ ε > 0, ∀ᶠ k in atTop, R.lineSlices h σ
      (fun v => metricSquareWeight (f v) (f v)) t (R.localMoment f t n) r n k ε) :
    archMean (fun v => (D.sample H hs v).momentValue (meanSpectrum D H hs w)
        i j (f v) (projectiveDegree P S) (dimension P S) t) ≤
      432*(ambientDim P:ℝ)^4 * meanSpectrum D H hs w i * meanSpectrum D H hs w j *
        (projectiveDegree P S:ℝ)^2 * μ := by
  refine R.weighted_limit (v := w) (a := |t| * A₀^2) (by omega)
    ht hij hμ (R.average_limit f hf h₀ ht t) ?_
  filter_upwards with n
  obtain ⟨hT,hp,hB,_⟩ := D.metric_square_constants H hs hf hb (R.weights n)
    ((R.left.scale n:ℝ)^2) t
  exact R.uniform_bound h hr hμ hT hp hB (hcuts n)

end SchemeBridge
end
