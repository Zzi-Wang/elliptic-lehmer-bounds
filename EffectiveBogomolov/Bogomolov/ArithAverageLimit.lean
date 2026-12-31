import Bogomolov.ArithNodeFields

/-! Passage from simultaneous estimates at every extension of every
place to a normalized arithmetic average. The precision and the fields
of definition can both vary with the graph power. -/
namespace Bogomolov
open Set NumberField Filter Topology
noncomputable section

theorem arith_vanishing_precision (p : ℕ → ℝ → Prop)
    (h : ∀ ε > 0, ∀ᶠ k in atTop, p k ε) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ k in atTop, p k (e k) := by
  classical
  let q := fun k n : ℕ => p k (1/((n:ℝ)+1))
  have hq (n : ℕ) : ∀ᶠ k in atTop, q k n := h _ (by positivity)
  let j := fun k : ℕ => Nat.findGreatest (q k) k
  have hj : Tendsto j atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop n,hq n] with k hk hp
    exact Nat.le_findGreatest hk hp
  refine ⟨fun k => 1/((j k:ℝ)+1),tendsto_one_div_add_atTop_nhds_zero_nat.comp hj,?_⟩
  exact (hq 0).mono fun k hk => Nat.findGreatest_spec (Nat.zero_le k) hk

variable {Y I F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {K L : IntermediateField ℚ F}

theorem arithMeanOver_div [NumberField L] (h : K ≤ L) (f : ArithAbove K → ℝ) (z : ℝ) :
    arithMeanOver h f / z = arithMeanOver h (fun v => f v / z) := by
  simp only [arithMeanOver,archMean,Finset.sum_div,mul_div_assoc]

variable [IsAlgClosed F] [Fintype I] [DecidableEq I] [AddCommGroup Y]
    {P : Y → I → F} [NumberField K] {m : ℕ}
    (D : ProjectiveMetricModel P K m) (H : PolarizedModel P)
    (h : ActionField H K) (u : geoEndRing H) (σ : Bool) (W : SquareWeights) (k : ℕ)
    (X : Set (Y × Y)) (T : InfinitePlace K → MetricSquareTest P) (t : ℝ)

theorem ProjectiveMetricModel.lineAverage_compare_scaled {g : InfinitePlace K → ℝ} {ε z : ℝ}
    (he : ∀ v : InfinitePlace K, ∀ τ : F →+* ℂ,
      ∀ hτ : τ.comp K.val.toRingHom = v.embedding,
      |D.metricLineValue H h v hτ u σ W k X (T v) t / z - g v| ≤ ε) :
    |D.lineAverage H u σ W k X h T t / z - archMean g| ≤ ε := by
  rw [lineAverage,lineAverageOver,arithMeanOver_div]
  exact arithMeanOver_compare _ fun ζ => he ζ.place ζ.embedding ζ.over

end
end Bogomolov
