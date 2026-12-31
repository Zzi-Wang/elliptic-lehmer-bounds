import Bogomolov.MetricDdc

/-! Pullback of a vertical intersection from the actual complex fibers of
a descended number-field model. The mixed term and Dirichlet term are
computed from the same local logarithmic norm. -/

open NumberField Matrix MeasureTheory Real
namespace Bogomolov
noncomputable section

variable {E X ι κ I A F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype ι] [Fintype κ] [DecidableEq κ]
    [Fintype I] [Field F] [CharZero F] [AddCommGroup A]
    {P : A → I → F} {K : IntermediateField ℚ F} [NumberField K] {m : ℕ}
    {D : ProjectiveMetricModel P K m}
    (M : InfinitePlace K → TorusSample E X ι κ)
    (j : ∀ v : InfinitePlace K, X → D.variety v.embedding)
    (d r : ℝ)

def ArchMetricWeight.squareIntersection (W : ArchMetricWeight D)
    (U V : InfinitePlace K → X → X → Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ) :=
  archMean fun v => (M v).verticalLocal d r
    (fun x y => -Real.log (W.unitNorm v (j v x) (j v y) 1)) (U v) (V v)

variable (u : ∀ v : InfinitePlace K, Projectivization ℂ (I → ℂ) → E ⧸ (M v).periods)
    (hu : ∀ v, ContinuousOn (u v) (D.variety v.embedding))
    (hj : ∀ v x, u v (j v x) = QuotientAddGroup.mk ((M v).p x))
    (f : InfinitePlace K → E → ℝ) (hf : ∀ v, Trig (M v).periods (f v))

include hj

theorem squareIntersection_trig (U V : InfinitePlace K → X → X → Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ) :
    (trigWeight M u f hu hf).squareIntersection M j d r U V = archVertical M d r f U V := by
  have he (v : InfinitePlace K) :
      (fun x y => -Real.log ((trigWeight M u f hu hf).unitNorm v (j v x) (j v y) 1)) =
        (M v).verticalLog (f v) :=
    funext fun x => funext fun y =>
      trigWeight_unit M u hu f hf v (fun a => j v a) (hj v) x y
  unfold ArchMetricWeight.squareIntersection archVertical
  simp_rw [he]

theorem squareIntersection_diagonal (B : Finset ι)
    (hn : (Fintype.card κ:ℝ) = 2*r) (hr : 0 < r) :
    (trigWeight M u f hu hf).squareIntersection M j d r
      (fun _ => standardSquare X κ) (fun v => (M v).diagonalBlock B) =
        d^2/(2*r) * ∑ v, archWeight v * diagonalIntegral (M v) B (f v) := by
  rw [squareIntersection_trig M j d r u hu hj f hf,archVertical_diagonal M d r B f hn hr]

theorem squareIntersection_centred (B : Finset ι)
    (hn : (Fintype.card κ:ℝ) = 2*r) (hr : 0 < r)
    (hc : ∀ v, (∫ x, f v ((M v).p x) ∂(M v).ρ) = 0) :
    (trigWeight M u f hu hf).squareIntersection M j d r
      (fun _ => standardSquare X κ) (fun v => (M v).diagonalBlock B) = 0 := by
  rw [squareIntersection_trig M j d r u hu hj f hf,archVertical_centred M d r B f hn hr hf hc]

theorem squareIntersection_block (U V : Finset ι) :
    (trigWeight M u f hu hf).squareIntersection M j d r
      (fun v => (M v).curvatureBlock U) (fun v => (M v).curvatureBlock V) =
        -(d^2/r^2) * ∑ v, archWeight v * blockIntegral (M v) U V (f v) := by
  rw [squareIntersection_trig M j d r u hu hj f hf,archVertical_block]

theorem squareIntersection_pairings (U V : Finset ι) :
    (trigWeight M u f hu hf).squareIntersection M j d r
      (fun v => (M v).curvatureBlock U) (fun v => (M v).curvatureBlock V) =
        -(d^2/r^2) * ∑ v, archWeight v * (∑ i ∈ U, ∑ k ∈ V,
          pairing (M v).b (M v).ρ (M v).p (M v).T i k (f v) ^ 2) := by
  rw [squareIntersection_block M j d r u hu hj f hf]
  simp_rw [fun v => blockIntegral_eq (M v) U V (hf v)]

theorem squareIntersection_energy (B : Finset ι)
    (J : InfinitePlace K → X → Matrix κ κ ℝ) (hJ : ∀ v x, J v x * (J v x)ᵀ = 1) :
    -(trigWeight M u f hu hf).squareIntersection M j d r
      (fun v => (M v).verticalDdc (J v) (f v) (f v)) (fun v => (M v).diagonalBlock B) =
        d^2/(4*π*r^2) * ∑ v, archWeight v * verticalIntegral (M v) B (f v) := by
  rw [squareIntersection_trig M j d r u hu hj f hf]
  unfold archVertical archMean
  simp only [TorusSample.verticalLog_eq,← Finset.sum_neg_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_neg,(M v).verticalDdc_energy (J v) (hJ v) (hf v) B d r,mul_left_comm]

end
end Bogomolov
