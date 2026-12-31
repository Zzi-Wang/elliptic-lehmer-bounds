import Bogomolov.MetricPairedGauge
import Bogomolov.ArithGaugeFloor
import Bogomolov.GeoTanBaseDegree

/-! A weighted curve at one complex embedding. The comparison of
Hilbert functions follows from equality of projective cones. -/

open Set Filter Topology Module MeasureTheory MvPolynomial
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {X I A E F K : Type*} [Field K] [Field F] {P : X → I → F}
    {τ : F →+* ℂ} {R : A → I → ℂ} {S : Set A}

theorem MetricFiberImage.locus (h : MetricFiberImage P τ R S) :
    locusIdeal R S = locusIdeal (fun x => τ ∘ P x) univ := by
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro p ⟨⟨d,hd⟩,hp⟩
    apply Ideal.subset_span
    refine ⟨⟨d,hd⟩,fun x => ?_⟩
    obtain ⟨y,hy,c,_,hc⟩ := h.point x.val
    change eval (τ ∘ P x.val) p = 0
    rw [hc,hd.eval_smul,show eval (R y) p = 0 from hp ⟨y,hy⟩,mul_zero]
  · rintro p ⟨hd,hp⟩
    exact Ideal.subset_span ⟨hd,fun x => (h.cone x.val x.prop).2 p
      ⟨hd,fun a => hp ⟨a,mem_univ _⟩⟩⟩

variable [Fintype I]

theorem MetricFiberImage.hilbert_eq (h : MetricFiberImage P τ R S) :
    hilbert (locusIdeal R S) = hilbert (locusIdeal P univ) := by
  rw [h.locus,geo_scalar_hilbert]

theorem MetricFiberImage.dimension_eq (h : MetricFiberImage P τ R S) :
    dimension R S = dimension P univ := congrArg dimOf h.hilbert_eq

theorem MetricFiberImage.degree_eq (h : MetricFiberImage P τ R S) :
    projectiveDegree R S = projectiveDegree P univ := congrArg degreeOf h.hilbert_eq

variable [AddCommGroup A] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

structure MetricCurvePlace (P : X → I → F) (τ : F →+* ℂ) (A E : Type*) [AddCommGroup A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] where
  coords : A → I → ℂ
  model : PolarizedModel coords
  locus : Set A
  image : MetricFiberImage P τ coords locus
  proper : IntegralProper coords locus
  dim : dimension coords locus = 1
  m : ℕ
  lift : QuarticLift I ℂ m
  represents : lift.represents coords
  axes : geoLie model.toKummerPresentation ≃ₗ[ℝ] E
  inner : ∀ x y, ⟪axes x,axes y⟫ = canonicalLevi model lift x y
  test : E → ℝ
  smooth : ContDiff ℝ 2 test
  periodic : ∀ g ∈ geoPeriods model axes, ∀ x, test (g+x) = test x

variable (D : MetricCurvePlace P τ A E) {σ : K →+* F} {n : ℕ}
    (C : SeriesChart (seriesPower P n) σ)

def MetricCurvePlace.gauge (C : SeriesChart (seriesPower P n) σ) (t : ℝ) :
    ComplexGauge (Fin (powerRank P n)) :=
  C.metricGauge D.model D.lift D.axes D.test t D.represents D.image D.proper D.smooth D.periodic

def MetricCurvePlace.variation (t : ℝ) :=
  metricCurveVariation D.model D.axes D.locus D.test t

def MetricCurvePlace.nonneg (t : ℝ) : Prop :=
  ∀ᵐ x ∂metricCellMeasure D.model D.axes D.locus,
    0 ≤ metricCurveCurvature D.model D.axes D.locus D.test t x

def MetricCurvePlace.error (B : ℝ) : Prop :=
  ∀ a ∈ D.locus, |D.lift.green complexValue (D.coords a) - coordLog complexValue (D.coords a)| ≤ B

omit [MeasurableSpace E] [BorelSpace E] in
theorem MetricCurvePlace.error_default :
    D.error (Real.log (D.lift.factor complexValue)/3) := fun x _ => metricGreen_error _ D.represents x

theorem MetricCurvePlace.nonneg_small :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ → D.nonneg t := by
  obtain ⟨δ,hδ,h⟩ := metricCurveCurvature_radius D.model D.axes D.proper D.smooth
  exact ⟨δ,hδ,fun t ht => (h t ht).mono fun _ hx => hx.le⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem MetricCurvePlace.gauge_baseline {B : ℝ} (h : D.error B) (v : K →+* ℂ)
    (hv : τ.comp σ = v) :
    -(n:ℝ) * powerRank P n * B ≤ (D.gauge C 0).logDet - archChartLog v C.table := by
  subst v
  exact C.metricGauge_baseline D.model D.lift D.represents D.axes D.test D.image D.proper
    D.smooth D.periodic (fun x hx => by rw [← neg_sub]; exact (neg_le_abs _).trans (h x hx))

omit [MeasurableSpace E] [BorelSpace E] in
theorem MetricCurvePlace.gauge_point {B t a : ℝ} (h : D.error B)
    {z : Fin (powerRank P n) → ℂ} (hz : (D.gauge C t).size z ≤ Real.exp (-a))
    {x : E} (hx : x ∈ geoPeriodicLift D.model D.axes D.locus) :
    ‖eval (D.coords (geoUniform D.model D.axes x)) (metricCoefSum (C.metricLift τ) z)‖ ≤
      Real.exp (-a+n*B+n*t*D.test x) *
        coordNorm complexValue (D.coords (geoUniform D.model D.axes x))^n :=
  C.metricGauge_point D.model D.lift D.represents D.axes D.test t D.image D.proper
    D.smooth D.periodic _ hz hx ((le_abs_self _).trans (h _ hx))

theorem MetricCurvePlace.gauge_limit (C : ∀ n, SeriesChart (seriesPower P n) σ)
    {t : ℝ} (hn : D.nonneg t)
    (h : geoMass D.model D.axes D.locus = (projectiveDegree D.coords D.locus:ℝ)) :
    Tendsto (fun n => ((D.gauge (C n) t).logDet - (D.gauge (C n) 0).logDet) / (n:ℝ)^2)
      atTop (𝓝 (D.variation t)) := by
  have hd : dimension P univ = 1 := D.image.dimension_eq.symm.trans D.dim
  have hr : Tendsto (fun n => (Fintype.card (Fin (arithRank (seriesPower P n))):ℝ) / (n:ℝ))
      atTop (𝓝 (geoMass D.model D.axes D.locus)) := by
    rw [h,D.image.degree_eq]
    simp only [Fintype.card_fin]
    exact powerRank_limit hd
  exact metricGauge_variation D.model D.lift D.represents D.axes D.inner D.proper D.dim
    D.test D.smooth D.periodic (fun k => (C k).metricLift_homogeneous τ)
    (fun k => (C k).metricLift_independent_of_image D.image) hr hn

end
end Bogomolov
