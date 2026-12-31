import Bogomolov.MetricGaugeProduct

/-! Opposite vertical perturbations cancel on two projective
presentations of one geometric curve, even if their canonical
metrics have different Euclidean coordinate systems. -/

open Set NumberField MvPolynomial
namespace Bogomolov
noncomputable section

variable {I J : Type*}

theorem metric_outer_components {x x' : I → ℂ} {y y' : J → ℂ} {c : ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : outerVector x y = c • outerVector x' y') :
    (∃ a : ℂ, x = a • x') ∧ (∃ b : ℂ, y = b • y') := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  have he (i j) : x i * y j = c * (x' i * y' j) := congrFun h (i,j)
  constructor
  · refine ⟨c*y' j / y j,funext fun k => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hj,he]
    ring
  · refine ⟨c*x' i / x i,funext fun k => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hi,mul_comm (y k),he,mul_assoc]

variable {K L X A B E E' : Type*} [Field L] [Field K] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {P : X → I → L} {Q : X → J → L}
    [AddCommGroup A] [AddCommGroup B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {τ : L →+* ℂ} (D : MetricCurvePlace P τ A E) (D' : MetricCurvePlace Q τ B E')

def MetricCurvePlace.Pairs : Prop :=
  ∀ z ∈ metricCone (fun x => τ ∘ diagonalSeries P Q x),
    ∃ (x : E) (y : E'), x ∈ geoPeriodicLift D.model D.axes D.locus ∧
      y ∈ geoPeriodicLift D'.model D'.axes D'.locus ∧ D.test x = D'.test y ∧
      ∃ c : ℂ, z = c • outerVector (D.coords (geoUniform D.model D.axes x))
        (D'.coords (geoUniform D'.model D'.axes y))

theorem MetricCurvePlace.pairs_of_same_locus (G : MetricCurvePlace Q τ A E')
    (he : D.locus = G.locus)
    (h : MetricFiberImage (diagonalSeries P Q) τ (diagonalSeries D.coords G.coords) D.locus)
    (hc : projectivelyClosed (diagonalSeries D.coords G.coords))
    (ht : ∀ x y, geoUniform D.model D.axes x = geoUniform G.model G.axes y → D.test x = G.test y) :
    D.Pairs G := by
  intro z hz
  have hclosed : @IsClosed _ (zariski (diagonalSeries D.coords G.coords)) D.locus :=
    @IsClosed.preimage A A (zariski (diagonalSeries D.coords G.coords)) (zariski D.coords) id
      (diagonalSeries_left (P := D.coords) G.model.nonzero) D.locus D.proper.closed
  obtain ⟨a,ha,c,_,hc⟩ := h.cover hc hclosed hz
  obtain ⟨x,hx⟩ := geoUniform_surjective D.model D.axes a
  obtain ⟨y,hy⟩ := geoUniform_surjective G.model G.axes a
  refine ⟨x,y,?_,?_,ht _ _ (hx.trans hy.symm),c,?_⟩
  · rw [geoPeriodicLift,mem_preimage,hx]; exact ha
  · rw [geoPeriodicLift,mem_preimage,hy,← he]; exact ha
  · rw [hx,hy]
    exact hc

variable {σ : K →+* L} {υ : L →+* ℂ}
    (U : ∀ k, SeriesChart (seriesPower (diagonalSeries P Q) k) σ)
    (hu : υ.comp σ = τ.comp σ) {n : ℕ}
    (C : SeriesChart (seriesPower P n) σ) (C' : SeriesChart (seriesPower Q n) σ)

include U hu in
theorem MetricCurvePlace.product (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (h : D.Pairs D') {B₁ B₂ : ℝ} (h₁ : D.error B₁) (h₂ : D'.error B₂)
    (t : ℝ) (z : Fin (powerRank P n) → K) (z' : Fin (powerRank Q n) → K) (a b : ℝ)
    (hz : (D.gauge C t).size ((τ.comp σ) ∘ z) ≤ Real.exp (-a))
    (hz' : (D'.gauge C' (-t)).size ((τ.comp σ) ∘ z') ≤ Real.exp (-b)) :
    ArchBound υ (diagonalSeries P Q) n (C.section z * C'.section z') (a+b-n*(B₁+B₂)) := by
  let Y := {r : E × E' // r.1 ∈ geoPeriodicLift D.model D.axes D.locus ∧
    r.2 ∈ geoPeriodicLift D'.model D'.axes D'.locus ∧ D.test r.1 = D'.test r.2}
  let p := fun y : Y => D.coords (geoUniform D.model D.axes y.val.1)
  let q := fun y : Y => D'.coords (geoUniform D'.model D'.axes y.val.2)
  let f := fun y : Y => D.test y.val.1
  have hc (w) (hw : w ∈ metricCone (fun x => υ ∘ diagonalSeries P Q x)) :
      ∃ y : Y, ∃ c : ℂ, w = c • diagonalSeries p q y := by
    rw [metricCone_transfer hu U] at hw
    obtain ⟨x,y,hx,hy,he,c,he'⟩ := h w hw
    exact ⟨⟨(x,y),hx,hy,he⟩,c,he'⟩
  have hd := metricCoefSum_homogeneous (C.metricLift_homogeneous τ) ((τ.comp σ) ∘ z)
  have hd' := metricCoefSum_homogeneous (C'.metricLift_homogeneous τ) ((τ.comp σ) ∘ z')
  refine archBound_product (t := t) (f := f) hd hd' ?_ hc ?_ ?_
  · intro x
    have hne := arch_coords_nonzero υ (diagonal_nonzero hp hq)
    obtain ⟨y,c,he⟩ := hc _ (metricCone_mk hne x)
    rw [diagonalSeries,arith_outer_map,diagonalSeries] at he
    obtain ⟨⟨s,hs⟩,⟨r,hr⟩⟩ := metric_outer_components
      (arch_coords_nonzero υ hp x) (arch_coords_nonzero υ hq x) he
    refine ⟨y,s,r,hs,hr,?_,?_⟩
    · rw [C.metricLift_transfer hu z,hs,hd.eval_smul]
    · rw [C'.metricLift_transfer hu z',hr,hd'.eval_smul]
  · exact fun y => D.gauge_point C h₁ hz y.prop.1
  · intro y
    have hle := D'.gauge_point C' h₂ hz' y.prop.2.1
    rw [show f y = D'.test y.val.2 from y.prop.2.2]
    simpa only [q,mul_neg,neg_mul,← sub_eq_add_neg] using! hle

end
end Bogomolov
