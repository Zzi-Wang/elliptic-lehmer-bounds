import Bogomolov.MetricJointLevi
import Bogomolov.MetricVariationBound

/-! A second projective presentation of the same complex abelian group.
The map of universal covers is complex linear. Real orthonormal
coordinates in the two metrics are allowed to differ. -/

open Set Filter Topology Module MeasureTheory MvPolynomial
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {I J U Y E : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype U] [DecidableEq U] [AddCommGroup Y] {R : Y → J → ℂ} {P : Y → I → ℂ}
    (G : PolarizedModel R)

structure MetricPresentation (I : Type*) [Fintype I] [DecidableEq I] (Z : Type*) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] where
  coords : Y → I → ℂ
  model : PolarizedModel coords
  regular : ∃ d, RegularSeries R coords d
  rows : MetricRows R coords
  n : ℕ
  lift : QuarticLift I ℂ n
  represents : lift.represents coords
  axes : geoLie model.toKummerPresentation ≃ₗ[ℝ] Z
  inner : ∀ x y, ⟪axes x,axes y⟫ = canonicalLevi model lift x y
  linear : geoLie G.toKummerPresentation ≃ₗ[ℂ] geoLie model.toKummerPresentation
  exp : ∀ x, geoExp model (linear x) = geoExp G x

variable {G} {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (D : MetricPresentation G I Z)

include D in
theorem MetricPresentation.topology : zariski D.coords = zariski R := by
  obtain ⟨d,h⟩ := D.regular
  exact D.rows.topology D.model.nonzero h

include D in
theorem MetricPresentation.proper {S : Set Y} (hs : IntegralProper R S) : IntegralProper D.coords S :=
  ⟨by rw [D.topology]; exact hs.closed,by rw [D.topology]; exact hs.integral,hs.proper⟩

include D in
theorem MetricPresentation.dimension_eq {S : Set Y} (hi : @IsIrreducible Y (zariski R) S) :
    dimension D.coords S = dimension R S := by
  obtain ⟨_,h⟩ := D.regular
  exact D.rows.dimension_eq G.nonzero D.model.nonzero h hi

theorem MetricPresentation.hermitian : GeoHermitian D.model.toKummerPresentation D.axes := by
  intro x
  rw [← canonicalRotation_apply D.model D.lift D.axes D.inner,LinearIsometryEquiv.norm_map]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : geoLie G.toKummerPresentation ≃ₗ[ℝ] E)

def MetricPresentation.change : E ≃L[ℝ] Z :=
  (e.symm.trans ((D.linear.restrictScalars ℝ).trans D.axes)).toContinuousLinearEquiv

theorem MetricPresentation.change_apply (x : E) :
    D.change e x = D.axes (D.linear (e.symm x)) := rfl

theorem MetricPresentation.uniform (x : E) :
    geoUniform D.model D.axes (D.change e x) = geoUniform G e x := by
  rw [D.change_apply,geoUniform_apply,D.axes.symm_apply_apply,D.exp,geoUniform_apply]

theorem MetricPresentation.change_period (x : E) :
    D.change e x ∈ geoPeriods D.model D.axes ↔ x ∈ geoPeriods G e := by
  rw [geoPeriods,geoPeriods,AddMonoidHom.mem_ker,AddMonoidHom.mem_ker,D.uniform]

theorem MetricPresentation.change_rotation (x : E) :
    D.change e (geoImag G.toKummerPresentation e x) =
      geoImag D.model.toKummerPresentation D.axes (D.change e x) := by
  rw [D.change_apply,D.change_apply,geoImag_apply,geoImag_apply,e.symm_apply_apply,
    D.axes.symm_apply_apply,map_smul D.linear]

theorem MetricPresentation.pull_periodic {f : E → ℝ}
    (h : ∀ g ∈ geoPeriods G e, ∀ x, f (g+x) = f x) :
    ∀ g ∈ geoPeriods D.model D.axes, ∀ y,
      (f ∘ (D.change e).symm) (g+y) = (f ∘ (D.change e).symm) y := by
  intro g hg y
  rw [Function.comp_apply,Function.comp_apply,map_add]
  exact h _ ((D.change_period e _).mp (by rw [(D.change e).apply_symm_apply]; exact hg)) _

variable {X F : Type*} [Field F] {τ : F →+* ℂ} {P₀ : X → I → F}
    {S : Set Y} (hs : IntegralProper R S) (hd : dimension R S = 1)
    {f : X → Y} (hS : S = @closure _ (zariski R) (range f))
    (hi : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ D.coords (f x) = c • (τ ∘ P₀ x))
    {T : E → ℝ} (hT : ContDiff ℝ 2 T) (hp : ∀ g ∈ geoPeriods G e, ∀ x, T (g+x) = T x)

include hS hi in
theorem MetricPresentation.fiber : MetricFiberImage P₀ τ D.coords S :=
  metricFiberImage_closure f hi D.model.nonzero (by rw [D.topology,hS])

variable [FiniteDimensional ℝ Z]

def MetricPresentation.place (hs : IntegralProper R S) (hd : dimension R S = 1)
    (hS : S = @closure _ (zariski R) (range f))
    (hi : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ D.coords (f x) = c • (τ ∘ P₀ x))
    (hT : ContDiff ℝ 2 T) (hp : ∀ g ∈ geoPeriods G e, ∀ x, T (g+x) = T x) :
    MetricCurvePlace P₀ τ Y Z where
  coords := D.coords
  model := D.model
  locus := S
  image := D.fiber hS hi
  proper := D.proper hs
  dim := (D.dimension_eq hs.integral).trans hd
  m := D.n
  lift := D.lift
  represents := D.represents
  axes := D.axes
  inner := D.inner
  test := T ∘ (D.change e).symm
  smooth := hT.comp (D.change e).symm.contDiff
  periodic := D.pull_periodic e hp

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (D' : MetricPresentation G U W) {Q₀ : X → U → F}
    (hi' : ∀ x, ∃ c : ℂ, c ≠ 0 ∧ D'.coords (f x) = c • (τ ∘ Q₀ x))

theorem MetricPresentation.paired :
    (D.place e hs hd hS hi hT hp).Pairs (D'.place e hs hd hS hi' hT hp) := by
  obtain ⟨m,hr⟩ := D.regular
  have hr' := (D'.rows.regular D'.model.nonzero).trans hr
  have hc := metricSeries_closed hr' D'.model.closed D.model.nonzero
  have he : zariski (diagonalSeries D.coords D'.coords) = zariski R :=
    (metricSeries_topology hr' D.model.nonzero).trans D'.topology
  have hy (x) : ∃ c : ℂ, c ≠ 0 ∧ diagonalSeries D.coords D'.coords (f x) =
      c • (τ ∘ diagonalSeries P₀ Q₀ x) := by
    obtain ⟨a,ha,ha'⟩ := hi x
    obtain ⟨b,hb,hb'⟩ := hi' x
    refine ⟨a*b,mul_ne_zero ha hb,?_⟩
    rw [diagonalSeries,diagonalSeries,ha',hb',arith_outer_scale,arith_outer_map]
  apply MetricCurvePlace.pairs_of_same_locus (D.place e hs hd hS hi hT hp)
    (D'.place e hs hd hS hi' hT hp) rfl
    (metricFiberImage_closure (R := diagonalSeries D.coords D'.coords) (S := S) f hy (diagonal_nonzero D.model.nonzero D'.model.nonzero)
      (by rw [he,hS])) hc
  intro x y hx
  obtain ⟨z,rfl⟩ := (D.change e).surjective x
  obtain ⟨w,rfl⟩ := (D'.change e).surjective y
  change geoUniform D.model D.axes (D.change e z) =
    geoUniform D'.model D'.axes (D'.change e w) at hx
  rw [D.uniform,D'.uniform] at hx
  have hk : z-w ∈ geoPeriods G e := by rw [geoPeriods,AddMonoidHom.mem_ker,map_sub,hx,sub_self]
  change T ((D.change e).symm (D.change e z)) = T ((D'.change e).symm (D'.change e w))
  rw [(D.change e).symm_apply_apply,(D'.change e).symm_apply_apply]
  simpa only [sub_add_cancel] using hp _ hk w

end
end Bogomolov
