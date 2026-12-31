import Bogomolov.MetricComplexFiber
import Bogomolov.GeoTanUniformization

/-! The archimedean weights on the actual abelian group. The covering
map and its period subgroup are obtained from the group itself. Every
continuous periodic test descends to the corresponding projective fiber
of the fixed number-field model. -/

open NumberField Topology
namespace Bogomolov
noncomputable section
variable {I A F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → F}
    {K : IntermediateField ℚ F} {m : ℕ} (D : ProjectiveMetricModel P K m)
    (H : PolarizedModel P) (v : InfinitePlace K)

abbrev archTangent (H : PolarizedModel P) (v : InfinitePlace K) :=
  ↥(geoLie (archFiberModel H v).toKummerPresentation)

def archPeriods := (geoExp (archFiberModel H v)).ker

def ProjectiveMetricModel.cover : archTangent H v → D.variety v.embedding :=
  fun x => D.archHomeomorph H v (geoExp (archFiberModel H v) x)

theorem ProjectiveMetricModel.cover_quotient : IsQuotientMap (D.cover H v) := by
  let U := archFiberModel H v
  let _ := geoTopology U.toKummerPresentation
  have h : IsQuotientMap (geoExp U) :=
    (geoExp_open U).isQuotientMap (geoExp_continuous U) (geoExp_surjective U)
  exact (D.archHomeomorph H v).isQuotientMap.comp h

theorem ProjectiveMetricModel.cover_eq {x y : archTangent H v} :
    D.cover H v x = D.cover H v y ↔ x-y ∈ archPeriods H v := by
  let _ := geoTopology (archFiberModel H v).toKummerPresentation
  unfold cover archPeriods
  rw [(D.archHomeomorph H v).injective.eq_iff,AddMonoidHom.mem_ker,map_sub,sub_eq_zero]

def ProjectiveMetricModel.descendWeight (f : archTangent H v → ℝ)
    (p : Projectivization ℂ (I → ℂ)) : ℝ := by
  classical
  exact if hp : p ∈ D.variety v.embedding then
    f ((D.cover_quotient H v).surjective (⟨p,hp⟩ : D.variety v.embedding)).choose else 0

theorem ProjectiveMetricModel.descendWeight_cover (f : archTangent H v → ℝ)
    (hp : ∀ u ∈ archPeriods H v, ∀ x, f (u+x) = f x) (x : archTangent H v) :
    D.descendWeight H v f (D.cover H v x) = f x := by
  let h := (D.cover_quotient H v).surjective (D.cover H v x)
  have e := (D.cover_eq H v).mp h.choose_spec
  rw [descendWeight,dite_eq_left (D.cover H v x).property]
  exact (congrArg f (sub_add_cancel h.choose x)).symm.trans (hp _ e x)

theorem ProjectiveMetricModel.descendWeight_continuous (f : archTangent H v → ℝ)
    (hc : Continuous f) (hp : ∀ u ∈ archPeriods H v, ∀ x, f (u+x) = f x) :
    ContinuousOn (D.descendWeight H v f) (D.variety v.embedding) := by
  rw [continuousOn_iff_continuous_domRestrict,(D.cover_quotient H v).continuous_iff]
  exact hc.congr fun x => (D.descendWeight_cover H v f hp x).symm

def ProjectiveMetricModel.periodicWeight (f : ∀ v : InfinitePlace K, archTangent H v → ℝ)
    (hc : ∀ v, Continuous (f v))
    (hp : ∀ v, ∀ u ∈ archPeriods H v, ∀ x, f v (u+x) = f v x) :
    ArchMetricWeight D where
  weight w := D.descendWeight H w (f w)
  continuous w := D.descendWeight_continuous H w (f w) (hc w) (hp w)

theorem ProjectiveMetricModel.periodic_unit (f : ∀ v : InfinitePlace K, archTangent H v → ℝ)
    (hc : ∀ v, Continuous (f v))
    (hp : ∀ v, ∀ u ∈ archPeriods H v, ∀ x, f v (u+x) = f v x)
    (x y : archTangent H v) :
    -Real.log ((D.periodicWeight H f hc hp).unitNorm v (D.cover H v x) (D.cover H v y) 1) =
      f v x * f v y := by
  rw [ArchMetricWeight.unit_log,ArchMetricWeight.square]
  exact congrArg₂ (· * ·) (D.descendWeight_cover H v _ (hp v) x)
    (D.descendWeight_cover H v _ (hp v) y)

end
end Bogomolov
