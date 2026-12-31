import Bogomolov.MetricGeometric
import Bogomolov.MetricTorusWeight
import Bogomolov.GeoTanCompact

/-! The Archimedean fibers of an algebraic presentation and their
continuous metric changes. Compactness bounds a change uniformly on the
whole projective fiber, so one constant suffices for all points. -/

open NumberField Topology
namespace Bogomolov
noncomputable section
variable {I A F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [Fintype I] [AddCommGroup A] {P : A → I → F} {K : IntermediateField ℚ F}
    {m : ℕ} (D : ProjectiveMetricModel P K m) (H : PolarizedModel P)

def archFiberEmbedding (v : InfinitePlace K) : F →+* ℂ :=
  (field_extension_into v.embedding).choose

omit [IsAlgClosed F] in
theorem archFiberEmbedding_over (v : InfinitePlace K) :
    (archFiberEmbedding v).comp K.val.toRingHom = v.embedding :=
  (field_extension_into v.embedding).choose_spec

def archFiberModel (H : PolarizedModel P) (v : InfinitePlace K) :=
  (geoExtension (archFiberEmbedding v)).polarized H

def ProjectiveMetricModel.archHomeomorph (v : InfinitePlace K) :
    let _ := geoTopology (archFiberModel H v).toKummerPresentation
    ((geoExtension (archFiberEmbedding v)).points H.toKummerPresentation) ≃ₜ
      D.variety v.embedding :=
  (geoExtension (archFiberEmbedding v)).metricHomeomorph D H v.embedding
    (archFiberEmbedding_over v)

theorem ProjectiveMetricModel.archHomeomorph_apply (v : InfinitePlace K)
    (x : (geoExtension (archFiberEmbedding v)).points H.toKummerPresentation) :
    (D.archHomeomorph H v x).val = geoClass (archFiberModel H v).toKummerPresentation x :=
  rfl

theorem ProjectiveMetricModel.arch_doubling (v : InfinitePlace K) :
    (D.lift.map v.embedding).represents
      ((geoExtension (archFiberEmbedding v)).coords H.toKummerPresentation) :=
  (geoExtension (archFiberEmbedding v)).model_doubling H.toKummerPresentation D
    v.embedding (archFiberEmbedding_over v)

include H in
theorem ProjectiveMetricModel.arch_compact (σ : K →+* ℂ) :
    IsCompact (D.variety σ) := by
  obtain ⟨τ,hτ⟩ := field_extension_into σ
  let G := geoExtension τ
  let _ := geoTopology (G.kummer H.toKummerPresentation)
  have : CompactSpace (G.points H.toKummerPresentation) := geo_compact (G.polarized H)
  rw [isCompact_iff_compactSpace]
  exact (G.metricHomeomorph D H σ hτ).compactSpace

omit [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] in
theorem ProjectiveMetricModel.archPoint_mem (v : InfinitePlace K)
    {x : I → K} (hx : x ∈ D.cone (RingHom.id K)) :
    metricArchPoint v hx.1 ∈ D.variety v.embedding := by
  rw [metricArchPoint,D.mk_mem]
  exact (D.map_iff (RingHom.id K) v.embedding x).mpr hx

variable {D} [NumberField K] (W : ArchMetricWeight D)

include H in
theorem ArchMetricWeight.bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : InfinitePlace K, ∀ p ∈ D.variety v.embedding, |W.weight v p| ≤ C := by
  choose b hb using fun v : InfinitePlace K =>
    (D.arch_compact H v.embedding).exists_bound_of_continuousOn (W.continuous v)
  obtain ⟨v,hv⟩ := Finite.exists_max b
  refine ⟨max 0 (b v),le_max_left _ _,fun w p hp => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hb w p hp).trans ((hv w).trans (le_max_right _ _))

include H in
theorem ArchMetricWeight.square_uniform :
    ∃ C : ℝ, ∀ v : InfinitePlace K, ∀ p ∈ D.variety v.embedding, ∀ q ∈ D.variety v.embedding,
      |-Real.log (W.unitNorm v p q 1)| ≤ C := by
  obtain ⟨C,_,hC⟩ := W.bounded H
  refine ⟨C^2,fun v p hp q hq => ?_⟩
  rw [W.unit_log]
  exact W.square_bounded v (hC v) hp hq

include H in
theorem ArchMetricWeight.uniform_point_change :
    ∃ C : ℝ, ∀ x : I → K, ∀ hx : x ∈ D.cone (RingHom.id K),
      |D.lift.twistedHeight W.weight hx.1 - D.lift.globalHeight x| ≤ C := by
  obtain ⟨C,_,hC⟩ := W.bounded H
  exact ⟨C,fun _ hx => D.lift.twist_bound W.weight hx.1 fun v =>
    hC v _ (D.archPoint_mem v hx)⟩

end
end Bogomolov
