import Bogomolov.GeoTanGraph

/-! Projection onto a family of subspaces with closed graph. A
compact search ball gives measurable projection without choosing
frames or assuming continuity across rank jumps. -/
namespace Bogomolov
open Set Module MeasureTheory Metric
open scoped RealInnerProductSpace
noncomputable section
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] {V : X → Submodule ℝ E}

theorem geo_projection_distance (hv : IsClosed {z : X × E | z.2 ∈ V z.1}) (u : E)
    (a : ℝ) : IsClosed {x | dist u ((V x).starProjection u) ≤ a} := by
  let _ := FiniteDimensional.proper_real E
  let B := closedBall (0 : E) ‖u‖
  have _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let C := {z : X × B | z.2.val ∈ V z.1 ∧ dist u z.2.val ≤ a}
  have hC : IsClosed C :=
    (hv.preimage (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).inter
      (isClosed_le (continuous_const.dist (continuous_subtypeVal.comp continuous_snd))
        continuous_const)
  have he : {x | dist u ((V x).starProjection u) ≤ a} = Prod.fst '' C := by
    ext x
    constructor
    · intro h
      have hb : (V x).starProjection u ∈ B := by
        rw [show B = closedBall (0 : E) ‖u‖ from rfl,mem_closedBall,dist_zero_right]
        exact (V x).norm_starProjection_apply_le u
      exact ⟨(x,⟨_,hb⟩),⟨(V x).starProjection_apply_mem _,h⟩,rfl⟩
    · rintro ⟨⟨x,v⟩,⟨hv,ha⟩,rfl⟩
      change dist u ((V x).starProjection u) ≤ a
      rw [Submodule.dist_starProjection_eq_infDist]
      exact (infDist_le_dist_of_mem hv).trans ha
  rw [he]
  exact isClosedMap_fst_of_compactSpace C hC

theorem geo_projection_inner (W : Submodule ℝ E) (u : E) :
    ⟪u,W.starProjection u⟫ = ‖W.starProjection u‖^2 := by
  rw [real_inner_comm]
  exact W.re_inner_starProjection_eq_normSq u

variable [MeasurableSpace X] [OpensMeasurableSpace X]

theorem geo_projection_measurable_sq (hv : IsClosed {z : X × E | z.2 ∈ V z.1}) (u : E) :
    Measurable (fun x => ⟪u,(V x).starProjection u⟫) := by
  have hm : Measurable (fun x => dist u ((V x).starProjection u)) :=
    measurable_of_Iic fun a => (geo_projection_distance hv u a).measurableSet
  have he : (fun x => ⟪u,(V x).starProjection u⟫) =
      (fun x => ‖u‖^2 - dist u ((V x).starProjection u)^2) := by
    funext x
    have hp := Submodule.norm_sq_eq_add_norm_sq_starProjection u (V x)
    rw [Submodule.starProjection_orthogonal_val] at hp
    rw [geo_projection_inner,dist_eq_norm,hp,add_sub_cancel_right]
  rw [he]
  exact measurable_const.sub (hm.pow_const (2:ℕ))

theorem geo_projection_measurable_inner (hv : IsClosed {z : X × E | z.2 ∈ V z.1})
    (u v : E) : Measurable (fun x => ⟪v,(V x).starProjection u⟫) := by
  let q := fun (w : E) (x : X) => ⟪w,(V x).starProjection w⟫
  have he : (fun x => ⟪v,(V x).starProjection u⟫) =
      (fun x => (q (u+v) x - q u x - q v x) / 2) := by
    funext x
    unfold q
    rw [map_add,inner_add_left,inner_add_right,inner_add_right,
      ← Submodule.inner_starProjection_left_eq_right (V x) u v,
      real_inner_comm v ((V x).starProjection u)]
    ring
  rw [he]
  have hm := geo_projection_measurable_sq hv
  exact (((hm (u+v)).sub (hm u)).sub (hm v)).div_const _

variable [MeasurableSpace E] [BorelSpace E]

theorem geo_projection_measurable (hv : IsClosed {z : X × E | z.2 ∈ V z.1}) (u : E) :
    Measurable (fun x => (V x).starProjection u) := by
  let b := stdOrthonormalBasis ℝ E
  have he : (fun x => (V x).starProjection u) =
      fun x => ∑ i, ⟪b i,(V x).starProjection u⟫ • b i := by
    funext x
    simpa only [OrthonormalBasis.repr_apply_apply] using (b.sum_repr ((V x).starProjection u)).symm
  rw [he]
  exact Finset.measurable_fun_sum _ fun i _ =>
    (geo_projection_measurable_inner hv u (b i)).smul measurable_const

theorem geo_projection_integrable (hv : IsClosed {z : X × E | z.2 ∈ V z.1})
    (μ : Measure X) [IsFiniteMeasure μ] (u : E) :
    Integrable (fun x => (V x).starProjection u) μ :=
  Integrable.of_bound (geo_projection_measurable hv u).aestronglyMeasurable ‖u‖
    (ae_of_all _ fun x => (V x).norm_starProjection_apply_le _)

end
end Bogomolov