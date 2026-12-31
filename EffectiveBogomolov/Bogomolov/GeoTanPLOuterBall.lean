import Bogomolov.GeoTanPLKernel

/-! Sharp outer density estimates for balls centred off the cycle.
Orthogonal projection onto a tangent plane controls the outer radii
even if the centres do not lie in any chosen chart. -/
namespace Bogomolov
open Set Filter Metric MeasureTheory Topology Module
open scoped NNReal ENNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V : Submodule ℝ E} {f : V → E} {Z : Set E} {a : E} {d : ℕ} {k : ℝ≥0}

omit [MeasurableSpace E] [BorelSpace E] in
theorem geo_projection_chart (hf : HasStrictFDerivAt f V.subtypeₗᵢ.toContinuousLinearMap 0)
    (hv : ∀ U ∈ 𝓝 (0:V), ∀ᶠ z in 𝓝 a, z ∈ Z → z ∈ f '' U)
    (hk : 1 < k) :
    ∃ U, IsOpen U ∧ a ∈ U ∧ ∀ x ∈ U ∩ Z, ∀ y ∈ U ∩ Z,
      dist x y ≤ (k:ℝ)^2 * dist (V.orthogonalProjectionOnto x) (V.orthogonalProjectionOnto y) := by
  let p := V.orthogonalProjectionOnto
  have he : p.comp V.subtypeₗᵢ.toContinuousLinearMap =
      (LinearIsometry.id : V →ₗᵢ[ℝ] V).toContinuousLinearMap := by
    ext x
    simp [p]
  have hg := p.hasStrictFDerivAt.comp 0 hf
  rw [he] at hg
  obtain ⟨r,hr,h₁⟩ := geo_chart_metric hf hk
  obtain ⟨s,hs,h₂⟩ := geo_chart_metric hg hk
  obtain ⟨U,hU,hUo,ha⟩ := _root_.mem_nhds_iff.mp
    (hv _ (inter_mem (ball_mem_nhds _ hr) (ball_mem_nhds _ hs)))
  refine ⟨U,hUo,ha,fun x hx y hy => ?_⟩
  obtain ⟨z,hz,rfl⟩ := hU hx.1 hx.2
  obtain ⟨w,hw,rfl⟩ := hU hy.1 hy.2
  rw [sq,mul_assoc]
  exact (h₁ _ hz.1 _ hw.1).1.trans
    (mul_le_mul_of_nonneg_left (h₂ _ hz.2 _ hw.2).2 (by positivity))

theorem geo_projection_ball {s : Set E} (hn : finrank ℝ V = 2*d)
    (hp : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ k * dist (V.orthogonalProjectionOnto x)
      (V.orthogonalProjectionOnto y)) {r : ℝ} (hr : 0 < r) (y : E)
    (hb : s ⊆ ball y r) :
    geoArea E (2*d) s ≤ (k:ℝ≥0∞)^(2*d) * ENNReal.ofReal (planeBall d r) := by
  have h := geoArea_compare (s := s) (f := id) (g := V.orthogonalProjectionOnto) hp (2*d)
  rw [image_id,geoArea_volume hn] at h
  have hs : V.orthogonalProjectionOnto '' s ⊆ ball (V.orthogonalProjectionOnto y) r := by
    rintro _ ⟨z,hz,rfl⟩
    rw [mem_ball,dist_eq_norm,← map_sub]
    exact (V.norm_orthogonalProjectionOnto_apply_le _).trans_lt (by rw [← dist_eq_norm]; exact hb hz)
  refine h.trans (mul_le_mul_right ((measure_mono hs).trans_eq ?_) _)
  rw [geo_volume_ball hn _ hr,planeBall,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow hr.le]


variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P) (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A}
    {K : Set E}

theorem geoCycle_outer_ball (hs : IntegralProper P S)
    (hK : IsCompact K) (hr : ∀ a ∈ K, geoUniform D e a ∈ geoRegular P S)
    {b : ℝ} (hb : 1 < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : E, ∀ r : ℝ, 0 < r → r < δ →
      ((geoCycleMeasure D e S).restrict K).real (ball y r) ≤
        b * planeBall (dimension P S) r := by
  have hk' : ∀ᶠ k : ℝ in 𝓝[>] 1, (k^2)^(2*dimension P S) < b :=
    (show Continuous (fun k : ℝ => (k^2)^(2*dimension P S)) by fun_prop).continuousWithinAt.tendsto.eventually
      (gt_mem_nhds (by simpa))
  obtain ⟨k,hk,hk'⟩ := (eventually_mem_nhdsWithin.and hk').exists
  change 1 < k at hk
  let c : ℝ≥0 := ⟨k,zero_le_one.trans hk.le⟩
  let V := fun a : K => geoPlane D.toKummerPresentation e S (geoUniform D e a)
  let Z := geoPeriodicLift D e S
  have h (a : K) : ∃ U, IsOpen U ∧ a.val ∈ U ∧ ∀ x ∈ U ∩ Z, ∀ y ∈ U ∩ Z,
      dist x y ≤ (c:ℝ)^2 * dist ((V a).orthogonalProjectionOnto x) ((V a).orthogonalProjectionOnto y) := by
    let C := geoRegularChart D hs (hr a a.prop)
    exact geo_projection_chart (C.graph_derivative D e a) (fun _ => C.graph_covers D e rfl) hk
  choose U hU ha hdist using h
  obtain ⟨δ,hδ,hcov⟩ := lebesgue_number_lemma_of_metric hK hU
    (fun a ha' => mem_iUnion.mpr ⟨⟨a,ha'⟩,ha _⟩)
  refine ⟨δ/2,by positivity,fun y r hr' hrδ => ?_⟩
  let W := ball y r ∩ K
  have hp : 0 ≤ planeBall (dimension P S) r := by unfold planeBall; positivity
  rw [Measure.real_def,Measure.restrict_apply measurableSet_ball]
  rcases W.eq_empty_or_nonempty with hW|⟨a,hya,hak⟩
  · change (geoCycleMeasure D e S W).toReal ≤ _
    rw [hW,measure_empty,ENNReal.toReal_zero]
    exact mul_nonneg (by linarith) hp
  obtain ⟨j,hj⟩ := hcov a hak
  have hs' : W ∩ Z ⊆ U j ∩ Z := by
    rintro x ⟨⟨hx,_⟩,hz⟩
    exact ⟨hj ((dist_triangle x y a).trans_lt ((add_lt_add (mem_ball.mp hx)
      (by rw [dist_comm]; exact hya : dist y a < r)).trans (by linarith))),hz⟩
  have hle := geo_projection_ball (V := V j) (k := c^2) (s := W ∩ Z)
    (geoPlane_rank _ _ (hr j j.prop))
    (fun x hx z hz => by simpa using hdist j x (hs' hx) z (hs' hz)) hr' y
    (fun _ hz => hz.1.1)
  rw [geoCycleMeasure,Measure.restrict_apply (measurableSet_ball.inter hK.measurableSet)]
  refine (ENNReal.toReal_mono (by finiteness) hle).trans ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.coe_toReal,ENNReal.toReal_ofReal hp]
  exact mul_le_mul_of_nonneg_right (by rw [NNReal.coe_pow]; exact hk'.le) hp

end
end Bogomolov