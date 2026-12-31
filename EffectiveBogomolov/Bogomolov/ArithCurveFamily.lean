import Bogomolov.ArithCanonicalCurve

/-! Curve limits for arbitrary simultaneous samples in a polarized
group, retaining the full image curve rather than its normalization. -/
namespace Bogomolov
open Filter Set Topology
noncomputable section

variable {X A I J F : Type*} [Field F] {R : X → I → F} {T : X → J → F}

structure CurveSeries (R : X → I → F) : Prop where
  integral : @IsIrreducible X (zariski R) univ
  dim : dimension R univ = 1

theorem series_reindex_le {e : J → I} (he : ∀ x j, T x j = R x (e j)) :
    linearSeries T ≤ linearSeries R := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  change (fun x => T x j) ∈ _
  rw [show (fun x => T x j) = (fun x => R x (e j)) from funext fun x => he x j]
  exact coordinate_section R _

theorem series_reindex_eq (e : J ≃ I) (he : ∀ x j, T x j = R x (e j)) :
    linearSeries T = linearSeries R := by
  refine le_antisymm (series_reindex_le he) (series_reindex_le (e := e.symm) ?_)
  exact fun x i => by rw [he,e.apply_symm_apply]

variable [Fintype I] [Fintype J]

theorem CurveSeries.reindex (h : CurveSeries R) (e : J ≃ I)
    (he : ∀ x j, T x j = R x (e j)) (hr : ∀ x, R x ≠ 0) :
    CurveSeries T ∧ projectiveDegree T univ = projectiveDegree R univ := by
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr h.integral.1
  have hs := series_reindex_eq e he
  have ht := series_irreducible (show linearSeries T ≤ (linearSeries R)^1 by rw [hs,pow_one])
    h.integral
  have hD := arith_degree_of_series (Q := T) hr (show 0 < 1 by decide)
    (Eventually.of_forall fun _ => by rw [hs,one_mul])
  exact ⟨⟨ht,hD.1.trans h.dim⟩,by simpa using hD.2⟩

variable [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]

theorem CurveSeries.volume_reindex (h : CurveSeries R) (e : J ≃ I)
    (he : ∀ x j, T x j = R x (e j)) (hr : ∀ x, R x ≠ 0) :
    curveVolume T = curveVolume R := by
  obtain ⟨ht,hD⟩ := h.reindex e he hr
  have he' (x : X) (i : I) : R x i = T x (e.symm i) := by rw [he,e.apply_symm_apply]
  have hn (x : X) : T x ≠ 0 := by
    intro h'
    exact hr x (funext fun i => by rw [he' x i,h'];rfl)
  have hs := series_reindex_eq e he
  have h₁ := curveSlope_transfer he hn hr ht.integral h.integral ht.dim h.dim hs
  have h₂ := curveSlope_transfer he' hr hn h.integral ht.integral h.dim ht.dim hs.symm
  rw [curveVolume,curveVolume,hD,le_antisymm h₁ h₂]

variable [AddCommGroup A] {P : A → I → F} {u : X → A}

def sampleGraph (P : A → I → F) (u : X → A) (k : ℕ) :=
  diagonalSeries (P ∘ u) (fun x => P ((2^k:ℕ) • u x))

def sampleSlope (P : A → I → F) (u : X → A) :=
  limsup (fun k => (1/4:ℝ)^k * curveSlope (sampleGraph P u k)) atTop

def sampleVolume (P : A → I → F) (u : X → A) :=
  2 * (projectiveDegree (P ∘ u) univ:ℝ) * sampleSlope P u

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] in
theorem QuarticLift.sample_graph {m : ℕ} {L : QuarticLift I F m}
    (h : L.represents P) (u : X → A) (k : ℕ) :
    equalProjective (L.graphSeries (P ∘ u) k) (sampleGraph P u k) := by
  intro x
  obtain ⟨c,hc,he⟩ := L.orbit h (u x) k
  refine ⟨c,hc,?_⟩
  funext i
  change P (u x) i.1 * L.step^[k] (P (u x)) i.2 =
    c * (P (u x) i.1 * P ((2^k:ℕ) • u x) i.2)
  rw [he,Pi.smul_apply,smul_eq_mul,mul_left_comm]

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem KummerPresentation.sample_series (H : KummerPresentation P)
    (hu : CurveSeries (P ∘ u)) (k : ℕ) :
    CurveSeries (sampleGraph P u k) ∧ projectiveDegree (sampleGraph P u k) univ =
      ((1+4^k:ℕ):ℤ)*projectiveDegree (P ∘ u) univ := by
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr hu.integral.1
  obtain ⟨m,L,hL⟩ := H.quartic_lift
  have he := QuarticLift.sample_graph hL u k
  obtain ⟨hd,hD⟩ := L.graph_degree (P := P ∘ u) (fun x => L.valid_of_represents hL (u x)) k
  refine ⟨⟨?_,he.dimension.symm.trans (hd.trans hu.dim)⟩,?_⟩
  · rw [← he.topology]
    exact L.graph_irreducible hu.integral k
  · rw [← he.degree,hD,hu.dim,pow_one]


omit [Fintype I] [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem KummerPresentation.sample_nonzero (H : KummerPresentation P) (u : X → A)
    (k : ℕ) (x : X) : sampleGraph P u k x ≠ 0 :=
  outerVector_ne (H.nonzero _) (H.nonzero _)

theorem KummerPresentation.sample_limit (H : KummerPresentation P)
    (hu : CurveSeries (P ∘ u)) :
    Tendsto (fun k => (1/4:ℝ)^k * curveSlope (sampleGraph P u k)) atTop
      (𝓝 (sampleSlope P u)) := by
  have : Nonempty X := Set.nonempty_iff_univ_nonempty.mpr hu.integral.1
  obtain ⟨m,L,hL⟩ := H.quartic_lift
  have hp (x : X) : L.valid ((P ∘ u) x) := L.valid_of_represents hL _
  have he (k) : curveSlope (L.graphSeries (P ∘ u) k) = curveSlope (sampleGraph P u k) :=
    (QuarticLift.sample_graph hL u k).slope (L.graph_ne hp k)
      (L.graph_irreducible hu.integral k) ((L.graph_degree hp k).1.trans hu.dim)
  unfold sampleSlope
  simp_rw [← he]
  exact arith_one_sided (fun k => curveSlope_nonneg (L.graph_ne hp k)
    (L.graph_irreducible hu.integral k) ((L.graph_degree hp k).1.trans hu.dim))
    L.cost_nonneg (L.graph_step_slope hp hu.integral hu.dim)

theorem KummerPresentation.sample_nonneg (H : KummerPresentation P)
    (hu : CurveSeries (P ∘ u)) : 0 ≤ sampleSlope P u :=
  ge_of_tendsto' (H.sample_limit hu) (fun k => mul_nonneg (by positivity)
    (curveSlope_nonneg (H.sample_nonzero u k) (H.sample_series hu k).1.integral
      (H.sample_series hu k).1.dim))

theorem KummerPresentation.sample_volume_limit (H : KummerPresentation P)
    (hu : CurveSeries (P ∘ u)) :
    Tendsto (fun k => (1/16:ℝ)^k * curveVolume (sampleGraph P u k)) atTop
      (𝓝 (sampleVolume P u)) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num)).add_const 1
  rw [zero_add] at ht
  have h := (ht.mul (H.sample_limit hu)).const_mul (2 * (projectiveDegree (P ∘ u) univ:ℝ))
  rw [one_mul] at h
  apply h.congr'
  filter_upwards with k
  rw [curveVolume,(H.sample_series hu k).2]
  push_cast
  have he : (1/16:ℝ)^k = ((1/4:ℝ)^k)^2 := by rw [← pow_mul,mul_comm,pow_mul];norm_num
  have h₁ : (1/4:ℝ)^k * 4^k = 1 := by rw [← mul_pow];norm_num
  rw [he]
  linear_combination -2 * (projectiveDegree (P ∘ u) univ:ℝ) * (1/4:ℝ)^k *
    curveSlope (sampleGraph P u k) * h₁

end
end Bogomolov
