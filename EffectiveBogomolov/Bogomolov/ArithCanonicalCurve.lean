import Bogomolov.ArithGraphLimit

/-! Fundamental inequality for the canonical arithmetic curve volume,
with the minimum of the actual canonical point height. -/
namespace Bogomolov
open Set Filter Topology
noncomputable section

theorem arith_dense_transfer {X : Type*} {τ σ : TopologicalSpace X}
    (h : @Continuous X X τ σ id) {S T : Set X} (hd : @Dense X τ S) (hst : S ⊆ T) :
    @Dense X σ T := by
  apply (@dense_iff_inter_open X σ T).mpr
  intro U hU hne
  obtain ⟨x,hx,hx'⟩ := (@dense_iff_inter_open X τ S).mp hd U (continuous_def.mp h U hU) hne
  exact ⟨x,hx,hst hx'⟩

variable {A I F : Type*} [Field F] [AddCommGroup A] [Fintype I]
    {P : A → I → F} {S : Set A} [IsAlgClosed F]

theorem KummerPresentation.curveGraph_continuous (H : KummerPresentation P)
    (S : Set A) (k : ℕ) :
    @Continuous S S (subZariski P S) (zariski (curveGraph P S k)) id := by
  obtain ⟨m,L,hL⟩ := H.quartic_lift
  rw [← (QuarticLift.projective_graph hL S k).topology]
  rw [continuous_def]
  intro U hU
  exact continuous_def.mp (arith_restrict_continuous P S) U
    (continuous_def.mp (series_continuous (L.graph_le (fun x : S => P x) k)) U hU)

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

omit [IsAlgClosed F] in
theorem KummerPresentation.curveGraph_height (H : KummerPresentation P) (S : Set A)
    (k : ℕ) (x : S) :
    absHeight (curveGraph P S k x) =
      absHeight (P x) + absHeight (P ((2^k:ℕ) • x.val)) :=
  outer_height (H.nonzero _) (H.nonzero _)

omit [Fintype I] [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem KummerPresentation.curveGraph_nonzero (H : KummerPresentation P) (S : Set A)
    (k : ℕ) (x : S) : curveGraph P S k x ≠ 0 :=
  outerVector_ne (H.nonzero _) (H.nonzero _)

theorem KummerPresentation.graph_threshold (H : KummerPresentation P)
    (hi : @IsIrreducible A (zariski P) S) (hd : dimension P S = 1) {t : ℝ}
    (ht : t ∈ thresholds P 1 S) :
    ∃ C : ℝ, ∀ k, (1/4:ℝ)^k * curveSlope (curveGraph P S k) ≤ t + (1/4:ℝ)^k*C := by
  obtain ⟨B,hB⟩ := H.approx
  let U := (B+|absHeight (P 0)|)/3
  refine ⟨t+2*U,fun k => ?_⟩
  rw [mul_comm,← le_div_iff₀ (by positivity : 0 < (1/4:ℝ)^k)]
  apply curveSlope_bound (H.curveGraph_nonzero S k) (H.graph_integral hi k)
    ((H.graph_degree hi.1 k).1.trans hd)
  apply arith_dense_transfer (H.curveGraph_continuous S k) (S := {x : S | canonical P 1 x ≤ t}) ht
  intro x hx
  change canonical P 1 x.val ≤ t at hx
  change absHeight (curveGraph P S k x) ≤ _
  rw [canonical,Nat.cast_one,div_one] at hx
  rw [H.curveGraph_height,le_div_iff₀ (by positivity : 0 < (1/4:ℝ)^k)]
  have h₁ := (abs_le.mp (tate_error hB x.val k)).2
  have h₂ := (abs_le.mp (tate_error hB x.val 0)).2
  simp only [iterateHeight,pow_zero,one_smul,one_mul,mul_one] at h₁ h₂
  have h₃ : absHeight (P x.val) ≤ t+U := by unfold U;linarith
  unfold U
  unfold U at h₃
  linarith [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ (1/4:ℝ)^k by positivity)]

theorem PolarizedModel.curve_fundamental (H : PolarizedModel P)
    (hS : IntegralProper P S) (hd : dimension P S = 1) :
    0 ≤ canonicalCurveSlope P S ∧ canonicalCurveSlope P S ≤ minimumHeight P 1 S := by
  have h := H.curve_limit hS.integral hd
  constructor
  · exact ge_of_tendsto' h fun k => mul_nonneg (by positivity)
      (curveSlope_nonneg (H.curveGraph_nonzero S k) (H.graph_integral hS.integral k)
        ((H.graph_degree hS.integral.1 k).1.trans hd))
  · apply le_csInf (thresholds_nonempty H 1 hS)
    intro t ht
    obtain ⟨C,hC⟩ := H.graph_threshold hS.integral hd ht
    have he : Tendsto (fun k : ℕ => t+(1/4:ℝ)^k*C) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).add ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num)).mul_const C)
    exact le_of_tendsto_of_tendsto' h he hC

theorem PolarizedModel.curve_volume_bound (H : PolarizedModel P)
    (hS : IntegralProper P S) (hd : dimension P S = 1) :
    0 ≤ canonicalCurveVolume P S ∧
      canonicalCurveVolume P S ≤ 2 * (projectiveDegree P S:ℝ) * minimumHeight P 1 S := by
  obtain ⟨hn,h⟩ := H.curve_fundamental hS hd
  have := projectiveDegree_pos P H.nonzero hS.integral.1
  rw [canonicalCurveVolume]
  exact ⟨by positivity,mul_le_mul_of_nonneg_left h (by positivity)⟩

end
end Bogomolov
