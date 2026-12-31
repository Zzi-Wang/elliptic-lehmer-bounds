import Bogomolov.ArithRescale

/-! Canonical arithmetic volume of a curve in a polarized projective
group. Both limits use the original coordinate functions. The proof
uses a quartic lift, whose choice disappears from the construction. -/
namespace Bogomolov
open Filter Set Topology MvPolynomial
noncomputable section

theorem arith_one_sided {a : ℕ → ℝ} {C : ℝ} (ha : ∀ n, 0 ≤ a n)
    (hc : 0 ≤ C) (h : ∀ n, a (n+1) ≤ 4*a n + C) :
    Tendsto (fun n => (1/4:ℝ)^n * a n) atTop
      (𝓝 (limsup (fun n => (1/4:ℝ)^n * a n) atTop)) := by
  let b (n : ℕ) := (1/4:ℝ)^n * (a n+C/3)
  have hm : Antitone b := by
    apply antitone_nat_of_succ_le
    intro n
    unfold b
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [h n]) (by positivity)
  have hb : BddBelow (Set.range b) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact mul_nonneg (by positivity) (add_nonneg (ha n) (by positivity))
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num)).mul_const (C/3)
  have hl : Tendsto (fun n => (1/4:ℝ)^n * a n) atTop (𝓝 (⨅ i, b i)) := by
    have h' := (tendsto_atTop_ciInf hm hb).sub he
    rw [zero_mul,sub_zero] at h'
    exact h'.congr' (Eventually.of_forall fun n => by unfold b;ring)
  rw [hl.limsup_eq]
  exact hl

variable {A I F : Type*} [Field F] {P : A → I → F} {S : Set A}

theorem arith_restrict_continuous (P : A → I → F) (S : Set A) :
    @Continuous S S (subZariski P S) (zariski (fun x : S => P x)) id := by
  let _ := zariski P
  rw [continuous_def]
  intro U hU
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨d,p,hp,hp',he⟩ := hU x hx
  exact ⟨Subtype.val ⁻¹' {a | eval (P a) p ≠ 0},fun y hy => he y hy,
    (basic_open P hp).preimage continuous_subtypeVal,hp'⟩

theorem arith_restrict_integral (hi : @IsIrreducible A (zariski P) S) :
    @IsIrreducible S (zariski (fun x : S => P x)) univ := by
  let _ := zariski P
  have := isIrreducible_iff_irreducibleSpace.mp hi
  have hc := continuous_def.mp (arith_restrict_continuous P S)
  exact ⟨Set.univ_nonempty,fun s t hs ht =>
    PreirreducibleSpace.isPreirreducible_univ s t (hc s hs) (hc t ht)⟩

theorem arith_restrict_hilbert (P : A → I → F) (S : Set A) :
    hilbert (locusIdeal (fun x : S => P x) univ) = hilbert (locusIdeal P S) := by
  have he : equations (fun x : (univ : Set S) => P x.val) =
      equations (fun x : S => P x) := by
    ext p
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨h,fun x => h' ⟨x,mem_univ _⟩⟩
    · rintro ⟨h,h'⟩
      exact ⟨h,fun x => h' x.val⟩
  unfold locusIdeal
  rw [he]

variable [AddCommGroup A] [Fintype I]

def curveGraph (P : A → I → F) (S : Set A) (k : ℕ) :=
  diagonalSeries (fun x : S => P x) (doubledCoords P S k)

variable [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]

def canonicalCurveSlope (P : A → I → F) (S : Set A) :=
  limsup (fun k => (1/4:ℝ)^k * curveSlope (curveGraph P S k)) atTop

def canonicalCurveVolume (P : A → I → F) (S : Set A) :=
  2 * (projectiveDegree P S:ℝ) * canonicalCurveSlope P S


omit [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] in
theorem QuarticLift.projective_graph {m : ℕ} {L : QuarticLift I F m}
    (h : L.represents P) (S : Set A) (k : ℕ) :
    equalProjective (L.graphSeries (fun x : S => P x) k) (curveGraph P S k) := by
  intro x
  obtain ⟨c,hc,he⟩ := L.orbit h x.val k
  refine ⟨c,hc,?_⟩
  funext i
  change P x i.1 * L.step^[k] (P x) i.2 = c * (P x i.1 * P ((2^k:ℕ) • x.val) i.2)
  rw [he,Pi.smul_apply,smul_eq_mul,mul_left_comm]

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem KummerPresentation.graph_degree (H : KummerPresentation P)
    (hs : S.Nonempty) (k : ℕ) :
    dimension (curveGraph P S k) univ = dimension P S ∧
      projectiveDegree (curveGraph P S k) univ =
        ((1+4^k:ℕ):ℤ)^dimension P S * projectiveDegree P S := by
  have : Nonempty S := hs.to_subtype
  obtain ⟨m,L,hL⟩ := H.quartic_lift
  have he := QuarticLift.projective_graph hL S k
  rw [← he.dimension,← he.degree]
  have h := L.graph_degree (P := fun x : S => P x) (fun x => L.valid_of_represents hL x) k
  unfold dimension projectiveDegree at *
  rwa [arith_restrict_hilbert] at h

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem KummerPresentation.graph_integral (H : KummerPresentation P)
    (hi : @IsIrreducible A (zariski P) S) (k : ℕ) :
    @IsIrreducible S (zariski (curveGraph P S k)) univ := by
  obtain ⟨m,L,hL⟩ := H.quartic_lift
  rw [← (QuarticLift.projective_graph hL S k).topology]
  exact L.graph_irreducible (arith_restrict_integral hi) k

theorem KummerPresentation.curve_limit (H : KummerPresentation P)
    (hi : @IsIrreducible A (zariski P) S) (hd : dimension P S = 1) :
    Tendsto (fun k => (1/4:ℝ)^k * curveSlope (curveGraph P S k)) atTop
      (𝓝 (canonicalCurveSlope P S)) := by
  have : Nonempty S := hi.1.to_subtype
  obtain ⟨m,L,hL⟩ := H.quartic_lift
  let R := fun x : S => P x
  have hp (x : S) : L.valid (R x) := L.valid_of_represents hL _
  have hr : @IsIrreducible S (zariski R) univ := arith_restrict_integral hi
  have hd' : dimension R univ = 1 := by
    unfold R dimension
    rw [arith_restrict_hilbert]
    exact hd
  have he (k) : curveSlope (L.graphSeries R k) = curveSlope (curveGraph P S k) :=
    (QuarticLift.projective_graph hL S k).slope (L.graph_ne hp k)
      (L.graph_irreducible hr k) ((L.graph_degree hp k).1.trans hd')
  unfold canonicalCurveSlope
  simp_rw [← he]
  exact arith_one_sided (fun k => curveSlope_nonneg (L.graph_ne hp k)
    (L.graph_irreducible hr k) ((L.graph_degree hp k).1.trans hd'))
    L.cost_nonneg (L.graph_step_slope hp hr hd')

end
end Bogomolov
