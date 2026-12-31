import Bogomolov.ArithSegreHilbert
import Bogomolov.AdditionGeometry

/-! The normalized canonical Hilbert mean is exactly additive on the
Segre square. This does not require existence of either iterated limit. -/
open Module Set Filter Topology
namespace Bogomolov
noncomputable section

theorem arith_limsup_double {u v e : ℕ → ℝ} {E : ℝ}
    (hu : IsBoundedUnder (· ≤ ·) atTop u) (hn : ∀ᶠ n in atTop, 0 ≤ u n)
    (he : Tendsto e atTop (𝓝 E))
    (hs : ∀ᶠ n in atTop, 2 * u n ≤ v n ∧ v n ≤ 2 * u n + e n) :
    2 * limsup u atTop ≤ limsup v atTop ∧ limsup v atTop ≤ 2 * limsup u atTop + E := by
  have hlu := isCoboundedUnder_le_of_eventually_le _ hn
  have hv : IsBoundedUnder (· ≤ ·) atTop v := by
    obtain ⟨M,hM⟩ := hu
    change ∀ᶠ i in atTop, u i ≤ M at hM
    refine ⟨2*M+(E+1),?_⟩
    change ∀ᶠ i in atTop, v i ≤ 2*M+(E+1)
    filter_upwards [hM,he.eventually_le_const (by linarith : E < E+1),hs] with n h1 h2 h3
    linarith [h3.2]
  have hnv : ∀ᶠ n in atTop, 0 ≤ v n := by
    filter_upwards [hn,hs] with n h1 h2
    linarith [h2.1]
  have hlv := isCoboundedUnder_le_of_eventually_le _ hnv
  constructor
  · rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    apply (limsup_le_iff hlu hu).mpr
    intro y hy
    have h : limsup v atTop < 2*y := by linarith
    filter_upwards [eventually_lt_of_limsup_lt h hv,hs] with n h1 h2
    linarith [h2.1]
  · apply le_of_forall_pos_le_add
    intro ε hε
    refine limsup_le_of_le hlv ?_
    have h : limsup u atTop < limsup u atTop + ε/4 := by linarith
    filter_upwards [hs,eventually_lt_of_limsup_lt h hu,
      he.eventually_le_const (by linarith : E < E+ε/2)] with n h0 h1 h2
    linarith [h0.2]

variable {X Y I K F A : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    [Fintype I] [Fintype K]

theorem hilbertMean_surjective (v : X → I → F) {u : Y → X} (hu : Function.Surjective u)
    (n : ℕ) : hilbertMean (v ∘ u) n = hilbertMean v n := by
  have h : evaluationSpace (v ∘ u) n = evaluationSpace v n := by
    unfold evaluationSpace
    rw [show (fun y => veronese n ((v ∘ u) y)) = (fun x => veronese n (v x)) ∘ u from rfl,
      hu.range_comp]
  rw [hilbertMean,hilbertMean,h]

variable [AddCommGroup A] {P : A → I → F} {S : Set A}

theorem square_arithmetic_bounds (hp : ∀ x, P x ≠ 0) (hs : S.Nonempty)
    (k : ℕ) {n : ℕ} (hn : 0 < n) :
    2 * arithmeticMeanSeq P S k n ≤ arithmeticMeanSeq (segreSquare P) (S ×ˢ S) k n ∧
      arithmeticMeanSeq (segreSquare P) (S ×ˢ S) k n ≤
        2 * arithmeticMeanSeq P S k n + (1/4:ℝ)^k * Real.log (Fintype.card (I × I)) := by
  have : Nonempty S := hs.to_subtype
  let v := doubledCoords P S k
  have hv (x : S) : v x ≠ 0 := hp _
  have h : doubledCoords (segreSquare P) (S ×ˢ S) k =
      outerFamily v v ∘ Equiv.Set.prod S S := by
    funext x i
    rfl
  obtain ⟨h₁,h₂⟩ := hilbertMean_outer hv hv hn
  unfold arithmeticMeanSeq
  rw [h,hilbertMean_surjective _ (Equiv.Set.prod S S).surjective]
  change 2 * ((1/4:ℝ)^k * hilbertMean v n) ≤ _ ∧
    _ ≤ 2 * ((1/4:ℝ)^k * hilbertMean v n) + _
  rw [mul_left_comm,← mul_add]
  rw [← two_mul] at h₁ h₂
  exact ⟨mul_le_mul_of_nonneg_left h₁ (by positivity),mul_le_mul_of_nonneg_left h₂ (by positivity)⟩

theorem arithmeticMeanSeq_nonneg (P : A → I → F) (S : Set A) (k n : ℕ) :
    0 ≤ arithmeticMeanSeq P S k n :=
  mul_nonneg (by positivity) (hilbertMean_nonneg _ _)

variable [IsAlgClosed F]

theorem PolarizedModel.iterated_bounds (H : PolarizedModel P) (hS : IntegralProper P S) :
    (∀ k : ℕ, IsBoundedUnder (· ≤ ·) atTop (arithmeticMeanSeq P S k)) ∧
    (∀ k : ℕ, 0 ≤ limsup (arithmeticMeanSeq P S k) atTop) ∧
    IsBoundedUnder (· ≤ ·) atTop (fun k => limsup (arithmeticMeanSeq P S k) atTop) := by
  obtain ⟨C,hC⟩ := H.hilbert_bound hS
  obtain ⟨t,ht⟩ := thresholds_nonempty H 1 hS
  have hlo (k : ℕ) := Eventually.of_forall (f := atTop) (arithmeticMeanSeq_nonneg P S k)
  have hhi (k : ℕ) : ∀ᶠ n in atTop, arithmeticMeanSeq P S k n ≤ t + (1/4:ℝ)^k*C :=
    (eventually_gt_atTop 0).mono (hC t ht k)
  have hb (k) := isBoundedUnder_of_eventually_le (hhi k)
  have he : Tendsto (fun k : ℕ => t + (1/4:ℝ)^k*C) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds (x := t) |>.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/4:ℝ))
        (by norm_num)).mul_const C)
  exact ⟨hb,fun k => le_limsup_of_frequently_le (hlo k).frequently (hb k),
    he.isBoundedUnder_le.mono_le (Eventually.of_forall fun k =>
      limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ (hlo k)) (hhi k))⟩

theorem PolarizedModel.square_mean (H : PolarizedModel P) (hS : IntegralProper P S) :
    upperHilbertMean (segreSquare P) (S ×ˢ S) = 2*upperHilbertMean P S := by
  obtain ⟨hb,hn,hl⟩ := H.iterated_bounds hS
  let e (k : ℕ) := (1/4:ℝ)^k * Real.log (Fintype.card (I × I))
  have he : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num)).mul_const (Real.log (Fintype.card (I × I)))
  have hs (k : ℕ) := arith_limsup_double (v := arithmeticMeanSeq (segreSquare P) (S ×ˢ S) k)
    (hb k) (Eventually.of_forall (arithmeticMeanSeq_nonneg P S k))
    (tendsto_const_nhds (x := e k)) ((eventually_gt_atTop 0).mono fun _ h =>
      square_arithmetic_bounds H.nonzero hS.integral.1 k h)
  have h := arith_limsup_double (v := fun k =>
    limsup (arithmeticMeanSeq (segreSquare P) (S ×ˢ S) k) atTop)
    hl (Eventually.of_forall hn) he (Eventually.of_forall hs)
  rw [add_zero] at h
  exact le_antisymm h.2 h.1
end
end Bogomolov
