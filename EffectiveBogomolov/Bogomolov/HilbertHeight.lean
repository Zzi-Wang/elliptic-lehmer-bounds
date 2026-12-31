import Bogomolov.Veronese
import Bogomolov.Statement

/-! Fundamental upper inequality in Hilbert coordinates. Both parameters
are allowed to grow independently. Identification of the limiting
Plücker height with adelic self-intersection is a separate problem. -/
open Module Set Filter Topology
namespace Bogomolov
noncomputable section
variable {A I F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [Fintype I]
    {P : A → I → F}

theorem log_factorial_bound {h N n : ℕ} (hN : h ≤ N^n) :
    Real.log (h.factorial : ℝ) ≤ h*n * Real.log (N:ℝ) := by
  have he : (h.factorial : ℝ) ≤ ((N:ℝ)^n)^h := by
    exact_mod_cast (Nat.factorial_le_pow h).trans (Nat.pow_le_pow_left hN h)
  apply (Real.log_le_log (by positivity) he).trans
  rw [Real.log_pow,Real.log_pow,mul_assoc]

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem evaluation_rank_pos [Nonempty A] (hn : ∀ x, P x ≠ 0) (n : ℕ) :
    0 < finrank F (evaluationSpace P n) := by
  let x := Classical.arbitrary A
  let y : evaluationSpace P n :=
    ⟨veronese n (P x),Submodule.subset_span (Set.mem_range_self x)⟩
  have : Nontrivial (evaluationSpace P n) :=
    ⟨⟨y,0,fun h => veronese_ne n (hn x) (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem evaluation_rank_le (P : A → I → F) (n : ℕ) :
    finrank F (evaluationSpace P n) ≤ Fintype.card I ^ n := by
  simpa only [finrank_pi,Fintype.card_fun,Fintype.card_fin] using
    (evaluationSpace P n).finrank_le

/-- Log height divided by the degree of the Veronese map and the
dimension of the evaluation span. -/
def hilbertMean (P : A → I → F) (n : ℕ) :=
  grassHeight (evaluationSpace P n) / (finrank F (evaluationSpace P n) * (n:ℝ))

theorem hilbertMean_nonneg (P : A → I → F) (n : ℕ) : 0 ≤ hilbertMean P n :=
  div_nonneg (grassHeight_nonneg _) (by positivity)

theorem hilbertMean_dense {Y : Type*} [TopologicalSpace Y] [Nonempty Y]
    (hn : ∀ x, P x ≠ 0) {u : Y → A} (hu : @Continuous Y A _ (zariski P) u)
    {S : Set Y} (hd : Dense S) {a t : ℝ} (ha : 0 < a)
    (hb : ∀ x ∈ S, a * absHeight (P (u x)) ≤ t) {n : ℕ} (hn' : 0 < n) :
    a * hilbertMean (P ∘ u) n ≤ t + a * Real.log (Fintype.card I) := by
  let W := evaluationSpace (P ∘ u) n
  have hr : 0 < finrank F W := evaluation_rank_pos (P := P ∘ u) (fun x => hn (u x)) n
  have hv (x : S) : veronese n (P (u x)) ≠ 0 := veronese_ne n (hn _)
  have he (x : S) : absHeight (veronese n (P (u x))) ≤ n * (t/a) := by
    unfold veronese
    rw [absHeight_tensor _ (hn _)]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ ha).mpr
      (by rw [mul_comm]; exact hb _ x.prop)) (by positivity)
  have h := grassHeight_bound W _ hv (span_dense_evaluations hu n hd) he
  have h' := h.trans (add_le_add (log_factorial_bound (evaluation_rank_le _ _)) le_rfl)
  change a * (grassHeight W / (finrank F W * (n:ℝ))) ≤ _
  apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h'
    (by positivity : 0 ≤ (finrank F W:ℝ)*n)) ha.le)
  exact le_of_eq (by field_simp; ring)

variable [AddCommGroup A] [IsAlgClosed F]

def doubledCoords (P : A → I → F) (S : Set A) (k : ℕ) (x : S) : I → F :=
  P ((2^k:ℕ) • x.val)

def arithmeticMeanSeq (P : A → I → F) (S : Set A) (k n : ℕ) : ℝ :=
  (1/4:ℝ)^k * hilbertMean (doubledCoords P S k) n

def upperHilbertMean (P : A → I → F) (S : Set A) : ℝ :=
  limsup (fun k => limsup (arithmeticMeanSeq P S k) atTop) atTop

variable {S : Set A}

theorem KummerPresentation.hilbert_bound (E : KummerPresentation P)
    (hS : IntegralProper P S) :
    ∃ C : ℝ, ∀ t ∈ thresholds P 1 S, ∀ k n : ℕ, 0 < n →
      arithmeticMeanSeq P S k n ≤ t + (1/4:ℝ)^k * C := by
  let _ : TopologicalSpace A := zariski P
  have : Nonempty S := hS.integral.1.to_subtype
  obtain ⟨C,hC⟩ := E.approx
  let U := (C+|absHeight (P 0)|)/3
  refine ⟨U+Real.log (Fintype.card I), fun t ht k n hn => ?_⟩
  let u : S → A := fun x => (2^k:ℕ) • x.val
  have hu : Continuous u := (E.double_continuous k).comp continuous_subtypeVal
  have hd : Dense {x : S | canonical P 1 x ≤ t} := ht
  have h (x : S) (hx : canonical P 1 x ≤ t) :
      (1/4:ℝ)^k * absHeight (P (u x)) ≤ t + (1/4:ℝ)^k*U := by
    have he := (abs_le.mp (tate_error hC x.val k)).2
    rw [canonical,Nat.cast_one,div_one] at hx
    unfold iterateHeight at he
    unfold U u
    linarith
  rw [mul_add,← add_assoc]
  exact hilbertMean_dense E.nonzero hu hd (by positivity) h hn

theorem PolarizedModel.fundamental_upper (E : PolarizedModel P) (hS : IntegralProper P S) :
    0 ≤ upperHilbertMean P S ∧ upperHilbertMean P S ≤ minimumHeight P 1 S := by
  obtain ⟨C,hC⟩ := E.hilbert_bound hS
  let L (k : ℕ) := limsup (arithmeticMeanSeq P S k) atTop
  have hlo (k : ℕ) : ∀ᶠ n in atTop, 0 ≤ arithmeticMeanSeq P S k n :=
    Eventually.of_forall fun n => mul_nonneg (by positivity) (hilbertMean_nonneg ..)
  have hhi (t : ℝ) (ht : t ∈ thresholds P 1 S) (k : ℕ) :
      ∀ᶠ n in atTop, arithmeticMeanSeq P S k n ≤ t + (1/4:ℝ)^k*C :=
    (eventually_gt_atTop 0).mono (hC t ht k)
  obtain ⟨u,hu⟩ := thresholds_nonempty E 1 hS
  have hl : ∀ᶠ k in atTop, 0 ≤ L k :=
    Eventually.of_forall fun k =>
      le_limsup_of_frequently_le (hlo k).frequently ⟨_,hhi u hu k⟩
  have hle (t : ℝ) (ht : t ∈ thresholds P 1 S) :
      ∀ᶠ k in atTop, L k ≤ t + (1/4:ℝ)^k*C :=
    Eventually.of_forall fun k =>
      limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _ (hlo k)) (hhi t ht k)
  have ht (t : ℝ) : Tendsto (fun k : ℕ => t + (1/4:ℝ)^k*C) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds (x := t) |>.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/4:ℝ))
        (by norm_num)).mul_const C)
  refine ⟨le_limsup_of_frequently_le hl.frequently
    ((ht u).isBoundedUnder_le.mono_le (hle u hu)),le_csInf ⟨u,hu⟩ ?_⟩
  intro t h
  exact (limsup_le_limsup (hle t h) (isCoboundedUnder_le_of_eventually_le _ hl)
    (ht t).isBoundedUnder_le).trans (ht t).limsup_eq.le

end
end Bogomolov
