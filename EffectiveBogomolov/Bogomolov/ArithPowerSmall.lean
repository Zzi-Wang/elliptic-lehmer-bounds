import Bogomolov.ArithVolume
import Bogomolov.ArithCurveComparison

/-! A filtration defined by asymptotic powers. Finite families
can be multiplied uniformly, even when their individual weights
are negative. -/
namespace Bogomolov
open Set Module Filter Real Topology
open scoped Pointwise
noncomputable section

theorem arith_sup_power {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (U V W Z : Submodule K R) (n : ℕ) (h : ∀ a b : ℕ, a+b=n → U*(V^a*W^b) ≤ Z) :
    U*(V ⊔ W)^n ≤ Z := by
  induction n generalizing U with
  | zero => simpa using h 0 0 rfl
  | succ n ih =>
    rw [pow_succ',← mul_assoc,Submodule.mul_sup,Submodule.sup_mul]
    apply sup_le
    · apply ih
      intro a b hab
      have he := h (a+1) b (by omega)
      rwa [pow_succ',mul_assoc V,← mul_assoc] at he
    · apply ih
      intro a b hab
      have he := h a (b+1) (by omega)
      rw [pow_succ',mul_left_comm (V^a),← mul_assoc] at he
      exact he

theorem arith_affine_upper {v : ℕ → ℝ} (h : Tendsto (fun n => v n/n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ n, v n ≤ n*ε + C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually_le_const hε)
  obtain ⟨C,hC⟩ := ((Finset.range (N+1)).finite_toSet.image v).bddAbove
  refine ⟨|C|,fun n => ?_⟩
  by_cases hn : N < n
  · exact ((div_le_iff₀' (Nat.cast_pos.mpr (by omega : 0 < n))).mp (hN n hn.le)).trans
      (le_add_of_nonneg_right (abs_nonneg _))
  · exact (hC (Set.mem_image_of_mem v (show n ∈ (Finset.range (N+1) : Set ℕ) from
      Finset.mem_range.mpr (by omega)))).trans ((le_abs_self _).trans
        (le_add_of_nonneg_left (by positivity)))

variable {X I F : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [Fintype I]
    {P : X → I → F} {n : ℕ} {s : X → F} {a b : ℝ} {U V : Submodule F (X → F)}

def PowerSmall (P : X → I → F) (n : ℕ) (U : Submodule F (X → F)) (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ m : ℕ,
    U^m ≤ smallSeries (seriesPower P (m*n)) (m*(a-ε)-C)

theorem PowerSmall.mono (h : PowerSmall P n U a) (hb : b ≤ a) : PowerSmall P n U b := by
  intro ε hε
  obtain ⟨C,hC⟩ := h ε hε
  exact ⟨C,fun m => (hC m).trans (smallSeries_monotone _ (by gcongr))⟩

theorem powerSmall_of_eventual (hs : s ∈ linearSeries (seriesPower P n))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      s^m ∈ smallSeries (seriesPower P (m*n)) (m*(a-ε))) :
    PowerSmall P n (Submodule.span F {s}) a := by
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h ε hε)
  refine ⟨N*|a-ε|,fun m => ?_⟩
  rw [Submodule.span_pow,Set.singleton_pow,Submodule.span_singleton_le_iff_mem]
  by_cases hm : N ≤ m
  · exact smallSeries_monotone _ (sub_le_self _ (by positivity)) (hN m hm)
  · have h₀ : (m:ℝ)*(a-ε) ≤ N*|a-ε| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (abs_nonneg _))
    rw [smallSeries_eq _ (sub_nonpos.mpr h₀),linearSeries_pow,Nat.mul_comm,pow_mul,
      ← linearSeries_pow]
    exact Submodule.pow_mem_pow _ hs _

theorem PowerSmall.subset (h : PowerSmall P n U a) : U ≤ linearSeries (seriesPower P n) := by
  obtain ⟨C,hC⟩ := h 1 one_pos
  have he := (hC 1).trans (smallSeries_le _ _)
  rwa [pow_one,one_mul] at he

theorem PowerSmall.sup [Nonempty X] (hp : ∀ x, P x ≠ 0) (hn : 0 < n)
    (hU : PowerSmall P n U a) (hV : PowerSmall P n V a) :
    PowerSmall P n (U ⊔ V) a := by
  have ht := arith_dilation_limit (arith_log_rank_tendsto hp) hn
  rw [mul_zero] at ht
  intro ε hε
  obtain ⟨D,hD⟩ := arith_affine_upper (v := fun m => log (powerRank P (m*n))) ht (half_pos hε)
  obtain ⟨B,hB⟩ := hU _ (half_pos hε)
  obtain ⟨C,hC⟩ := hV _ (half_pos hε)
  refine ⟨B+C+2*D,fun m => ?_⟩
  nth_rw 1 [← one_mul ((U ⊔ V)^m)]
  apply arith_sup_power
  rintro i j rfl
  rw [one_mul,Nat.add_mul]
  let u := (i:ℝ)*(a-ε/2)-B
  let v := (j:ℝ)*(a-ε/2)-C
  have h₀ : U^i * V^j ≤ smallSeries (seriesPower P (i*n+j*n))
      (u+v-log (powerRank P (i*n)*powerRank P (j*n))) :=
    Submodule.mul_le.mpr fun _ hx _ hy =>
      (seriesPower_prod P (i*n) (j*n)).small_mul (hB i hx) (hC j hy)
  apply h₀.trans
  apply smallSeries_monotone
  rw [log_mul (Nat.cast_ne_zero.mpr (powerRank_pos hp _).ne')
    (Nat.cast_ne_zero.mpr (powerRank_pos hp _).ne'),Nat.cast_add]
  unfold u v
  linarith [hD i,hD j]

theorem powerSmall_span [Nonempty X] (hp : ∀ x, P x ≠ 0) (hn : 0 < n)
    {S : Set (X → F)} (hf : S.Finite) (hne : S.Nonempty)
    (hs : ∀ s ∈ S, PowerSmall P n (Submodule.span F {s}) a) :
    PowerSmall P n (Submodule.span F S) a := by
  classical
  induction S, hf using Set.Finite.induction_on with
  | empty => exact False.elim (Set.not_nonempty_empty hne)
  | @insert s S _ _ ih =>
    rcases S.eq_empty_or_nonempty with rfl|h
    · rw [show insert s (∅ : Set (X → F)) = {s} by ext;simp] at hs ⊢
      exact hs s (Set.mem_singleton s)
    rw [Submodule.span_insert]
    exact PowerSmall.sup hp hn (hs s (mem_insert _ _))
      (ih h (fun _ ht => hs _ (mem_insert_of_mem _ ht)))

end
end Bogomolov
