import Bogomolov.ArithArchDescent

/-! From complex sup estimates and finite integral expansions to
the arithmetic section filtration. The field of definition
is held fixed while taking arbitrarily high powers. -/
namespace Bogomolov
open NumberField Set Module Real Filter
noncomputable section

variable {X I T K F : Type*} [Field K] [NumberField K] [Field F] [Fintype I] [Fintype T]
    [CharZero F] [Algebra.IsAlgebraic ℚ F] {P : X → I → F}
    {a : ℝ} {n : ℕ} {s : X → F} {σ : K →+* F} (C : SeriesChart P σ)

theorem SeriesChart.arch_slope {w : T → K} (hw : ∃ i, w i = 1)
    {x : Fin (arithRank P) → K} (hx : x ∈ columnLattice C.table w) (hn : x ≠ 0)
    {τ : InfinitePlace K → F →+* ℂ} (he : ∀ v, (τ v).comp σ = v.embedding)
    (h : ∀ v, ArchCoefficients (τ v) P (C.section x) a) :
    a - normalizedHeight w ≤ sectionSlope P (C.section x) := by
  obtain ⟨i,hi⟩ := hw
  have hw' : w ≠ 0 := Function.ne_iff.mpr ⟨i,hi.trans_ne one_ne_zero⟩
  have hz := replaceMinors_ne C.minors_ne hn
  rw [C.slope]
  suffices h₀ : normalizedHeight (replaceMinors C.table x) ≤
      normalizedHeight w + normalizedHeight (minors C.table) + (-a) by linarith
  have hv := C.minors_ne
  rw [← placeMean_coordLog hz,← placeMean_coordLog hw',← placeMean_coordLog hv,
    ← placeMean_add (coordLog_support hw') (coordLog_support hv)]
  apply arith_place_advance (coordLog_support hz) ((coordLog_support hw').add (coordLog_support hv))
  · intro v
    have h₁ := C.arch_minor_estimate (h v) v (he v)
    have h₂ : 1 ≤ coordNorm v.val w := by
      apply Finite.le_ciSup_of_le i
      rw [hi,map_one]
    have hl := log_le_log (coordNorm_pos _ hz) h₁
    rw [log_mul (exp_pos _).ne' (coordNorm_pos _ hv).ne',log_exp] at hl
    unfold coordLog
    linarith [log_nonneg h₂]
  · intro v
    have h₁ := log_le_log (coordNorm_pos _ hz) (replaceMinors_local_finite hx v)
    rw [log_mul (coordNorm_pos _ hw').ne' (coordNorm_pos _ hv).ne'] at h₁
    exact h₁

include C in
theorem SeriesChart.arch_small {w : T → K} (hw : ∃ i, w i = 1)
    (hs : s ∈ integralSections P (σ ∘ w))
    {τ : InfinitePlace K → F →+* ℂ} (he : ∀ v, (τ v).comp σ = v.embedding)
    (h : ∀ v, ArchCoefficients (τ v) P s a) :
    s ∈ smallSeries P (a - normalizedHeight w) := by
  by_cases hn : s = 0
  · rw [hn];exact Submodule.zero_mem _
  obtain ⟨x,hx,rfl⟩ := C.integral_lift hs
  have hx' : x ≠ 0 := by rintro rfl;exact hn C.section_zero
  exact Submodule.subset_span ⟨C.section_mem _,hn,C.arch_slope hw hx hx' he h⟩

omit [NumberField K] [CharZero F] [Algebra.IsAlgebraic ℚ F] [Fintype T] in
theorem integral_veronese_map (σ : K →+* F) (v : T → K) (m : ℕ) :
    σ ∘ veronese m v = veronese m (σ ∘ v) := by
  funext i
  simp [veronese]

variable [IsAlgClosed F]

theorem archBound_powerSmall {w : T → F} (hw : ∃ i, w i = 1) (hp : ∀ x, P x ≠ 0)
    (hs : s ∈ integralSections (seriesPower P n) w)
    (h : ∀ τ : F →+* ℂ, ArchBound τ P n s a) :
    PowerSmall P n (Submodule.span F {s}) (a-absHeight w) := by
  obtain ⟨L,⟨_⟩,⟨v,hv⟩,hL⟩ := arith_charts_with P w
  choose τ hτ using arith_infinite_extension L
  obtain ⟨i,hi⟩ := hw
  have hw' : w ≠ 0 := Function.ne_iff.mpr ⟨i,hi.trans_ne one_ne_zero⟩
  have hv' : v i = 1 := by
    apply (algebraMap L F).injective
    rw [map_one,← hi,← hv];rfl
  apply powerSmall_of_eventual (integralSections_linear hs)
  intro ε hε
  filter_upwards [eventually_all.mpr (fun t => (h (τ t)).coefficients hp hε)] with m hm
  have h₀ : ∃ j, veronese m v j = 1 := ⟨fun _ => i,by simp [veronese,hv']⟩
  have h₁ : s^m ∈ integralSections (seriesPower P (m*n)) ((algebraMap L F) ∘ veronese m v) := by
    rw [integral_veronese_map,hv]
    exact integralSections_power hs m
  have h₂ := (hL (m*n)).some.arch_small h₀ h₁ hτ hm
  have he : normalizedHeight (veronese m v) = m*absHeight w := by
    rw [← absHeight_embedding (algebraMap L F),integral_veronese_map,hv]
    exact absHeight_tensor _ hw' m
  rw [he,show (m:ℝ)*(a-ε)-m*absHeight w = m*(a-absHeight w-ε) by ring] at h₂
  exact h₂

end
end Bogomolov
