import SchemeBridge.SliceCount

/-! Extra generic hyperplanes miss any prescribed lower-dimensional
closed set. Consequently deleting a proper Zariski closed subset does
not change the generic point count of a slice. -/
open Set Filter MvPolynomial Bogomolov MeasureTheory
noncomputable section
namespace SchemeBridge
variable {I A : Type*} [Fintype I] (P : A → I → ℂ)
    (hc : projectivelyClosed P) (hn : ∀ x, P x ≠ 0)
    (hs : ∀ x y c, c ≠ (0:ℂ) → P x = c • P y → x = y)
    (S : Set A) (hz : @IsClosed A (zariski P) S)

include hn in
theorem ae_slice_finite (h : S.Finite) :
    ∀ᵐ t : I → ℂ, slice P S t = ∅ := by
  have he : ∀ᵐ t : I → ℂ, ∀ x ∈ S, eval (P x) (hyperForm t) ≠ 0 :=
    (ae_ball_iff h.countable).mpr fun x _ => ae_hyper_notzero _ (hn x)
  exact he.mono fun _ h' => eq_empty_of_forall_notMem fun x hx => h' x hx.1 hx.2

include hc hn hs hz in
theorem ae_more_sections {m : ℕ} (hd : dimension P S < m) :
    ∀ᵐ t : Fin m → I → ℂ, multiSlice P S t = ∅ := by
  induction m generalizing S with
  | zero => omega
  | succ m ih =>
    have hme : MeasurableSet {t : Fin (m+1) → I → ℂ | multiSlice P S t = ∅} := by
      have he (T : Set A) : T.Finite ∧ T.ncard = 0 ↔ T = ∅ := by
        refine ⟨fun h => (Set.ncard_eq_zero h.1).mp h.2,?_⟩
        rintro rfl
        simp
      simpa only [he] using measurable_multiSlice_count P S hc hz hn hs (m+1) 0
    apply ae_cons hme
    cases h : dimension P S with
    | zero =>
      filter_upwards [ae_slice_finite P hn S (zeroDim_card hn hs S h).1] with x hx
      exact ae_of_all _ fun t => by rw [multiSlice_succ,Fin.cons_zero,hx]; simp [multiSlice]
    | succ r =>
      have hne : S.Nonempty := by
        by_contra hne
        have hf := finite_has_dim_zero P S hn hs
          (Set.not_nonempty_iff_eq_empty.mp hne ▸ Set.finite_empty)
        omega
      filter_upwards [ae_slice_degree P S hc hn hz hne h] with x hx
      have hd' := hx.1
      filter_upwards [ih (slice P S x) (slice_closed P S x hz) (by omega)] with t ht
      simpa only [multiSlice_succ,Fin.cons_zero,Fin.cons_succ] using ht

include hc hn hs hz in
theorem ae_slice_on_open {m : ℕ} (hd : dimension P S = m)
    (hi : @IsIrreducible A (zariski P) S) {T : Set A}
    (ht : @IsClosed A (zariski P) T) (hlt : T ⊂ S) :
    ∀ᵐ t : Fin m → I → ℂ, (multiSlice P (S \ T) t).Finite ∧
      (multiSlice P (S \ T) t).ncard = (projectiveDegree P S).toNat := by
  have ha : ∀ᵐ t : Fin m → I → ℂ, multiSlice P T t = ∅ := by
    rcases T.eq_empty_or_nonempty with rfl|h
    · exact ae_of_all _ fun _ => by simp [multiSlice]
    have hdim := dimension_strict P hn h ht hi hlt
    exact ae_more_sections P hc hn hs T ht (hd ▸ hdim)
  filter_upwards [ae_slice_count P S hc hz hn hs hd,ha] with t ht he
  have hsub : multiSlice P (S \ T) t = multiSlice P S t := by
    ext x
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun hx => ?_⟩,h.2⟩⟩
    have hy : x ∈ multiSlice P T t := ⟨hx,h.2⟩
    rwa [he] at hy
  rwa [hsub]


open scoped ENNReal
include hc hn hs hz in
theorem generic_degree_integral {m : ℕ} (hd : dimension P S = m)
    (g : (Fin m → I → ℂ) → ℝ≥0∞) :
    (∫⁻ t, ((multiSlice P S t).encard : ℝ≥0∞) * g t) =
      ((projectiveDegree P S).toNat : ℝ≥0∞) * ∫⁻ t, g t := by
  rw [← lintegral_const_mul' _ _ (by simp)]
  apply lintegral_congr_ae
  filter_upwards [ae_slice_count P S hc hz hn hs hd] with t ht
  simp [← ht.2,← Set.Finite.cast_ncard_eq ht.1]

include hc hn hs hz in
theorem generic_degree_on_open {m : ℕ} (hd : dimension P S = m)
    (hi : @IsIrreducible A (zariski P) S) {T : Set A}
    (ht : @IsClosed A (zariski P) T) (hlt : T ⊂ S)
    (g : (Fin m → I → ℂ) → ℝ≥0∞) :
    (∫⁻ t, ((multiSlice P (S \ T) t).encard : ℝ≥0∞) * g t) =
      ((projectiveDegree P S).toNat : ℝ≥0∞) * ∫⁻ t, g t := by
  rw [← lintegral_const_mul' _ _ (by simp)]
  apply lintegral_congr_ae
  filter_upwards [ae_slice_on_open P hc hn hs S hz hd hi ht hlt] with t hx
  simp [← hx.2,← Set.Finite.cast_ncard_eq hx.1]

end SchemeBridge
end
