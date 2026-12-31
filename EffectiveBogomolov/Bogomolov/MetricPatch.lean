import Bogomolov.MetricReindex
import Bogomolov.Crofton

/-! One fundamental cell as a holomorphic incidence patch. This
produces all input maps for the countable chart formulation of the
degree formula and separately computes their Fubini--Study area. -/

open Set Filter MeasureTheory Module MvPolynomial ZSpan
open scoped ENNReal
namespace Bogomolov
noncomputable section

variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {m : ℕ} (H : PolarizedModel P) (Q : QuarticLift I ℂ m)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (b : polarizationSpace H ≃ₗ[ℝ] E)

theorem metric_geoCell_inj : InjOn (geoUniform H b) (geoCell H b) := by
  intro x hx y hy h
  have hn : -x+y ∈ geoPeriods H b := by
    rw [geoPeriods,AddMonoidHom.mem_ker,map_add,map_neg,h,neg_add_cancel]
  rw [geoPeriodBasis_span] at hn
  have he := (ZSpan.fract_eq_fract (geoPeriodBasis H b) x y).mpr hn
  rwa [ZSpan.fract_eq_self.mpr hx,ZSpan.fract_eq_self.mpr hy] at he

theorem metric_geoCell_rep (a : A) : ∃ x ∈ geoCell H b, geoUniform H b x = a := by
  obtain ⟨u,rfl⟩ := geoUniform_surjective H b a
  let c := geoPeriodBasis H b
  have ht : ((ZSpan.floor c u).val : E) ∈ geoPeriods H b := by
    rw [geoPeriodBasis_span]
    exact (ZSpan.floor c u).property
  exact ⟨ZSpan.fract c u,ZSpan.fract_mem_fundamentalDomain _ _,
    by rw [ZSpan.fract_apply,map_sub,show geoUniform H b (ZSpan.floor c u) = 0 from ht,sub_zero]⟩

def metricSingleCell {E : Type*} (S : Set E) (k : ℕ) := if k = 0 then S else ∅

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem metricSingleCell_disjoint {T : Type*} (f : E → T) (S : Set E) :
    Pairwise (Function.onFun Disjoint (fun k => f '' metricSingleCell S k)) := by
  intro i j hij
  change Disjoint (f '' metricSingleCell S i) (f '' metricSingleCell S j)
  by_cases hi : i = 0
  · have hj : j ≠ 0 := by rintro rfl; exact hij hi
    simp [metricSingleCell,hj]
  · simp [metricSingleCell,hi]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem metricSingleCell_union {T : Type*} (f : E → T) (S : Set E) :
    (⋃ k, f '' metricSingleCell S k) = f '' S := by
  apply Set.Subset.antisymm
  · refine iUnion_subset fun k => Set.image_mono ?_
    by_cases h : k = 0 <;> simp [metricSingleCell,h]
  · exact subset_iUnion_of_subset (0:ℕ) (by simp [metricSingleCell])

theorem metricSingleCell_area {n d : ℕ} (φ : (Fin d → ℂ) → Fin n → ℂ)
    (S : Set (Fin d → ℂ)) :
    fsArea (fun _ => φ) (metricSingleCell S) =
      ∫⁻ x in S, ENNReal.ofReal (fsDensity (φ x) (frameColumns φ x)) := by
  unfold fsArea
  rw [tsum_eq_single 0]
  · simp [metricSingleCell]
  · exact fun k hk => by simp [metricSingleCell,hk]

structure MetricDegreeChart {A I : Type*} (P : A → I → ℂ) (d : ℕ) (mass : ℝ) where
  n : ℕ
  order : Fin (n+1) ≃ I
  s : ℕ → Set (Fin d → ℂ)
  u : ℕ → (Fin d → ℂ) → A
  φ : ℕ → (Fin d → ℂ) → Fin n → ℂ
  T : Set A
  measurable : ∀ k, MeasurableSet (s k)
  smooth : ∀ k x, x ∈ s k → ContDiffAt ℂ 1 (φ k) x
  injective : ∀ k, InjOn (u k) (s k)
  disjoint : Pairwise (Function.onFun Disjoint (fun k => u k '' s k))
  coordinates : ∀ k x, x ∈ s k →
    ∃ c : ℂ, c ≠ 0 ∧ metricReindex P order (u k x) = c • Fin.cons 1 (φ k x)
  closed : @IsClosed _ (zariski (metricReindex P order)) T
  strict : T ⊂ univ
  cover : (⋃ k, u k '' s k) = univ \ T
  area : (fsArea φ s).toReal = mass


theorem metric_degree_chart (hQ : Q.represents P) {d : ℕ} (hDim : ambientDim P = d) :
    Nonempty (MetricDegreeChart P d (d.factorial * metricPeriodVolume H Q hQ)) := by
  obtain ⟨e,he⟩ := metric_pi_axes H Q hQ hDim
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (H.nonzero 0)
  obtain ⟨n,o,ho⟩ := metric_coordinate_order i
  let r : Option (Fin n) ≃ I := (_root_.finSuccEquiv n).symm.trans o
  have hr₀ : r none = i := by simp [r,ho]
  have hr₁ (k : Fin n) : r (some k) = o k.succ := by simp [r]
  let p := (X : I → MvPolynomial I ℂ)
  have hp (j : I) : (p j).IsHomogeneous 1 := isHomogeneous_X _ _
  have hn (a : A) : formsEval p (P a) ≠ 0 := by
    rw [show formsEval p (P a) = P a from funext fun _ => eval_X _]
    exact H.nonzero _
  have h₀ : ∃ a, eval (P a) (p (r none)) ≠ 0 :=
    ⟨0,by rw [hr₀]; change eval (P 0) (X i) ≠ 0; rw [eval_X]; exact hi⟩
  let S := fsChartCell H p e r
  let ψ := geoUniform H (e.restrictScalars ℝ)
  let φ := fsAffineChart H p e r
  let T := {a | P a i = 0}
  have hS := fsChartCell_measurable H p e r hp
  have hsubset (k : ℕ) : metricSingleCell S k ⊆ S := by
    by_cases h : k = 0 <;> simp [metricSingleCell,h]
  have hmem (x) : x ∈ S ↔ x ∈ geoCell H (e.restrictScalars ℝ) ∧ ψ x ∉ T := by
    unfold S fsChartCell p ψ T
    simp only [Set.mem_inter_iff,Set.mem_ofPred,hr₀,eval_X]
  refine ⟨⟨n,o,metricSingleCell S,fun _ => ψ,fun _ => φ,T,?_,?_,?_,
    metricSingleCell_disjoint ψ S,?_,?_,?_,?_,?_⟩⟩
  · intro k
    by_cases h : k = 0
    · simpa [metricSingleCell,h,S]
    · simp [metricSingleCell,h]
  · exact fun k x hx => (fsAffineChart_analytic H p e r hp (x := x) (hsubset k hx).2).contDiffAt
  · exact fun k => (metric_geoCell_inj H _).mono fun x hx => (hsubset k hx).1
  · intro k x hx
    have hxi : P (ψ x) i ≠ 0 := ((hmem x).mp (hsubset k hx)).2
    refine ⟨P (ψ x) i,hxi,?_⟩
    funext j
    cases j using Fin.cases with
    | zero => simp [metricReindex,ho]
    | succ j =>
      change P (ψ x) (o j.succ) = P (ψ x) i * Fin.cons (α := fun _ : Fin (n+1) => ℂ) (1:ℂ) (φ x) j.succ
      rw [Fin.cons_succ]
      change _ = _ * (eval (P (ψ x)) (X (r (some j))) / eval (P (ψ x)) (X (r none)))
      rw [eval_X,eval_X,hr₀,hr₁,mul_div_cancel₀ _ hxi]
  · rw [metricReindex_topology]
    let _ := zariski P
    rw [← isOpen_compl_iff]
    change IsOpen {a | P a i ≠ 0}
    simpa only [eval_X] using basic_open P (isHomogeneous_X ℂ i)
  · exact ⟨subset_univ _,fun h => hi (h (mem_univ 0))⟩
  · rw [metricSingleCell_union ψ S]
    ext a
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨mem_univ _,((hmem x).mp hx).2⟩
    · rintro ⟨_,ha⟩
      obtain ⟨x,hx,hxa⟩ := metric_geoCell_rep H (e.restrictScalars ℝ) a
      exact ⟨x,(hmem x).mpr ⟨hx,hxa.symm ▸ ha⟩,hxa⟩
  · rw [metricSingleCell_area]
    have h : (∫⁻ x in S, ENNReal.ofReal (fsDensity (φ x) (frameColumns φ x))) =
        ∫⁻ x in S, ENNReal.ofReal (fsAffineDensity H Q p e 1 x) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hS] with x hx
      exact congrArg ENNReal.ofReal (fsAffineDensity_eq H Q p e r hp hn hQ he hx.2).symm
    rw [h]
    unfold S
    rw [fsChartCell_full H p e r hp h₀,fsAffineDensity_lintegral H Q p e hp hn hQ he,
      metric_pi_normalization H Q e hQ he,Fintype.card_fin,Nat.cast_one,one_pow,mul_one,
      ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans
        (metricPeriodVolume_lower H Q hQ)))]

end
end Bogomolov
