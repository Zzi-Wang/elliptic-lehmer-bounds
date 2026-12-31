import SchemeBridge.AvoidExtra
import Bogomolov.Crofton

/-! Integral normalization of projective degree on a countable
partition by holomorphic patches in an affine chart. -/
open Set Filter MvPolynomial Bogomolov MeasureTheory
open scoped ENNReal
noncomputable section
namespace SchemeBridge
variable {A : Type*} {N d : ℕ} (P : A → Fin (N+1) → ℂ)
  (s : ℕ → Set (Fin d → ℂ)) (u : ℕ → (Fin d → ℂ) → A)
  (φ : ℕ → (Fin d → ℂ) → Fin N → ℂ)

theorem incidence_affine (a : ℂ) (b z : Fin N → ℂ) {c : ℂ} (hc : c ≠ 0) :
    eval (c • Fin.cons 1 z) (hyperForm (Fin.cons a b)) = 0 ↔ -(b ⬝ᵥ z) = a := by
  rw [(hyperForm_degree _).eval_smul,mul_eq_zero,or_iff_right (pow_ne_zero _ hc),
    hyperForm_eval,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_zero,mul_one]
  simp only [Fin.cons_succ,dotProduct]
  rw [add_eq_zero_iff_eq_neg,eq_comm]

theorem encard_union_maps (U : ℕ → Set (Fin d → ℂ))
    (hu : ∀ n, InjOn (u n) (U n))
    (hd : Pairwise (Function.onFun Disjoint (fun n => u n '' U n))) :
    ((⋃ n, u n '' U n).encard : ℝ≥0∞) = ∑' n, ((U n).encard : ℝ≥0∞) := by
  let _ : MeasurableSpace A := ⊤
  have hm (T : Set A) : MeasurableSet T := trivial
  rw [← Measure.count_apply (hm _),measure_iUnion hd (fun _ => hm _)]
  refine tsum_congr fun n => ?_
  rw [Measure.count_apply (hm _),(hu n).encard_image]

variable (hs : ∀ n, MeasurableSet (s n))
  (hf : ∀ n x, x ∈ s n → ContDiffAt ℂ 1 (φ n) x)
  (hu : ∀ n, InjOn (u n) (s n))
  (hd : Pairwise (Function.onFun Disjoint (fun n => u n '' s n)))
  (hp : ∀ n x, x ∈ s n → ∃ c : ℂ, c ≠ 0 ∧ P (u n x) = c • Fin.cons 1 (φ n x))

include hp in
theorem patches_equation (b : Fin d → Fin N → ℂ) (a : Fin d → ℂ)
    (n : ℕ) (x : Fin d → ℂ) (hx : x ∈ s n) :
    (∀ j, eval (P (u n x)) (hyperForm (Fin.cons (a j) (b j))) = 0) ↔
      cutValue (φ n) b x = a := by
  obtain ⟨c,hc,he⟩ := hp n x hx
  rw [he,funext_iff]
  exact forall_congr' fun j => incidence_affine _ _ _ hc

include hs hf hu hd hp in
theorem patches_counts (b : Fin d → Fin N → ℂ) (a : Fin d → ℂ) :
    ((multiSlice P (⋃ n, u n '' s n) (fun j => Fin.cons (a j) (b j))).encard : ℝ≥0∞) =
      chartCounts φ s b a := by
  let U (n : ℕ) := (cutValue (φ n) b) ⁻¹' {a} ∩ s n
  have hsub (n : ℕ) : U n ⊆ s n := inter_subset_right
  have hm (n : ℕ) : MeasurableSet (U n) := by
    have hc : ContinuousOn (cutValue (φ n) b) (s n) :=
      continuousOn_of_forall_continuousAt fun x hx =>
        (cutLinear b).continuous.continuousAt.comp (hf n x hx).continuousAt
    exact geo_preimage_measurable (hs n) hc (measurableSet_singleton a)
  have he : multiSlice P (⋃ n, u n '' s n) (fun j => Fin.cons (a j) (b j)) =
      ⋃ n, u n '' U n := by
    ext y
    constructor
    · rintro ⟨hy,he⟩
      obtain ⟨n,x,hx,rfl⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨n,x,⟨(patches_equation P s u φ hp b a n x hx).mp he,hx⟩,rfl⟩
    · intro hy
      obtain ⟨n,x,⟨he,hx⟩,rfl⟩ := mem_iUnion.mp hy
      exact ⟨mem_iUnion.mpr ⟨n,x,hx,rfl⟩,(patches_equation P s u φ hp b a n x hx).mpr he⟩
  have hdis : Pairwise (Function.onFun Disjoint (fun n => u n '' U n)) :=
    fun i j h => (hd h).mono (image_mono (hsub i)) (image_mono (hsub j))
  rw [he,encard_union_maps u U (fun i => (hu i).mono (hsub i)) hdis,chartCounts]
  exact tsum_congr fun i => (Measure.count_apply (hm i)).symm


include hs hf hu hd hp in
/-- On any countable affine chart partition of a dense Zariski open
part of a projective variety, the integral of c₁(O(1))^d with the
Fubini–Study metric equals the projective degree. -/
theorem fsArea_degree (hc : projectivelyClosed P) (hn : ∀ x, P x ≠ 0)
    (hsep : ∀ x y c, c ≠ (0:ℂ) → P x = c • P y → x = y)
    {S T : Set A} (hz : @IsClosed A (zariski P) S)
    (hi : @IsIrreducible A (zariski P) S)
    (ht : @IsClosed A (zariski P) T)
    (hlt : T ⊂ S) (hDim : dimension P S = d)
    (hcov : (⋃ n, u n '' s n) = S \ T) :
    fsArea φ s = ((projectiveDegree P S).toNat : ℝ≥0∞) := by
  apply fsArea_of_count φ s hs hf
  have ht' := ae_slice_on_open P hc hn hsep S hz hDim hi ht hlt
  have ht'' := ae_chartAssembly ht'
  filter_upwards [ht''] with b hb
  filter_upwards [hb] with a ha
  rw [← patches_counts P s u φ hs hf hu hd hp,hcov,← ha.1.cast_ncard_eq,ha.2]
  simp

include hs hf hu hd hp in
theorem fsArea_degree_real (hc : projectivelyClosed P) (hn : ∀ x, P x ≠ 0)
    (hsep : ∀ x y c, c ≠ (0:ℂ) → P x = c • P y → x = y)
    {S T : Set A} (hz : @IsClosed A (zariski P) S)
    (hi : @IsIrreducible A (zariski P) S)
    (ht : @IsClosed A (zariski P) T)
    (hlt : T ⊂ S) (hDim : dimension P S = d)
    (hcov : (⋃ n, u n '' s n) = S \ T) :
    (fsArea φ s).toReal = (projectiveDegree P S:ℝ) := by
  rw [fsArea_degree P s u φ hs hf hu hd hp hc hn hsep hz hi ht hlt hDim hcov,
    ENNReal.toReal_natCast,← Int.cast_natCast, Int.toNat_of_nonneg (projectiveDegree_pos P hn hi.1).le]

end SchemeBridge
end
