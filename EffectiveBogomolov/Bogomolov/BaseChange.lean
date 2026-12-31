import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.Ideal.Norm.RelNorm

/-! The projective height in mathlib counts every embedding, so extension
of the field of definition multiplies it by the relative degree. -/
open NumberField Module
open scoped nonZeroDivisors
namespace Bogomolov
noncomputable section
variable {ι K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L]

private theorem arch_prod (x : ι → K) :
    (∏ w : InfinitePlace K, (⨆ i, w (x i)) ^ w.mult) =
      ∏ φ : K →+* ℂ, ⨆ i, ‖φ (x i)‖ := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk
    (fun φ : K →+* ℂ => ⨆ i, ‖φ (x i)‖)]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← InfinitePlace.card_filter_mk_eq, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun φ hφ => ?_
  rw [← (Finset.mem_filter.mp hφ).2]
  rfl

variable [Algebra K L]

open scoped Classical in
private theorem extensions (ψ : K →+* ℂ) :
    Fintype.card {φ : L →+* ℂ // φ.comp (algebraMap K L) = ψ} = finrank K L := by
  let _ : Algebra K ℂ := ψ.toAlgebra
  let e : {φ : L →+* ℂ // φ.comp (algebraMap K L) = ψ} ≃ (L →ₐ[K] ℂ) :=
    { toFun := fun φ => { φ.val with commutes' := fun x => DFunLike.congr_fun φ.prop x }
      invFun := fun f => ⟨f.toRingHom, RingHom.ext fun x => f.commutes x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (AlgHom.card K L ℂ)

variable (L) in
theorem arch_baseChange (x : ι → K) :
    (∏ w : InfinitePlace L, (⨆ i, w (algebraMap K L (x i))) ^ w.mult) =
      (∏ w : InfinitePlace K, (⨆ i, w (x i)) ^ w.mult) ^ finrank K L := by
  classical
  rw [arch_prod, arch_prod, ← Finset.prod_pow,
    ← Finset.prod_fiberwise Finset.univ (fun φ : L →+* ℂ => φ.comp (algebraMap K L))
      (fun φ => ⨆ i, ‖φ (algebraMap K L (x i))‖)]
  refine Finset.prod_congr rfl fun ψ _ => ?_
  rw [← extensions (L := L) ψ, Fintype.card_subtype, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun φ hφ => ?_
  rw [← (Finset.mem_filter.mp hφ).2]
  rfl

variable [Finite ι]
variable (L) in
theorem finite_baseChange {x : ι → 𝓞 K} (hx : x ≠ 0) :
    (∏ᶠ w : FinitePlace L, ⨆ i, w (algebraMap K L (x i))) =
      (∏ᶠ w : FinitePlace K, ⨆ i, w (x i)) ^ finrank K L := by
  let y : ι → 𝓞 L := fun i => algebraMap (𝓞 K) (𝓞 L) (x i)
  have hy : y ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    apply Function.ne_iff.mpr
    refine ⟨i, ?_⟩
    intro he
    have hh : algebraMap K L (x i : K) = 0 := congrArg (fun a : 𝓞 L => (a : L)) he
    exact hi (Subtype.ext ((map_eq_zero_iff _ (algebraMap K L).injective).mp hh))
  have a := NumberField.absNorm_mul_finprod_finitePlace_eq_one hx
  have b := NumberField.absNorm_mul_finprod_finitePlace_eq_one hy
  have eq : Ideal.span (Set.range y) = (Ideal.span (Set.range x)).map
      (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [eq, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L,
    Nat.cast_pow] at b
  have c := congrArg (· ^ finrank K L) a
  rw [mul_pow, one_pow] at c
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one b) (b.trans c.symm)

variable (L) in
theorem mulHeight_baseChange (x : ι → K) :
    Height.mulHeight (fun i => algebraMap K L (x i)) =
      Height.mulHeight x ^ finrank K L := by
  by_cases hx : x = 0
  · subst x
    simp [show (fun _ : ι => (0 : L)) = 0 from rfl]
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 K)⁰ x
  choose z hz using hb
  let c := algebraMap (𝓞 K) K b.val
  have hc : c ≠ 0 := by
    exact (IsFractionRing.injective (𝓞 K) K).ne (nonZeroDivisors.ne_zero b.prop) |>.trans_eq
      (map_zero _)
  have hz' : (fun i => (z i : K)) = c • x := by
    funext i
    exact (hz i).trans (Algebra.smul_def b.val (x i))
  have hzx : (fun i => (z i : K)) ≠ 0 := by rw [hz']; exact smul_ne_zero hc hx
  have hzy : (fun i => algebraMap K L (z i : K)) ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hzx
    exact Function.ne_iff.mpr ⟨i,(map_ne_zero_iff _ (algebraMap K L).injective).mpr hi⟩
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hzx (by ext; simp)
  have hzl : (fun i => algebraMap K L (z i : K)) =
      algebraMap K L c • (fun i => algebraMap K L (x i)) := by
    funext i
    rw [show (z i : K) = c * x i from congrFun hz' i, map_mul]
    rfl
  rw [← Height.mulHeight_smul_eq_mulHeight x hc,
    ← Height.mulHeight_smul_eq_mulHeight (fun i => algebraMap K L (x i)) ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hc),
    ← hz', ← hzl, NumberField.mulHeight_eq hzx, NumberField.mulHeight_eq hzy,
    arch_baseChange L, finite_baseChange L hz0, mul_pow]

def normalizedHeight (x : ι → K) : ℝ := Height.logHeight x / finrank ℚ K

variable (L) in
theorem normalizedHeight_baseChange (x : ι → K) :
    normalizedHeight (fun i => algebraMap K L (x i)) = normalizedHeight x := by
  have hn : 0 < finrank K L := Module.finrank_pos
  have hk : 0 < finrank ℚ K := Module.finrank_pos
  unfold normalizedHeight Height.logHeight
  rw [mulHeight_baseChange, Real.log_pow, ← Module.finrank_mul_finrank ℚ K L, Nat.cast_mul]
  field_simp
end
end Bogomolov
