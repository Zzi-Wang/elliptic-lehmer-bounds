import Bogomolov.MetricSections
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-! Extension of the metric to every completion and its valued
overfields. In particular the same finite set of bad primes works over
all valued extensions preserving the absolute value. -/

open Filter NumberField MvPolynomial Projectivization
namespace Bogomolov
noncomputable section
universe u

variable {I K L : Type*} [Fintype I] [Field K] [Field L] {m d : ℕ}
    (Q : QuarticLift I K m) (v : AbsoluteValue K ℝ)

def completedValue (v : AbsoluteValue K ℝ) : AbsoluteValue v.Completion ℝ :=
  NormedField.toAbsoluteValue _

theorem completedValue_apply (a : K) :
    completedValue v (algebraMap K v.Completion a) = v a := by
  change ‖algebraMap K v.Completion a‖ = _
  rw [AbsoluteValue.Completion.algebraMap_def,AbsoluteValue.Completion.norm_coe]
  rfl

theorem completedValue_continuous : Continuous (completedValue v) := continuous_norm

theorem nonarch_extension (hv : IsNonarchimedean v)
    (σ : K →+* L) (w : AbsoluteValue L ℝ) (hσ : ∀ a, w (σ a) = v a) :
    IsNonarchimedean w := by
  let _ := w.toNormedField
  have hn (n : ℕ) : v (n:K) ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (hv _ _).trans (max_le ih (map_one v).le)
  have : IsUltrametricDist L :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one fun n => by
      change w (n:L) ≤ 1
      rw [← map_natCast σ,hσ]
      exact hn _
  exact IsUltrametricDist.isNonarchimedean_norm

omit [Fintype I] in
theorem QuarticLift.good_map (hv : Q.good v)
    (σ : K →+* L) (w : AbsoluteValue L ℝ) (hσ : ∀ a, w (σ a) = v a) :
    (Q.map σ).good w := by
  exact ⟨nonarch_extension v hv.1 σ w hσ,fun i => (hσ _).le.trans (hv.2.1 i),
    fun i => (hσ _).le.trans (hv.2.2 i)⟩

theorem QuarticLift.green_extension (σ : K →+* L) (w : AbsoluteValue L ℝ)
    (hσ : ∀ a, w (σ a) = v a) (x : I → K) :
    (Q.map σ).green w (σ ∘ x) = Q.green v x := by
  rw [Q.green_map,show w.comp σ.injective = v from AbsoluteValue.ext hσ]

theorem QuarticLift.section_extension (σ : K →+* L) (w : AbsoluteValue L ℝ)
    (hσ : ∀ a, w (σ a) = v a) {s : MvPolynomial I K} (hs : s.IsHomogeneous d)
    {x : I → K} (hx : Q.valid x) :
    (Q.map σ).sectionNorm w d (MvPolynomial.map σ s)
      (Projectivization.mk L (σ ∘ x) ((Q.valid_map_iff σ x).mpr hx).1) =
      Q.sectionNorm v d s (Projectivization.mk K x hx.1) := by
  rw [(Q.map σ).sectionNorm_mk w (hs.map σ) ((Q.valid_map_iff σ x).mpr hx),
    Q.sectionNorm_mk v hs hx, ← MvPolynomial.map_eval,hσ,
    QuarticLift.weight,Q.green_extension v σ w hσ]
  rfl

def QuarticLift.atCompletion (Q : QuarticLift I K m) (v : AbsoluteValue K ℝ) :=
  Q.map (algebraMap K v.Completion)

theorem QuarticLift.green_completion (x : I → K) :
    (Q.atCompletion v).green (completedValue v) (algebraMap K v.Completion ∘ x) =
      Q.green v x :=
  Q.green_extension v _ _ (completedValue_apply v) x

theorem QuarticLift.section_completion {s : MvPolynomial I K} (hs : s.IsHomogeneous d)
    {x : I → K} (hx : Q.valid x) :
    let σ := algebraMap K v.Completion
    (Q.atCompletion v).sectionNorm (completedValue v) d (MvPolynomial.map σ s)
      (Projectivization.mk v.Completion (σ ∘ x) ((Q.valid_map_iff σ x).mpr hx).1) =
      Q.sectionNorm v d s (Projectivization.mk K x hx.1) :=
  Q.section_extension v _ _ (completedValue_apply v) hs hx

theorem QuarticLift.continuous_at_completion {s : MvPolynomial I v.Completion}
    (hs : s.IsHomogeneous d) :
    ContinuousOn ((Q.atCompletion v).sectionNorm (completedValue v) d s)
      (Q.atCompletion v).locus :=
  (Q.atCompletion v).sectionNorm_continuous _ (completedValue_continuous v) hs

variable [NumberField K]

theorem QuarticLift.good_on_extensions :
    ∀ᶠ w : FinitePlace K in cofinite, ∀ (E : Type u) [Field E] (σ : K →+* E)
      (t : AbsoluteValue E ℝ), (∀ a, t (σ a) = w.val a) →
      ∀ x, (Q.map σ).valid x → (Q.map σ).green t x = coordLog t x := by
  filter_upwards [Q.good_outside] with w hw
  intro E _ σ t ht x hx
  exact (Q.map σ).green_good t (Q.good_map w.val hw σ t ht) hx

theorem QuarticLift.model_on_completions :
    ∀ᶠ w : FinitePlace K in cofinite, ∀ x, (Q.atCompletion w.val).valid x →
      (Q.atCompletion w.val).weight (completedValue w.val) x =
        (coordNorm (completedValue w.val) x)⁻¹ := by
  filter_upwards [Q.good_outside] with w hw
  intro x hx
  exact (Q.atCompletion w.val).weight_good _ (Q.good_map w.val hw _ _
    (completedValue_apply w.val)) hx

end
end Bogomolov
