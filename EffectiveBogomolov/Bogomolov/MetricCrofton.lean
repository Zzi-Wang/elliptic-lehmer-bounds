import Bogomolov.MetricProductVolume

/-! Crofton mass on a full period cell. Removing a proper algebraic
chart boundary changes neither the Lebesgue integral nor the mixed
Jacobian integral. This identifies the precise scalar on the
incidence side of the degree computation. -/

open MeasureTheory Set Module MvPolynomial
open scoped ENNReal ContDiff
namespace Bogomolov
noncomputable section

variable {I A J ι κ : Type*} [Fintype I] [DecidableEq I]
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    [AddCommGroup A] {P : A → I → ℂ} {m d : ℕ}
    (H : PolarizedModel P) (Q : QuarticLift I ℂ m) (p : J → MvPolynomial I ℂ)
    (e : polarizationSpace H ≃ₗ[ℂ] (ι → ℂ)) (r : Option κ ≃ J)
    (hp : ∀ j, (p j).IsHomogeneous d)
    (h₀ : ∃ a : A, eval (P a) (p (r none)) ≠ 0)

def fsChartCell := geoCell H (e.restrictScalars ℝ) ∩
  {x | eval (P (geoUniform H (e.restrictScalars ℝ) x)) (p (r none)) ≠ 0}

omit [DecidableEq ι] [Fintype κ] in
include hp in
theorem fsChartCell_measurable : MeasurableSet (fsChartCell H p e r) := by
  let _ := geoTopology H.toKummerPresentation
  exact (geoCell_measurable H _).inter
    (((geo_basic_open H.toKummerPresentation (hp (r none))).preimage
      (geoUniform_continuous H (e.restrictScalars ℝ))).measurableSet)

omit [DecidableEq ι] [Fintype κ] in
include hp h₀ in
theorem fsChartCell_full :
    volume.restrict (fsChartCell H p e r) = volume.restrict (geoCell H (e.restrictScalars ℝ)) := by
  let S := {a | eval (P a) (p (r none)) = 0}
  have hS : @IsClosed _ (zariski P) S := by
    let _ := zariski P
    rw [← isOpen_compl_iff]
    exact basic_open P (hp _)
  have hn : S ≠ Set.univ := by
    obtain ⟨a,ha⟩ := h₀
    intro h
    exact ha (show a ∈ S by rw [h]; trivial)
  have he : ∀ᵐ x ∂volume, geoUniform H (e.restrictScalars ℝ) x ∉ S := by
    rw [ae_iff]
    simp only [not_not]
    exact metric_bad_null H e hS hn
  apply Measure.restrict_congr_set
  filter_upwards [he] with x hx
  exact and_iff_left hx

variable [Fintype J]
    (hn : ∀ a, formsEval p (P a) ≠ 0) (hQ : Q.represents P)
    (he : ∀ u v, hermPair (e u) (e v) = metricHermitian H Q u v)

include hp h₀ hn he

theorem metric_crofton_system (hQ : Q.represents P) :
    let φ := fsAffineChart H p e r
    let S := fsChartCell H p e r
    (∫⁻ b : ι → κ → ℂ, ∫⁻ a, multiplicityAt (cutValue φ b) S a * affineWeight b a) =
      ENNReal.ofReal ((Fintype.card ι).factorial * (d:ℝ)^(Fintype.card ι) *
        metricPeriodVolume H Q hQ) := by
  let S := fsChartCell H p e r
  let φ := fsAffineChart H p e r
  have hs := fsChartCell_measurable H p e r hp
  have hf (x) (hx : x ∈ S) : ContDiffAt ℂ 1 φ x :=
    (fsAffineChart_analytic H p e r hp hx.2).contDiffAt
  have h : (∫⁻ x in S, ENNReal.ofReal (fsDensity (φ x) (frameColumns φ x))) =
      ∫⁻ x in S, ENNReal.ofReal (fsAffineDensity H Q p e d x) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hs] with x hx
    exact congrArg ENNReal.ofReal (fsAffineDensity_eq H Q p e r hp hn hQ he hx.2).symm
  refine (affine_crofton φ S hs hf).trans (h.trans ?_)
  unfold S
  rw [fsChartCell_full H p e r hp h₀,fsAffineDensity_lintegral H Q p e hp hn hQ he,
    metric_pi_normalization H Q e hQ he]


omit hp h₀ hn in
theorem metric_crofton_coordinate (hQ : Q.represents P)
    (i : I) (hi : ∃ a : A, P a i ≠ 0) :
    let z := fun x => P (geoUniform H (e.restrictScalars ℝ) x)
    let φ := fun x (k : {k : I // k ≠ i}) => z x k.val / z x i
    let S := geoCell H (e.restrictScalars ℝ) ∩ {x | z x i ≠ 0}
    (∫⁻ b : ι → {k : I // k ≠ i} → ℂ,
      ∫⁻ a, multiplicityAt (cutValue φ b) S a * affineWeight b a) =
      ENNReal.ofReal ((Fintype.card ι).factorial * metricPeriodVolume H Q hQ) := by
  let F := fun x => P (geoUniform H (e.restrictScalars ℝ) x)
  let R := (X : I → MvPolynomial I ℂ)
  let r := Equiv.optionSubtypeNe i
  have hX (x : I → ℂ) : formsEval R x = x := funext fun j => eval_X j
  have hne (a : A) : formsEval R (P a) ≠ 0 := (hX _).symm ▸ H.nonzero a
  have h₀' : ∃ a : A, eval (P a) (R (r none)) ≠ 0 := by
    obtain ⟨a,ha⟩ := hi
    exact ⟨a,by change eval (P a) (X i) ≠ 0; rw [eval_X]; exact ha⟩
  have hφ : fsAffineChart H R e r =
      fun x (k : {k : I // k ≠ i}) => F x k.val / F x i := by
    funext x k
    rw [fsAffineChart,hX]
    rfl
  have hS : fsChartCell H R e r = geoCell H (e.restrictScalars ℝ) ∩ {x | F x i ≠ 0} := by
    apply congrArg (fun S : Set (ι → ℂ) => geoCell H (e.restrictScalars ℝ) ∩ S)
    ext x
    change eval (F x) (X i) ≠ 0 ↔ F x i ≠ 0
    rw [eval_X]
  have h := metric_crofton_system H Q R e r (fun j => isHomogeneous_X _ j) h₀' hne he hQ
  dsimp only at h
  rw [hφ,hS,Nat.cast_one,one_pow,mul_one] at h
  exact h

end
end Bogomolov
