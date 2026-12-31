import Bogomolov.MetricMinimum
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A degree-one section with a strict peak. Maximizing the sum of the
squared coordinate norms gives a vector whose Hermitian linear form
attains its norm at exactly one projective point. -/

open MvPolynomial InnerProductSpace Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
namespace Bogomolov
noncomputable section

variable {I A : Type*} [Fintype I] [AddCommGroup A] {P : A → I → ℂ}
    {m : ℕ} (H : PolarizedModel P) (Q : QuarticLift I ℂ m)

def metricVector (x : I → ℂ) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 ((Q.weight complexValue x : ℂ) • x)

theorem metricVector_ne {x : I → ℂ} (hx : x ≠ 0) : metricVector Q x ≠ 0 := by
  have hw : (Q.weight complexValue x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Q.weight_pos _ _).ne'
  intro h
  exact smul_ne_zero hw hx (congrArg WithLp.ofLp h)

theorem metricVector_coord (x : I → ℂ) (i : I) :
    ‖metricVector Q x i‖ = ‖x i‖ * Q.weight complexValue x := by
  change ‖(Q.weight complexValue x : ℂ) * x i‖ = _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Q.weight_pos _ _),mul_comm]

def metricLinearSection (u : EuclideanSpace ℂ I) : MvPolynomial I ℂ :=
  ∑ i, C (conj (u i)) * X i

theorem metricLinearSection_homogeneous (u : EuclideanSpace ℂ I) :
    (metricLinearSection u).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun _ _ => isHomogeneous_C_mul_X ..)

theorem metricVector_inner (u : EuclideanSpace ℂ I) (x : I → ℂ) :
    ⟪u,metricVector Q x⟫_ℂ = (Q.weight complexValue x:ℂ) * eval x (metricLinearSection u) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [metricLinearSection,dotProduct,map_sum,map_mul,eval_C,eval_X,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (Q.weight complexValue x:ℂ) * x i * conj (u i) = _
  ring

include H in
theorem metricVector_separates {a b : A} {c : ℂ} (hc : c ≠ 0)
    (he : metricVector Q (P b) = c • metricVector Q (P a)) : b = a := by
  have ha : (Q.weight complexValue (P a) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Q.weight_pos _ _).ne'
  have hb : (Q.weight complexValue (P b) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Q.weight_pos _ _).ne'
  have h : (Q.weight complexValue (P b):ℂ) • P b =
      c • ((Q.weight complexValue (P a):ℂ) • P a) := congrArg WithLp.ofLp he
  exact H.separates _ _ _ (mul_ne_zero (inv_ne_zero hb) (mul_ne_zero hc ha))
    (by rw [mul_smul,mul_smul,← h,inv_smul_smul₀ hb])

variable (hQ : Q.represents P)
include hQ

theorem metricVector_mass_continuous :
    let _ := geoTopology H.toKummerPresentation
    Continuous (fun a => ‖metricVector Q (P a)‖ ^ 2) := by
  let _ := geoTopology H.toKummerPresentation
  have hc : Continuous (geoClass H.toKummerPresentation) := continuous_induced_dom
  have hl (a : A) : geoClass H.toKummerPresentation a ∈ Q.locus :=
    (Q.mk_mem_locus _).mpr (Q.valid_of_represents hQ a)
  simp_rw [EuclideanSpace.norm_sq_eq]
  refine continuous_finsetSum _ fun i _ => Continuous.pow ?_ 2
  refine ((Q.sectionNorm_continuous complexValue continuous_norm (isHomogeneous_X _ i)).comp_continuous
    hc hl).congr fun a => ?_
  rw [Function.comp_apply,geoClass,Q.sectionNorm_mk complexValue
    (isHomogeneous_X _ i) (Q.valid_of_represents hQ a),eval_X,pow_one,metricVector_coord]
  rfl

theorem metricLinearSection_value (u : EuclideanSpace ℂ I) (a : A) :
    Q.sectionNorm complexValue 1 (metricLinearSection u) (geoClass H.toKummerPresentation a) =
      ‖⟪u,metricVector Q (P a)⟫_ℂ‖ := by
  rw [geoClass,Q.sectionNorm_mk complexValue (metricLinearSection_homogeneous u)
    (Q.valid_of_represents hQ a),metricVector_inner,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Q.weight_pos _ _),pow_one,mul_comm]
  rfl

theorem metric_peak_section :
    ∃ s : MvPolynomial I ℂ, s.IsHomogeneous 1 ∧ ∃ a : A,
      0 < Q.sectionNorm complexValue 1 s (geoClass H.toKummerPresentation a) ∧
      ∀ b : A, let u := Q.sectionNorm complexValue 1 s (geoClass H.toKummerPresentation b)
               let v := Q.sectionNorm complexValue 1 s (geoClass H.toKummerPresentation a)
               u ≤ v ∧ (u = v → b = a) := by
  let _ := geoTopology H.toKummerPresentation
  have : CompactSpace A := geo_compact H
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (metricVector_mass_continuous H Q hQ).continuousOn
  let u := metricVector Q (P a)
  have hu : u ≠ 0 := metricVector_ne Q (H.nonzero a)
  have he : ‖⟪u,u⟫_ℂ‖ = ‖u‖ * ‖u‖ := by
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _),sq]
  refine ⟨metricLinearSection u,metricLinearSection_homogeneous _,a,?_,fun b => ?_⟩
  · rw [metricLinearSection_value H Q hQ]
    exact he.symm ▸ mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hu)
  · let v := metricVector Q (P b)
    have hv : ‖v‖ ≤ ‖u‖ := le_of_sq_le_sq (ha (Set.mem_univ b)) (norm_nonneg _)
    have h₁ : ‖⟪u,v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm _ _
    have h₂ : ‖u‖ * ‖v‖ ≤ ‖⟪u,u⟫_ℂ‖ :=
      (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_eq he.symm
    dsimp only
    rw [metricLinearSection_value H Q hQ,metricLinearSection_value H Q hQ]
    refine ⟨h₁.trans h₂,fun hx => ?_⟩
    obtain ⟨c,hc,hc'⟩ := (norm_inner_eq_norm_iff (𝕜 := ℂ) hu
      (metricVector_ne Q (H.nonzero b))).mp (le_antisymm h₁ (h₂.trans_eq hx.symm))
    exact metricVector_separates H Q hc hc'

end
end Bogomolov
