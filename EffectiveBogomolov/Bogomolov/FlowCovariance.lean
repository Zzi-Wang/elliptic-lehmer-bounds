import Bogomolov.TangentEnergy
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! From periodic stationarity to the time integral of the centred covariance. -/
namespace Bogomolov
open MeasureTheory Module Real Set Filter Topology
open scoped RealInnerProductSpace
noncomputable section
variable {E X ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [Fintype κ] (b : OrthonormalBasis ι ℝ E)
    {Γ : AddSubgroup E} {f g : E → ℝ}
    [MeasurableSpace X] (ρ : Measure X) (p : X → E) (T : X → κ → E)

def entryCov (i j : ι) (f : E → ℝ) :=
  pairing b ρ p T i j (centred ρ p (hess b f i j))

theorem entryCov_scale (hf : Trig Γ f) (i j : ι) (c : ℝ) :
    entryCov b ρ p T i j (fun x => c*f x) = c*entryCov b ρ p T i j f := by
  unfold entryCov pairing centred
  simp only [hess_scale b hf, integral_const_mul,← mul_sub,
    mul_left_comm (projection b T i j _) c]

variable [IsProbabilityMeasure ρ] [MeasurableSpace E] [BorelSpace E]

theorem entryCov_add (hp : Measurable p) (hT : ∀ k, Measurable fun x => T x k)
    (ho : ∀ᵐ x ∂ρ, Orthonormal ℝ (T x)) (hf : Trig Γ f) (hg : Trig Γ g) (i j : ι) :
    entryCov b ρ p T i j (fun x => f x + g x) =
      entryCov b ρ p T i j f + entryCov b ρ p T i j g := by
  unfold entryCov
  rw [pairing_centred b ρ p hp hT ho ((hf.add hg).hess b i j),
    pairing_centred b ρ p hp hT ho (hf.hess b i j),
    pairing_centred b ρ p hp hT ho (hg.hess b i j)]
  unfold pairing
  simp only [hess_add b hf hg,mul_add,
    integral_add (projection_pair_integrable b hp hT ho (hf.hess b i j) i j)
      (projection_pair_integrable b hp hT ho (hg.hess b i j) i j),
    integral_add ((hf.hess b i j).integrable_comp (μ := ρ) hp)
      ((hg.hess b i j).integrable_comp (μ := ρ) hp)]
  ring

variable [FiniteDimensional ℝ E] {q : ι → ℝ}

theorem cov_integrable (hp : Measurable p) (hT : ∀ k, Measurable fun x => T x k)
    (ho : ∀ᵐ x ∂ρ, Orthonormal ℝ (T x)) (hq : ∀ i, 0 < q i)
    (hf : Trig Γ f) (R : ℝ) (i j : ι) :
    IntegrableOn (fun s => entryCov b ρ p T i j (evolve b q R s f)) (Ioi (0:ℝ)) := by
  induction hf with
  | @mode k hk a =>
    by_cases hn : k = 0
    · subst k
      refine (integrableOn_congr_fun (g := fun _ => (0:ℝ)) ?_ measurableSet_Ioi).mpr
        (integrable_zero ..)
      intro s hs
      dsimp only
      rw [evolve_mode b hq R (show 0 < s from hs).le,entryCov_scale b ρ p T (Trig.mode hk a)]
      simp [entryCov,hess_mode b hk,pairing,centred]
    · have h := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (energy_pos b hq hn)) 0
      have hi := (Integrable.const_mul h (Real.exp (-(R^2*‖k‖^2)))).mul_const
        (entryCov b ρ p T i j (wave k a))
      refine hi.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [evolve_mode b hq R (show 0 < s from hs).le,entryCov_scale b ρ p T (Trig.mode hk a),
        ← Real.exp_add]
      congr 2
      ring
  | add hf hg ih ig =>
    unfold evolve at *
    simp_rw [blur_add _ hf hg,entryCov_add b ρ p T hp hT ho (hf.blur _) (hg.blur _)]
    exact Integrable.add ih ig
  | scale c hf ih =>
    unfold evolve at *
    simp_rw [blur_scale,entryCov_scale b ρ p T (hf.blur _)]
    exact Integrable.const_mul ih c

variable [DecidableEq ι]

def MeanDiagonal (q : ι → ℝ) : Prop :=
  ∀ i j, (∫ x, projection b T i j x ∂ρ) = if i = j then q i else 0

omit [FiniteDimensional ℝ E] [IsProbabilityMeasure ρ] [MeasurableSpace E] [BorelSpace E] in
theorem MeanDiagonal.diag (h : MeanDiagonal b ρ T q) (i : ι) :
    (∫ x, projection b T i i x ∂ρ) = q i := by rw [h i i,ite_eq_left rfl]

omit [FiniteDimensional ℝ E] in
theorem generator_cov_identity (hst : TorusStationary Γ ρ p T)
    (hp : Measurable p) (hT : ∀ k, Measurable fun x => T x k)
    (ho : ∀ᵐ x ∂ρ, Orthonormal ℝ (T x)) (hmean : MeanDiagonal b ρ T q)
    (hf : Trig Γ f) :
    (∫ x, generator b q f (p x) ∂ρ) = -∑ i, ∑ j, entryCov b ρ p T i j f := by
  have hrow (i : ι) : (∑ j, entryCov b ρ p T i j f) =
      -(q i * ∫ x, hess b f i i (p x) ∂ρ) := by
    have hcol : (∑ j, pairing b ρ p T i j (hess b f i j)) = 0 :=
      hst.column b hp hT ho hf i
    simp only [entryCov,pairing_centred b ρ p hp hT ho (hf.hess b i _),
      hmean i,Finset.sum_sub_distrib,hcol,zero_sub,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]
  unfold generator
  rw [integral_finsetSum _ (fun i _ =>
    ((hf.hess b i i).integrable_comp (μ := ρ) hp).const_mul _)]
  simp only [integral_const_mul,hrow,Finset.sum_neg_distrib,neg_neg]

theorem flow_identity [Countable Γ] {D : Set E} (hD : IsAddFundamentalDomain Γ D volume)
    (hv : 0 < volume.real D) (hst : TorusStationary Γ ρ p T)
    (hp : Measurable p) (hT : ∀ k, Measurable fun x => T x k)
    (ho : ∀ᵐ x ∂ρ, Orthonormal ℝ (T x)) (hq : ∀ i, 0 < q i)
    (hmean : MeanDiagonal b ρ T q) (hf : Trig Γ f) {R : ℝ} (hR : 0 < R) :
    heatAverage ρ p R f - cellAverage D f =
      ∑ i, ∑ j, ∫ s in Ioi (0:ℝ), entryCov b ρ p T i j (evolve b q R s f) := by
  let C (i j : ι) (s : ℝ) := entryCov b ρ p T i j (evolve b q R s f)
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  have hi (i j : ι) : Integrable (C i j) ν := cov_integrable b ρ p T hp hT ho hq hf R i j
  have hs (i : ι) : Integrable (fun s => ∑ j, C i j s) ν :=
    integrable_finsetSum _ fun j _ => hi i j
  have ha : Integrable (fun s => ∑ i, ∑ j, C i j s) ν :=
    integrable_finsetSum _ fun i _ => hs i
  have hd (s : ℝ) (h : s ∈ Ioi 0) : HasDerivAt (pathMean b ρ p q R f)
      (-(∑ i, ∑ j, C i j s)) s := by
    have h' := pathMean_derivative b ρ p hp hq R hf (show 0 < s from h)
    rw [generator_cov_identity b ρ p T hst hp hT ho hmean (hf.evolve b q R s)] at h'
    exact h'
  have ht := integral_Ioi_of_hasDerivAt_of_tendsto (pathMean_initial b ρ p hp hq R hf)
    hd ha.neg (pathMean_limit b ρ p hD hv hp hq R hf)
  rw [pathMean_zero b ρ p hp q hR hf,integral_neg,
    integral_finsetSum _ (fun i _ => hs i)] at ht
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j)] at ht
  rw [← neg_sub,← ht,neg_neg]

end
end Bogomolov
