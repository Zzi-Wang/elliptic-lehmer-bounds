import Bogomolov.FlowLimit
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory ProbabilityTheory Module Real Filter Topology Set
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section
variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {Γ : AddSubgroup E} {f g : E → ℝ}

def hess (f : E → ℝ) (i j : ι) := direction (b j) (direction (b i) f)

def generator (q : ι → ℝ) (f : E → ℝ) (x : E) :=
  ∑ i, q i * hess b f i i x

theorem Trig.sum {J : Type*} (s : Finset J) (F : J → E → ℝ) (h : ∀ j, Trig Γ (F j)) :
    Trig Γ (fun x => ∑ j ∈ s, F j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Trig.const Γ 0
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h j).add ih

theorem Trig.hess (hf : Trig Γ f) (i j : ι) : Trig Γ (Bogomolov.hess b f i j) :=
  (hf.direction (b i)).direction (b j)

theorem Trig.generator (hf : Trig Γ f) (q : ι → ℝ) : Trig Γ (Bogomolov.generator b q f) :=
  Trig.sum Finset.univ (fun i x => q i * Bogomolov.hess b f i i x)
    (fun i => (hf.hess b i i).scale _)

theorem hess_add (hf : Trig Γ f) (hg : Trig Γ g) (i j : ι) :
    hess b (fun x => f x + g x) i j = fun x => hess b f i j x + hess b g i j x := by
  unfold hess
  rw [direction_add hf hg,direction_add (hf.direction _) (hg.direction _)]

theorem hess_scale (hf : Trig Γ f) (c : ℝ) (i j : ι) :
    hess b (fun x => c*f x) i j = fun x => c*hess b f i j x := by
  unfold hess
  rw [direction_scale hf,direction_scale (hf.direction _)]

theorem generator_add (hf : Trig Γ f) (hg : Trig Γ g) (q : ι → ℝ) :
    generator b q (fun x => f x + g x) = fun x => generator b q f x + generator b q g x := by
  funext x
  simp only [generator,hess_add b hf hg,mul_add,Finset.sum_add_distrib]

theorem generator_scale (hf : Trig Γ f) (q : ι → ℝ) (c : ℝ) :
    generator b q (fun x => c*f x) = fun x => c*generator b q f x := by
  funext x
  simp only [generator,hess_scale b hf,Finset.mul_sum,mul_left_comm _ c]

theorem hess_mode {k : E} (hk : Frequency Γ k) (a : ℝ) (i j : ι) :
    hess b (wave k a) i j = fun x => -(⟪b i,k⟫*⟪b j,k⟫) * wave k a x := by
  rw [hess,direction_wave,direction_scale (Trig.mode hk _),direction_wave]
  funext x
  have he : a + π / 2 + π / 2 = a + π := by ring
  simp only [wave,he,← add_assoc _ a π,Real.cos_add_pi,
    real_inner_comm k (b i),real_inner_comm k (b j)]
  ring

theorem generator_mode {k : E} (hk : Frequency Γ k) (q : ι → ℝ) (a : ℝ) :
    generator b q (wave k a) = fun x => -energy b q k * wave k a x := by
  funext x
  simp only [generator,hess_mode b hk,energy,Finset.sum_mul,neg_mul]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ] (p : X → E)

theorem pathMean_initial (hp : Measurable p) {q : ι → ℝ} (hq : ∀ i, 0 < q i)
    (R : ℝ) (hf : Trig Γ f) :
    ContinuousWithinAt (pathMean b ρ p q R f) (Ici 0) 0 := by
  induction hf with
  | @mode k hk a =>
    have hc : Continuous (fun s => exp (-(R^2*‖k‖^2+s*energy b q k)) *
        ∫ x, wave k a (p x) ∂ρ) := by fun_prop
    exact hc.continuousWithinAt.congr
      (fun s hs => pathMean_mode b ρ p hq R hs k a) (pathMean_mode b ρ p hq R le_rfl k a)
  | add hf hg ih ig => rw [pathMean_add b ρ p hp q R hf hg]; exact ih.add ig
  | scale c hf ih => rw [pathMean_scale]; exact continuousWithinAt_const.mul ih

theorem pathMean_derivative (hp : Measurable p) {q : ι → ℝ} (hq : ∀ i, 0 < q i)
    (R : ℝ) (hf : Trig Γ f) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (pathMean b ρ p q R f)
      (∫ x, generator b q (evolve b q R s f) (p x) ∂ρ) s := by
  induction hf with
  | @mode k hk a =>
    have hd := ((((hasDerivAt_id' s).mul_const (energy b q k)).const_add
      (R^2*‖k‖^2)).neg.exp).mul_const (∫ x, wave k a (p x) ∂ρ)
    have he : pathMean b ρ p q R (wave k a) =ᶠ[𝓝 s] fun t =>
        exp (-(R^2*‖k‖^2+t*energy b q k)) * ∫ x, wave k a (p x) ∂ρ :=
      (eventually_gt_nhds hs).mono fun _ ht => pathMean_mode b ρ p hq R ht.le k a
    rw [evolve_mode b hq R hs.le,generator_scale b (Trig.mode hk a),
      generator_mode b hk]
    simp only [integral_const_mul]
    convert hd.congr_of_eventuallyEq he using 1
    simp only [Pi.neg_apply,one_mul]
    ring
  | @add f g hf hg ih ig =>
    have he : evolve b q R s (fun x => f x + g x) =
        fun x => evolve b q R s f x + evolve b q R s g x := blur_add _ hf hg
    rw [pathMean_add b ρ p hp q R hf hg,he,
      generator_add b (hf.evolve b q R s) (hg.evolve b q R s)]
    have hi := ((hf.evolve b q R s).generator b q).integrable_comp (μ := ρ) hp
    have hj := ((hg.evolve b q R s).generator b q).integrable_comp (μ := ρ) hp
    simp only [integral_add hi hj]
    exact ih.add ig
  | @scale c f hf ih =>
    have he : evolve b q R s (fun x => c*f x) =
        fun x => c*evolve b q R s f x := blur_scale _ _ _
    rw [pathMean_scale,he,generator_scale b (hf.evolve b q R s)]
    simp only [integral_const_mul]
    exact ih.const_mul c

end
end Bogomolov
