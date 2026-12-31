import Bogomolov.Tangent

/-! The centred real Hessian entry as an admissible arithmetic test.
The energy estimate uses only the diagonal of the averaged tangent projection. -/
namespace Bogomolov
open MeasureTheory Module Real Set
open scoped RealInnerProductSpace
noncomputable section

variable {E X ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [Fintype κ] (b : OrthonormalBasis ι ℝ E)
    {Γ : AddSubgroup E} {f : E → ℝ}
    [MeasurableSpace X] (ρ : Measure X) (p : X → E)

def centred (f : E → ℝ) (x : E) := f x - ∫ y, f (p y) ∂ρ

def pairing (T : X → κ → E) (i j : ι) (f : E → ℝ) :=
  ∫ x, projection b T i j x * f (p x) ∂ρ

theorem Trig.centred (hf : Trig Γ f) : Trig Γ (Bogomolov.centred ρ p f) := by
  unfold Bogomolov.centred
  simp only [sub_eq_add_neg]
  exact hf.add (Trig.const _ _)

theorem direction_centred (f : E → ℝ) (v : E) :
    direction v (centred ρ p f) = direction v f := by
  funext x
  unfold direction centred
  rw [fderiv_sub_const]

variable [IsProbabilityMeasure ρ]

omit [InnerProductSpace ℝ E] [NormedAddCommGroup E] in
theorem centred_bound {B : ℝ} (hb : ∀ x, |f x| ≤ B) (x : E) :
    |centred ρ p f x| ≤ 2*B := by
  have h : ‖∫ y, f (p y) ∂ρ‖ ≤ B * ρ.real univ :=
    norm_integral_le_of_norm_le_const (ae_of_all _ fun _ => by rw [Real.norm_eq_abs];exact hb _)
  rw [Real.norm_eq_abs,probReal_univ,mul_one] at h
  rw [centred,two_mul]
  exact (abs_sub _ _).trans (add_le_add (hb x) h)

variable [MeasurableSpace E] [BorelSpace E]
    {T : X → κ → E} {q : ι → ℝ}

theorem centred_integral (hp : Measurable p) (hf : Trig Γ f) :
    ∫ x, centred ρ p f (p x) ∂ρ = 0 := by
  unfold centred
  rw [integral_sub (hf.integrable_comp hp) (integrable_const _),integral_const,
    probReal_univ,one_smul,sub_self]

theorem pairing_centred (hp : Measurable p) (hT : ∀ k, Measurable fun x => T x k)
    (ho : ∀ᵐ x ∂ρ, Orthonormal ℝ (T x)) (hf : Trig Γ f) (i j : ι) :
    pairing b ρ p T i j (centred ρ p f) = pairing b ρ p T i j f -
      (∫ x, projection b T i j x ∂ρ) * (∫ y, f (p y) ∂ρ) := by
  unfold pairing centred
  simp_rw [mul_sub]
  rw [integral_sub (projection_pair_integrable b hp hT ho hf i j)
    ((projection_integrable b hT ho i j).mul_const _), integral_mul_const]

include b in
theorem tangent_measurable (hp : Measurable p)
    (hT : ∀ k, Measurable fun x => T x k) (hf : Trig Γ f) :
    Measurable (tangentSq T p f) := by
  have hm (k : κ) : Measurable (fun x => direction (T x k) f (p x)) := by
    have he (x : X) := expand_direction b (T x k) f (p x)
    simp_rw [he]
    exact Finset.measurable_sum _ fun j _ => ((innerSL ℝ (b j)).continuous.measurable.comp (hT k)).mul
      ((hf.direction (b j)).smooth.continuous.measurable.comp hp)
  have htm : Measurable (tangentSq T p f) :=
    Finset.measurable_sum _ fun k _ => (hm k).pow_const 2
  exact htm

omit [BorelSpace E] [MeasurableSpace E] [IsProbabilityMeasure ρ] in
theorem mean_width (hq : ∀ i, 0 < q i)
    (hdiag : ∀ i, (∫ x, projection b T i i x ∂ρ) = q i)
    (R : ℝ) {s : ℝ} (hs : 0 < s) :
    (∑ i, ∫ x, projection b T i i x / (width q R s i)^2 ∂ρ) ≤
      (Fintype.card ι : ℝ)*(1/s) := by
  let w := width q R s
  let G (i : ι) (x : X) := projection b T i i x / w i ^ 2
  have hstep (i : ι) : (∫ x, G i x ∂ρ) ≤ 1/s := by
    have hqi := hq i
    unfold G w width
    rw [integral_div,hdiag,Real.sq_sqrt (by positivity),div_le_div_iff₀ (by positivity) hs]
    nlinarith [sq_nonneg R]
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hstep i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
  exact ht

theorem energy_bound (hp : Measurable p) (hT : ∀ k, Measurable fun x => T x k)
    (ho : ∀ᵐ x ∂ρ, Orthonormal ℝ (T x))
    (hq : ∀ i, 0 < q i) (hdiag : ∀ i, (∫ x, projection b T i i x ∂ρ) = q i)
    {R s B : ℝ} (hR : 0 < R) (hs : 0 < s) (hf : Trig Γ f)
    (hb : ∀ i y, |direction (b i) f y| ≤ B / width q R s i) :
    Integrable (tangentSq T p f) ρ ∧
    (∫ x, tangentSq T p f x ∂ρ) ≤ (Fintype.card ι : ℝ)^2 * B^2 / s := by
  let n := (Fintype.card ι : ℝ)
  let w := width q R s
  have hw (i : ι) : 0 < w i := width_pos hR hs.le hq i
  let G (i : ι) (x : X) := projection b T i i x / w i ^ 2
  have ig (i : ι) (_ : i ∈ Finset.univ) : Integrable (G i) ρ :=
    (projection_integrable b hT ho i i).div_const _
  have hmaj : Integrable (fun x => n*B^2 * ∑ i, G i x) ρ :=
    (integrable_finsetSum _ ig).const_mul _
  have hb' (x : X) : tangentSq T p f x ≤ n*B^2 * ∑ i, G i x :=
    tangent_sq_bound b T p f w hw x fun i => hb i (p x)
  have htm := tangent_measurable b p hp hT hf
  have hi : Integrable (tangentSq T p f) ρ := by
    apply hmaj.mono' htm.aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ tangentSq T p f x by unfold tangentSq; positivity)]
      exact hb' x
  refine ⟨hi,(integral_mono hi hmaj hb').trans ?_⟩
  rw [integral_const_mul,integral_finsetSum _ ig]
  have ht := mean_width b ρ hq hdiag R hs
  have hh : (∑ i, ∫ x, G i x ∂ρ) ≤ n*(1/s) := ht
  exact (mul_le_mul_of_nonneg_left hh (by unfold n; positivity : 0 ≤ n*B^2)).trans
    (le_of_eq (by unfold n; ring))

variable [FiniteDimensional ℝ E]

theorem hess_centred_bound (hf : Trig Γ f) (hb : ∀ x, |f x| ≤ 1)
    (hq : ∀ i, 0 < q i) {R s : ℝ} (hR : 0 < R) (hs : 0 < s) (i j : ι) (x : E) :
    |centred ρ p (hess b (evolve b q R s f) i j) x| ≤
      2*(1/(width q R s i * width q R s j)) :=
  centred_bound ρ p (hessian_bound b hf hb hq hR hs.le i j) x

theorem hess_centred_energy (hp : Measurable p) (hT : ∀ k, Measurable fun x => T x k)
    (ho : ∀ᵐ x ∂ρ, Orthonormal ℝ (T x))
    (hq : ∀ i, 0 < q i) (hdiag : ∀ i, (∫ x, projection b T i i x ∂ρ) = q i)
    (hf : Trig Γ f) (hb : ∀ x, |f x| ≤ 1)
    {R s : ℝ} (hR : 0 < R) (hs : 0 < s) (i j : ι) :
    (∫ x, tangentSq T p (centred ρ p (hess b (evolve b q R s f) i j)) x ∂ρ) ≤
      (Fintype.card ι : ℝ)^2 * (1/(width q R s i * width q R s j))^2 / s := by
  apply (energy_bound b ρ p hp hT ho hq hdiag hR hs
    (((hf.evolve b q R s).hess b i j).centred ρ p) _).2
  intro k y
  rw [direction_centred,← div_mul_eq_div_div]
  exact third_derivative_bound b hf hb hq hR hs.le i j k y

end
end Bogomolov


