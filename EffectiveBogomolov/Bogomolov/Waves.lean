import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Real finite Fourier polynomials on a flat torus. The frequencies
are in the dual lattice with angular rather than cyclic normalization. -/
open Real MeasureTheory
open scoped RealInnerProductSpace ContDiff
namespace Bogomolov
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Γ : AddSubgroup E} {f g : E → ℝ} {k l : E}

def Frequency (Γ : AddSubgroup E) (k : E) : Prop :=
  ∀ x ∈ Γ, ∃ n : ℤ, ⟪k,x⟫ = n * (2*π)

theorem Frequency.add (hk : Frequency Γ k) (hl : Frequency Γ l) :
    Frequency Γ (k+l) := by
  intro x hx
  obtain ⟨m,hm⟩ := hk x hx
  obtain ⟨n,hn⟩ := hl x hx
  exact ⟨m+n,by rw [inner_add_left,hm,hn,Int.cast_add,add_mul]⟩

theorem Frequency.sub (hk : Frequency Γ k) (hl : Frequency Γ l) :
    Frequency Γ (k-l) := by
  intro x hx
  obtain ⟨m,hm⟩ := hk x hx
  obtain ⟨n,hn⟩ := hl x hx
  exact ⟨m-n,by rw [inner_sub_left,hm,hn,Int.cast_sub,sub_mul]⟩

def wave (k : E) (a : ℝ) (x : E) := cos (⟪k,x⟫ + a)

inductive Trig (Γ : AddSubgroup E) : (E → ℝ) → Prop
  | mode {k : E} (hk : Frequency Γ k) (a : ℝ) : Trig Γ (wave k a)
  | add {f g : E → ℝ} (hf : Trig Γ f) (hg : Trig Γ g) : Trig Γ (fun x => f x + g x)
  | scale (c : ℝ) {f : E → ℝ} (hf : Trig Γ f) : Trig Γ (fun x => c*f x)

theorem Trig.const (Γ : AddSubgroup E) (c : ℝ) : Trig Γ (fun _ => c) := by
  have h : Frequency Γ 0 := fun _ _ => ⟨0,by simp⟩
  simpa [wave] using Trig.scale c (Trig.mode h 0)

theorem Trig.periodic (h : Trig Γ f) {y : E} (hy : y ∈ Γ) (x : E) :
    f (y+x) = f x := by
  induction h with
  | mode hk a =>
    obtain ⟨n,hn⟩ := hk y hy
    rw [wave,wave,inner_add_right,hn,add_assoc,add_comm,cos_add_int_mul_two_pi]
  | add _ _ ih ig => simp only [ih,ig]
  | scale _ _ ih => simp only [ih]

theorem Trig.smooth (h : Trig Γ f) : ContDiff ℝ ∞ f := by
  induction h with
  | @mode k hk a => exact (((innerSL ℝ k).contDiff).add contDiff_const).cos
  | add _ _ ih ig => exact ih.add ig
  | scale _ _ ih => exact contDiff_const.mul ih

theorem Trig.diff (h : Trig Γ f) : Differentiable ℝ f :=
  h.smooth.differentiable (by simp)

theorem Trig.bounded (h : Trig Γ f) : ∃ B : ℝ, ∀ x, |f x| ≤ B := by
  induction h with
  | mode hk a => exact ⟨1,fun _ => abs_cos_le_one _⟩
  | add _ _ ih ig =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨D,hD⟩ := ig
    exact ⟨B+D,fun x => (abs_add_le ..).trans (add_le_add (hB x) (hD x))⟩
  | scale c _ ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨|c| * B,fun x => ?_⟩
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _)

theorem Trig.mul_mode (hf : Trig Γ f) (hk : Frequency Γ k) (a : ℝ) :
    Trig Γ (fun x => f x * wave k a x) := by
  induction hf with
  | @mode l hl b =>
    have he : (fun x => wave l b x * wave k a x) =
        fun x => (1/2:ℝ)*(wave (l+k) (b+a) x + wave (l-k) (b-a) x) := by
      funext x
      unfold wave
      rw [inner_add_left,inner_sub_left,add_add_add_comm,
        show ⟪l,x⟫-⟪k,x⟫+(b-a) = (⟪l,x⟫+b)-(⟪k,x⟫+a) by ring,
        cos_add (⟪l,x⟫+b) (⟪k,x⟫+a),cos_sub]
      ring
    rw [he]
    exact Trig.scale _ ((Trig.mode (hl.add hk) _).add (Trig.mode (hl.sub hk) _))
  | add _ _ ih ig =>
    simp_rw [add_mul]
    exact ih.add ig
  | scale c _ ih =>
    simp_rw [mul_assoc]
    exact ih.scale c

theorem Trig.mul (hf : Trig Γ f) (hg : Trig Γ g) : Trig Γ (fun x => f x * g x) := by
  induction hg with
  | mode hk a => exact hf.mul_mode hk a
  | add _ _ ih ig =>
    simp_rw [mul_add]
    exact ih.add ig
  | scale c _ ih =>
    simp_rw [mul_left_comm (f _) c]
    exact ih.scale c

def direction (v : E) (f : E → ℝ) (x : E) := fderiv ℝ f x v

theorem direction_wave (v k : E) (a : ℝ) :
    direction v (wave k a) = fun x => ⟪k,v⟫ * wave k (a+π/2) x := by
  funext x
  have he := (((innerSL ℝ k).hasFDerivAt (x := x)).add_const a).cos.fderiv
  unfold direction wave
  rw [show fderiv ℝ (fun x => cos (⟪k,x⟫+a)) x = _ from he]
  change (-sin (⟪k,x⟫ + a)) * ⟪k,v⟫ = _
  rw [← add_assoc,cos_add_pi_div_two,mul_comm]

theorem direction_add (hf : Trig Γ f) (hg : Trig Γ g) (v : E) :
    direction v (fun x => f x + g x) = fun x => direction v f x + direction v g x := by
  funext x
  unfold direction
  rw [fderiv_fun_add (hf.diff x) (hg.diff x)]
  rfl

theorem direction_scale (hf : Trig Γ f) (v : E) (c : ℝ) :
    direction v (fun x => c*f x) = fun x => c*direction v f x := by
  funext x
  unfold direction
  rw [fderiv_const_mul (hf.diff x)]
  rfl

theorem Trig.direction (hf : Trig Γ f) (v : E) : Trig Γ (Bogomolov.direction v f) := by
  induction hf with
  | mode hk a => rw [direction_wave]; exact Trig.scale _ (Trig.mode hk _)
  | add hf hg ih ig => rw [direction_add hf hg]; exact ih.add ig
  | scale c hf ih => rw [direction_scale hf]; exact ih.scale c

theorem Trig.integrable_comp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [MeasurableSpace E] [BorelSpace E]
    (hf : Trig Γ f) {p : X → E} (hp : Measurable p) : Integrable (fun x => f (p x)) μ := by
  obtain ⟨B,hB⟩ := hf.bounded
  exact Integrable.of_bound (hf.smooth.continuous.measurable.comp hp).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs];exact hB _)

end
end Bogomolov
