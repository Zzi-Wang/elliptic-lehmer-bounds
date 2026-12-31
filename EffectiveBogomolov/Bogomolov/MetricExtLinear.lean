import Bogomolov.SelfProduct
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Linear extension of intersection numbers from a family of generators.
The second family is reserved for vertical perturbations. Positivity on
the original nef classes is preserved without making a positivity claim
about any perturbation. -/

namespace Bogomolov
noncomputable section

variable {A B L : Type*} [AddCommGroup L] [Module ℝ L]

def metricGenerator (a : A) : A →₀ ℝ := Finsupp.single a 1

def metricBilinear (g : A → A → ℝ) : (A →₀ ℝ) →ₗ[ℝ] (A →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun a => Finsupp.linearCombination ℝ (g a)

def metricTrilinear (t : A → A → A → ℝ) :
    (A →₀ ℝ) →ₗ[ℝ] (A →₀ ℝ) →ₗ[ℝ] (A →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun a => metricBilinear (t a)

theorem metricBilinear_generator (g : A → A → ℝ) (a b : A) :
    metricBilinear g (metricGenerator a) (metricGenerator b) = g a b := by
  simp only [metricBilinear,metricGenerator,Finsupp.linearCombination_single,one_smul]

theorem metricTrilinear_generator (t : A → A → A → ℝ) (a b c : A) :
    metricTrilinear t (metricGenerator a) (metricGenerator b) (metricGenerator c) = t a b c := by
  simp only [metricTrilinear,metricBilinear,metricGenerator,Finsupp.linearCombination_single,one_smul]

theorem metricTrilinear_symm (t : A → A → A → ℝ) (ht : ∀ a b c, t a b c = t b a c)
    (x y z : A →₀ ℝ) : metricTrilinear t x y z = metricTrilinear t y x z := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simp only [map_add,LinearMap.add_apply,hc,hd]
    | single b s =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add c d hc hd => simp only [map_add,hc,hd]
      | single c w =>
        simp only [metricTrilinear,metricBilinear,Finsupp.linearCombination_single,
          LinearMap.smul_apply,smul_eq_mul]
        rw [ht a b c,mul_left_comm]

theorem metricTrilinear_swap (t : A → A → A → ℝ) (ht : ∀ a b c, t a b c = t a c b)
    (x y z : A →₀ ℝ) : metricTrilinear t x y z = metricTrilinear t x z y := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simp only [map_add,LinearMap.add_apply,hc,hd]
    | single b s =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add c d hc hd => simp only [map_add,LinearMap.add_apply,hc,hd]
      | single c w =>
        simp only [metricTrilinear,metricBilinear,Finsupp.linearCombination_single,
          LinearMap.smul_apply,smul_eq_mul]
        rw [ht a b c,mul_left_comm s]

abbrev MetricSpan (A B : Type*) := (A ⊕ B) →₀ ℝ

def metricHoriz (a : A) : MetricSpan A B := metricGenerator (Sum.inl a)

def metricVert (b : B) : MetricSpan A B := metricGenerator (Sum.inr b)

def metricErase : MetricSpan A B →ₗ[ℝ] MetricSpan A B :=
  Finsupp.linearCombination ℝ (Sum.elim metricHoriz (fun _ => 0))

def metricForget (l : A → L) : MetricSpan A B →ₗ[ℝ] L :=
  Finsupp.linearCombination ℝ (Sum.elim l (fun _ => 0))

theorem metricErase_horiz (a : A) :
    metricErase (metricHoriz a : MetricSpan A B) = metricHoriz a := by
  rw [metricErase,metricHoriz,metricGenerator,Finsupp.linearCombination_single,one_smul]
  rfl

theorem metricErase_vert (b : B) :
    metricErase (metricVert b : MetricSpan A B) = 0 := by
  rw [metricErase,metricVert,metricGenerator,Finsupp.linearCombination_single,one_smul]
  rfl

theorem metricForget_horiz (l : A → L) (a : A) :
    metricForget l (metricHoriz a : MetricSpan A B) = l a := by
  rw [metricForget,metricHoriz,metricGenerator,Finsupp.linearCombination_single,one_smul]
  rfl

theorem metricForget_vert (l : A → L) (b : B) :
    metricForget l (metricVert b) = 0 := by
  rw [metricForget,metricVert,metricGenerator,Finsupp.linearCombination_single,one_smul]
  rfl

variable (H : TripleForm L) (l : A → L)

theorem metric_horizontal_restriction
    (t : A ⊕ B → A ⊕ B → A ⊕ B → ℝ)
    (ht : ∀ a b c, t (.inl a) (.inl b) (.inl c) = H.ar (l a) (l b) (l c))
    (x y z : MetricSpan A B) :
    metricTrilinear t (metricErase x) (metricErase y) (metricErase z) =
      H.ar (metricForget l x) (metricForget l y) (metricForget l z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | single a r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simp only [map_add,LinearMap.add_apply,hc,hd]
    | single b s =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add c d hc hd => simp only [map_add,hc,hd]
      | single c w =>
        cases a <;> cases b <;> cases c <;>
          simp [metricErase,metricForget,Finsupp.linearCombination_single,
            metricHoriz,map_smul,metricTrilinear_generator,ht]

def metricTripleExtension (g : A ⊕ B → A ⊕ B → ℝ) (t : A ⊕ B → A ⊕ B → A ⊕ B → ℝ)
    (ht : ∀ a b c, t (.inl a) (.inl b) (.inl c) = H.ar (l a) (l b) (l c))
    (hs : ∀ a b c, t a b c = t b a c) (hu : ∀ a b c, t a b c = t a c b) :
    TripleForm (MetricSpan A B) where
  ar := metricTrilinear t
  geo := metricBilinear g
  sym := metricTrilinear_symm t hs
  swap := metricTrilinear_swap t hu
  nef x := metricErase x = x ∧ H.nef (metricForget l x)
  positive := by
    intro x y z hx hy hz
    have h := metric_horizontal_restriction H l t ht x y z
    rw [hx.1,hy.1,hz.1] at h
    rw [h]
    exact H.positive _ _ _ hx.2 hy.2 hz.2


theorem metricBilinear_vertical_zero (g : A ⊕ B → A ⊕ B → ℝ)
    (hg : ∀ b a, g (.inr b) a = 0) (b : B) (x : MetricSpan A B) :
    metricBilinear g (metricVert b) x = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add,hc,hd,add_zero]
  | single a r => simp [metricBilinear,metricVert,metricGenerator,hg]

end
end Bogomolov
