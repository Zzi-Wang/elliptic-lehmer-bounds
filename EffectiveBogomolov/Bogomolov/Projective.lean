import Bogomolov.Functorial
import Mathlib.NumberTheory.Height.MvPolynomial

/-! Explicit projective coordinates. The quadratic map on a Segre product
and its homogeneous inverse-ideal certificate are required on the image only.
No inequality on heights is part of these algebraic data. -/
open Height Filter Topology
namespace Bogomolov
noncomputable section
variable {A K I : Type*} [AddCommGroup A] [Field K] [Fintype I]

def segre (P : A → I → K) (x y : A) (i : I × I) := P x i.1 * P y i.2

structure AdditionEquations (P : A → I → K) where
  nonzero : ∀ x, P x ≠ 0
  p : (I × I) → MvPolynomial (I × I) K
  m : ℕ
  q : (I × I) × (I × I) → MvPolynomial (I × I) K
  quad : ∀ i, (p i).IsHomogeneous 2
  coeff : ∀ i, (q i).IsHomogeneous m
  image : ∀ x y, ∃ c : K, c ≠ 0 ∧
    (fun i => (p i).eval (segre P x y)) = c • segre P (x+y) (x-y)
  cert : ∀ x y k, ∑ i, (q (k,i)).eval (segre P x y) * (p i).eval (segre P x y)
    = (segre P x y k)^(m+2)

variable [AdmissibleAbsValues K] {P : A → I → K}

theorem AdditionEquations.approx (E : AdditionEquations P) :
    ∃ C, ApproxQuad (fun x => logHeight (P x)) C := by
  obtain ⟨U,hU⟩ := logHeight_eval_le' E.quad
  obtain ⟨L,hL⟩ := logHeight_eval_ge' (N := 2) E.coeff
  refine ⟨max U (-L), ?_⟩
  intro x y
  obtain ⟨c,hc,img⟩ := E.image x y
  have h₁ := hU (segre P x y)
  have h₂ := hL E.p (E.cert x y)
  have hs (a b : A) : logHeight (segre P a b) = logHeight (P a) + logHeight (P b) :=
    logHeight_fun_mul_eq (E.nonzero a) (E.nonzero b)
  rw [img, logHeight_smul_eq_logHeight _ hc, hs, hs] at h₁ h₂
  norm_num at h₁ h₂
  change |logHeight (P (x+y)) + logHeight (P (x-y)) -
    2 * (logHeight (P x) + logHeight (P y))| ≤ _
  rw [abs_le]
  constructor <;> linarith [le_max_left U (-L), le_max_right U (-L)]

def projectiveLimit (P : A → I → K) := tate (fun x => logHeight (P x))

theorem AdditionEquations.limit (E : AdditionEquations P) (x : A) :
    Tendsto (fun n : ℕ => (1/4:ℝ)^n * logHeight (P ((2^n : ℕ) • x)))
      atTop (𝓝 (projectiveLimit P x)) :=
  tate_limit E.approx.choose_spec x

theorem AdditionEquations.parallelogram (E : AdditionEquations P) (x y : A) :
    projectiveLimit P (x+y) + projectiveLimit P (x-y) =
    2 * (projectiveLimit P x + projectiveLimit P y) :=
  tate_parallelogram E.approx.choose_spec x y

theorem AdditionEquations.smul (E : AdditionEquations P) (x : A) (n : ℕ) :
    projectiveLimit P (n • x) = (n:ℝ)^2 * projectiveLimit P x :=
  tate_nsmul E.approx.choose_spec x n

theorem AdditionEquations.nonneg (E : AdditionEquations P) (x : A) :
    0 ≤ projectiveLimit P x :=
  tate_nonnegative E.approx.choose_spec (fun z => logHeight_nonneg (P z)) x

theorem AdditionEquations.division {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] (E : AdditionEquations P)
    (f : Y → X) (hf : Continuous f) (hs : Function.Surjective f)
    (ho : ∀ U : Set Y, IsOpen U → U.Nonempty → (interior (f '' U)).Nonempty)
    (i : X → A) (j : Y → A) {n : ℕ} (hn : 0 < n)
    (square : ∀ y, i (f y) = n • j y)
    (hd : ∃ t : ℝ, Dense {x | projectiveLimit P (i x) ≤ t}) :
    essential (projectiveLimit P ∘ j) = essential (projectiveLimit P ∘ i) / (n:ℝ)^2 :=
  essential_division f hf hs ho i j hn square E.approx.choose_spec
    (fun z => logHeight_nonneg (P z)) hd

end
end Bogomolov
