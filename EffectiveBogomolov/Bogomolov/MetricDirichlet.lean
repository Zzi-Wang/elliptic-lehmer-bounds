import Bogomolov.MetricBessel

/-! The pointwise Dirichlet form on the self-product. The sign parameter
is allowed to range over the entire interval from −1 to 1. The form
is nonnegative on the diagonal without any independence assumption on
the components of the differential. -/

open MeasureTheory
open scoped RealInnerProductSpace
namespace Bogomolov
noncomputable section

variable {E X ι κ : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X]
    (M : TorusSample E X ι κ) (J : E ≃ₗᵢ[ℝ] E) (B : Finset ι)
    (x y : X)

abbrev SquareGradient (κ : Type*) := (κ → ℝ) × (κ → ℝ)

def dirDot : (κ → ℝ) →ₗ[ℝ] (κ → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => ∑ i, a i * b i)
    (by intros; simp [add_mul,Finset.sum_add_distrib])
    (by intros; simp [mul_assoc,Finset.mul_sum])
    (by intros; simp [mul_add,Finset.sum_add_distrib])
    (by intros; simp [mul_left_comm,Finset.mul_sum])

def TorusSample.frameDirection (u : E) : (κ → ℝ) →ₗ[ℝ] ℝ :=
  dirDot (fun k => ⟪u,M.T x k⟫)

def TorusSample.frameCrossForm : (κ → ℝ) →ₗ[ℝ] (κ → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => ∑ i ∈ B,
      (M.frameDirection x (M.b i) a * M.frameDirection y (M.b i) b +
       M.frameDirection x (J (M.b i)) a * M.frameDirection y (J (M.b i)) b))
    (by intros; simp only [map_add,add_mul,Finset.sum_add_distrib]; ring)
    (by intros; simp only [map_smul,smul_eq_mul,mul_assoc,Finset.mul_sum,mul_add])
    (by intros; simp only [map_add,mul_add,Finset.sum_add_distrib]; ring)
    (by
      intro c a b
      rw [smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul]; ring)

def TorusSample.diagonalDirichlet : SquareGradient κ →ₗ[ℝ] SquareGradient κ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => dirDot a.1 b.1 * M.partialTrace B y +
      M.partialTrace B x * dirDot a.2 b.2)
    (by intros; simp only [Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply]; ring)
    (by intros; simp only [Prod.smul_fst,Prod.smul_snd,map_smul,LinearMap.smul_apply,smul_eq_mul]; ring)
    (by intros; simp only [Prod.fst_add,Prod.snd_add,map_add]; ring)
    (by intros; simp only [Prod.smul_fst,Prod.smul_snd,map_smul,smul_eq_mul]; ring)

def TorusSample.offDirichlet : SquareGradient κ →ₗ[ℝ] SquareGradient κ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun a b => M.frameCrossForm J B x y a.1 b.2)
    (by intros; simp)
    (by intros; simp)
    (by intros; simp)
    (by intros; simp)

def TorusSample.dirichletForm (t : ℝ) (z : X × X) :=
  M.diagonalDirichlet B z.1 z.2 - (2*t) • M.offDirichlet J B z.1 z.2

theorem TorusSample.dirichletForm_apply (t : ℝ) (z : X × X) (a b : SquareGradient κ) :
    M.dirichletForm J B t z a b =
      M.diagonalDirichlet B z.1 z.2 a b - (2*t) * M.offDirichlet J B z.1 z.2 a b := by
  rw [dirichletForm,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,smul_eq_mul]

theorem TorusSample.dirichletForm_nonneg (hJ : ∀ z, J (J z) = -z) (hp : M.complexPlanes J)
    {t : ℝ} (ht : |t| ≤ 1) :
    ∀ᵐ z ∂M.ρ.prod M.ρ, ∀ a : SquareGradient κ, 0 ≤ M.dirichletForm J B t z a a := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae M.ortho,
    Measure.quasiMeasurePreserving_snd.ae M.ortho,Measure.quasiMeasurePreserving_fst.ae hp,
    Measure.quasiMeasurePreserving_snd.ae hp] with z ox oy hx hy
  intro a
  rw [M.dirichletForm_apply,sub_nonneg,mul_assoc]
  have h := M.frameCross_bound J B hJ ox oy hx hy a.1 a.2
  simp only [sq] at h
  apply le_trans _ h
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  change t * M.frameCross J B z.1 z.2 a.1 a.2 ≤ _
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ht)

end
end Bogomolov
