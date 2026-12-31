import Bogomolov.MetricVerticalHessian

/-! The invariant part of the real Hessian gives the real matrix of
ddᶜ of the vertical logarithmic norm. Averaging with its rotation by
the complex structure leaves precisely the two traces that are tested
by a diagonal class. -/

open Matrix Real
namespace Bogomolov
noncomputable section
variable {E X ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Γ : AddSubgroup E} {f g : E → ℝ}

theorem Trig.direction_comm (hf : Trig Γ f) (u v : E) :
    Bogomolov.direction v (Bogomolov.direction u f) =
      Bogomolov.direction u (Bogomolov.direction v f) := by
  induction hf with
  | mode hk a =>
    rw [direction_wave u,direction_wave v,
      direction_scale (Trig.mode hk _),direction_scale (Trig.mode hk _),
      direction_wave,direction_wave]
    ext; ring
  | add hf hg ih ig =>
    rw [direction_add hf hg u,direction_add hf hg v,
      direction_add (hf.direction u) (hg.direction u),
      direction_add (hf.direction v) (hg.direction v),ih,ig]
  | scale c hf ih =>
    rw [direction_scale hf u,direction_scale hf v,direction_scale (hf.direction u),
      direction_scale (hf.direction v),ih]

theorem productWeight_hessian_symm (hf : Trig Γ f) (hg : Trig Γ g) (x u v : E × E) :
    productHessian (metricProductWeight f g) x u v = productHessian (metricProductWeight f g) x v u := by
  rw [productWeight_hessian hf hg,productWeight_hessian hf hg,hf.direction_comm u.1 v.1,
    hg.direction_comm u.2 v.2]
  ring

variable [Fintype κ]

def complexPart (J H : Matrix κ κ ℝ) := (1/2:ℝ) • (H + Jᵀ * H * J)

theorem complexPart_symm (J H : Matrix κ κ ℝ) (h : Hᵀ = H) :
    (complexPart J H)ᵀ = complexPart J H := by
  simp only [complexPart,transpose_smul,transpose_add,transpose_mul,transpose_transpose,h,
    Matrix.mul_assoc]

variable [DecidableEq κ]

theorem complexPart_invariant (J H : Matrix κ κ ℝ) (h : J * J = -1) :
    Jᵀ * complexPart J H * J = complexPart J H := by
  have he : Jᵀ * Jᵀ = -1 := by rw [← transpose_mul,h,transpose_neg,transpose_one]
  have hh : Jᵀ * (Jᵀ * H * J) * J = H := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.mul_assoc,Matrix.mul_assoc,h]
    simp
  unfold complexPart
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,hh,add_comm]

theorem complexPart_trace (J H : Matrix κ κ ℝ) (h : J * Jᵀ = 1) :
    (complexPart J H).trace = H.trace := by
  rw [complexPart,trace_smul,trace_add,trace_mul_cycle,h,Matrix.one_mul,smul_eq_mul]
  ring

theorem complexPart_slot (J L : Matrix κ κ ℝ) (hJ : J * Jᵀ = 1) (hL : L * Lᵀ = 1)
    (H : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ) (A B : Matrix κ κ ℝ) :
    mixedSlot (complexPart (fromBlocks J 0 0 L) H) (fromBlocks A 0 0 B) =
      mixedSlot H (fromBlocks A 0 0 B) := by
  rw [← fromBlocks_toBlocks H]
  generalize H.toBlocks₁₁ = P
  generalize H.toBlocks₁₂ = Q
  generalize H.toBlocks₂₁ = R
  generalize H.toBlocks₂₂ = S
  simp only [complexPart,fromBlocks_transpose,transpose_zero,fromBlocks_multiply,Matrix.zero_mul,
    Matrix.mul_zero,zero_add,add_zero,fromBlocks_add,fromBlocks_smul,mixedSlot_block,trace_zero,
    trace_smul,trace_add,trace_mul_cycle Jᵀ P J,trace_mul_cycle Lᵀ S L,hJ,hL,Matrix.one_mul,
    smul_eq_mul]
  ring

def metricRotation (κ : Type*) [DecidableEq κ] : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ :=
  fromBlocks 0 (-1) 1 0

theorem metricRotation_sq (κ : Type*) [Fintype κ] [DecidableEq κ] :
    metricRotation κ * metricRotation κ = -1 := by
  rw [metricRotation,fromBlocks_multiply]
  simp [← fromBlocks_one,fromBlocks_neg]

theorem metricRotation_orthogonal (κ : Type*) [Fintype κ] [DecidableEq κ] :
    metricRotation κ * (metricRotation κ)ᵀ = 1 := by
  rw [metricRotation,fromBlocks_transpose,fromBlocks_multiply]
  simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype ι] (M : TorusSample E X ι κ)
    (J : X → Matrix κ κ ℝ)

def TorusSample.verticalDdc (f g : E → ℝ) (x y : X) :=
  complexPart (fromBlocks (J x) 0 0 (J y)) (M.verticalHessian f g x y)

omit [DecidableEq κ] in
theorem TorusSample.verticalDdc_symm (hf : Trig M.periods f) (hg : Trig M.periods g)
    (x y : X) : (M.verticalDdc J f g x y)ᵀ = M.verticalDdc J f g x y := by
  apply complexPart_symm
  ext i j
  rw [transpose_apply,M.verticalHessian_apply hf hg,M.verticalHessian_apply hf hg,
    productWeight_hessian_symm hf hg]

theorem TorusSample.verticalDdc_invariant (hJ : ∀ x, J x * J x = -1)
    (f g : E → ℝ) (x y : X) :
    let L := fromBlocks (J x) 0 0 (J y)
    Lᵀ * M.verticalDdc J f g x y * L = M.verticalDdc J f g x y := by
  apply complexPart_invariant
  rw [fromBlocks_multiply]
  simp [hJ,← fromBlocks_one,fromBlocks_neg]

theorem TorusSample.verticalDdc_axis (hJ : ∀ x, J x * (J x)ᵀ = 1)
    (f g : E → ℝ) (B : Finset ι) (x y : X) :
    mixedSlot (M.verticalDdc J f g x y) (M.diagonalBlock B x y) =
      mixedSlot (M.verticalHessian f g x y) (M.diagonalBlock B x y) :=
  complexPart_slot _ _ (hJ x) (hJ y) _ _ _

theorem TorusSample.verticalDdc_energy (hJ : ∀ x, J x * (J x)ᵀ = 1)
    (hf : Trig M.periods f) (B : Finset ι) (D r : ℝ) :
    -M.verticalLocal D r (M.verticalWeight f f) (M.verticalDdc J f f) (M.diagonalBlock B) =
      D^2/(4*π*r^2) * verticalIntegral M B f := by
  rw [← M.verticalLocal_energy D r B hf]
  unfold verticalLocal
  simp_rw [M.verticalDdc_axis J hJ]

end
end Bogomolov
