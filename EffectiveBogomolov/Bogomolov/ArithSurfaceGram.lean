import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Real traces of the symmetric block Gram matrix on a product
of curves. The factor one half converts real traces of complex-linear
maps to complex traces. -/
namespace Bogomolov
open Module LinearMap
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def arithAxisTrace (Q U : Module.End ℝ E) : ℝ := trace ℝ E (Q*U) / 2

def arithBlockTrace (Q U V : Module.End ℝ E) : ℝ := trace ℝ E (Q*U*Q*V) / 2

def arithSurfaceGram (Q D C : Module.End ℝ E) : ℝ :=
  trace ℝ E (Q*D)^2 / 4 - trace ℝ E (Q*C*Q*C) / 2

def arithPadded (U : Module.End ℝ E) (a p : ℕ) :=
  (a:ℝ) • U + (p:ℝ) • (1 : Module.End ℝ E)

def arithSigned (σ : Bool) (U : Module.End ℝ E) (a : ℕ) :=
  if σ then (a:ℝ) • U else -((a:ℝ) • U)

theorem arithBlockTrace_symm (Q U V : Module.End ℝ E) :
    arithBlockTrace Q U V = arithBlockTrace Q V U := by
  rw [arithBlockTrace,arithBlockTrace,mul_assoc (Q*U),trace_mul_comm ℝ (Q*U),
    ← mul_assoc]

theorem arithSurfaceGram_add (Q D C U V : Module.End ℝ E) :
    arithSurfaceGram Q (D+U) (C+V) - arithSurfaceGram Q D C - arithSurfaceGram Q U V =
      2*(arithAxisTrace Q D * arithAxisTrace Q U - arithBlockTrace Q C V) := by
  have he := arithBlockTrace_symm Q C V
  unfold arithBlockTrace at he
  unfold arithSurfaceGram arithAxisTrace arithBlockTrace
  simp only [mul_add,add_mul,map_add]
  linarith

theorem arithAxisTrace_padded {Q : Module.End ℝ E} (hq : trace ℝ E Q = 2)
    (U : Module.End ℝ E) (a p : ℕ) :
    arithAxisTrace Q (arithPadded U a p) = a * arithAxisTrace Q U + p := by
  unfold arithAxisTrace arithPadded
  rw [mul_add,mul_smul_comm,mul_smul_comm,mul_one,map_add,map_smul,map_smul,hq,
    smul_eq_mul,smul_eq_mul]
  ring

theorem arithBlockTrace_signed (Q U V : Module.End ℝ E) (a b : ℕ) (σ : Bool) :
    arithBlockTrace Q (arithSigned σ U a) (arithSigned σ V b) =
      (a:ℝ)*b*arithBlockTrace Q U V := by
  cases σ <;> simp only [arithBlockTrace,arithSigned,Bool.false_eq_true,↓reduceIte,
    mul_neg,neg_mul,map_neg,mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul] <;> ring

theorem arithSurfaceGram_signed {Q : Module.End ℝ E} (hq : trace ℝ E Q = 2)
    (U V : Module.End ℝ E) (a b p l : ℕ) (σ : Bool) :
    arithSurfaceGram Q (arithPadded U a p + arithPadded V b l)
        (arithSigned σ U a + arithSigned σ V b) -
      arithSurfaceGram Q (arithPadded U a p) (arithSigned σ U a) -
      arithSurfaceGram Q (arithPadded V b l) (arithSigned σ V b) =
      2*((a*arithAxisTrace Q U + p)*(b*arithAxisTrace Q V + l) -
        (a:ℝ)*b*arithBlockTrace Q U V) := by
  rw [arithSurfaceGram_add,arithAxisTrace_padded hq,arithAxisTrace_padded hq,arithBlockTrace_signed]

theorem arithSurfaceGram_split {Q : Module.End ℝ E} (hq : trace ℝ E Q = 2)
    (U V : Module.End ℝ E) (a b q l : ℕ) (σ : Bool) :
    arithSurfaceGram Q (arithPadded U a q + arithPadded V b l) (arithSigned σ V b) -
      arithSurfaceGram Q (arithPadded U a q) 0 -
      arithSurfaceGram Q (arithPadded V b l) (arithSigned σ V b) =
      2*((a*arithAxisTrace Q U + q)*(b*arithAxisTrace Q V + l)) := by
  have h := arithSurfaceGram_add Q (arithPadded U a q) 0 (arithPadded V b l) (arithSigned σ V b)
  rw [zero_add,arithAxisTrace_padded hq,arithAxisTrace_padded hq,arithBlockTrace,
    mul_zero,zero_mul,zero_mul,map_zero,zero_div,sub_zero] at h
  exact h

end
end Bogomolov
