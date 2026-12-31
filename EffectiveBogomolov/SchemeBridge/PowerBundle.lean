import SchemeBridge.MeanBundle
import Bogomolov.SpectralClass

/-! A family of actual symmetric rational Picard classes over the
original field. For the first power the construction uses the mean
incidence divisor. Each subsequent step inserts the previous integral
representative in one of the two cross terms. -/
open CategoryTheory AlgebraicGeometry Stacks.Picard
open scoped MonObj TensorProduct
noncomputable section
universe u
namespace SchemeBridge
variable {K : Type u} [Field K] {A : Over (Spec (.of K))}
    [GrpObj A] [IsAbelianVariety K A] (L : Polarization A) (Z : Subvar A.left)

def multiplier : ℚ := -(dim Z.val.subscheme:ℚ) / (2*(integralDegree L Z:ℚ)) / 2

def powerLine : ℕ → Line A.left
  | 0 => L.line
  | n+1 =>
    let c := mixedBundle L Z (powerLine n)
    repLine A (c + pullInv A c)

def powerClass (n : ℕ) : PicQ A :=
  (multiplier L Z ^ n) ⊗ₜ[ℤ] classOfLine A (powerLine L Z n)

theorem power_zero : powerClass L Z 0 = (1:ℚ) ⊗ₜ[ℤ] L.pic := by
  rw [powerClass,pow_zero]
  rfl

theorem power_step (n : ℕ) :
    powerClass L Z (n+1) = (multiplier L Z ^ n) •
      cycleBundle A (mixedRationalCycle L Z (powerLine L Z n)) := by
  rw [powerClass,powerLine,repLine_class,cycleBundle_mixed,
    TensorProduct.smul_tmul',smul_eq_mul,pow_succ]
  rfl

theorem power_one : powerClass L Z 1 = meanBundle L Z := by
  rw [show 1 = 0+1 from rfl,power_step,pow_zero,one_smul]
  rfl

theorem power_even (n : ℕ) : Faltings.IsEvenClass K A (powerClass L Z n) := by
  change invRat A (powerClass L Z n) = _
  cases n with
  | zero => rw [power_zero,invRat_tmul,pullInv_of_polarization]
  | succ n =>
    rw [power_step,map_smul]
    exact congrArg (fun x => (multiplier L Z ^ n) • x)
      (show invRat A _ = _ from cycleBundle_even (mixedRationalCycle L Z (powerLine L Z n)))

def spectralClass {N : ℕ} (a : Fin N → ℚ) : PicQ A :=
  Bogomolov.classCombination (powerClass L Z) a

theorem spectral_even {N : ℕ} (a : Fin N → ℚ) :
    Faltings.IsEvenClass K A (spectralClass L Z a) :=
  even_sum A a (fun j => powerClass L Z j.val) (fun j => power_even L Z j.val)

theorem spectral_complement_even {N : ℕ} (a : Fin N → ℚ) :
    Faltings.IsEvenClass K A (powerClass L Z 0 - spectralClass L Z a) := by
  change invRat A _ = _
  rw [map_sub,show invRat A (powerClass L Z 0) = _ from power_even L Z 0,
    show invRat A (spectralClass L Z a) = _ from spectral_even L Z a]

end SchemeBridge
end
