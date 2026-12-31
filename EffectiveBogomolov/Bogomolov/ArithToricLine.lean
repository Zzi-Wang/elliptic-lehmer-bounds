import Bogomolov.ArithToricIndex
import Bogomolov.ArithToricHilbert

/-! The determinant of the monomial supremum norms of a toric line
bundle over a number field has the global arithmetic intersection as
its exact quadratic coefficient (with the factorial convention). -/
namespace Bogomolov
open Filter Finset NumberField Topology
noncomputable section

structure ToricLine (K I : Type*) [Field K] [NumberField K] where
  shift : AbsoluteValue K ℝ → I → ℝ
  constant : AbsoluteValue K ℝ → ℝ
  support : ∀ᶠ v : FinitePlace K in cofinite, shift v.val = 0 ∧ constant v.val = 0

variable {I K : Type*} [Fintype I] [Field K] [NumberField K]
    (D : ToricLine K I)

def ToricLine.divisor : LineDivisor K Unit I where
  point := fun _ => none
  coeff := fun _ => Fintype.card I
  metric := fun v => toricChange (D.shift v) (D.constant v)
  model := by
    intro _
    filter_upwards [D.support] with v hv
    funext x
    simp [toricChange,RadialMetric.potential,ramp,hv.1,hv.2]

theorem ToricLine.local_pair (v : AbsoluteValue K ℝ) :
    D.divisor.localPair D.divisor v = toricSelf (D.shift v) (D.constant v) := by
  rw [LineDivisor.local_formula,toricSelf_pair]
  have hh : D.divisor.horizontalPair D.divisor v = 0 := by
    simp [LineDivisor.horizontalPair,divisor,lineGreen,lineModulus,lineFrame]
  have hd : D.divisor.degree = Fintype.card I := by simp [LineDivisor.degree,divisor]
  rw [hh,hd,zero_add]
  change (Fintype.card I:ℝ) * _ + Fintype.card I * _ + _ = _
  rw [two_mul,add_mul]
  rfl

def ToricLine.boundary := placeMean (fun v => toricBoundary (D.shift v) (D.constant v))

def ToricLine.hilbert (n : ℕ) :=
  placeMean (fun v => ∑ k ∈ range (Fintype.card I*n+1),
    -Real.log (toricMonomialNorm (D.shift v) (D.constant v) n k))

theorem ToricLine.boundary_support :
    finiteLocalSupport (fun v => toricBoundary (D.shift v) (D.constant v)) := by
  unfold finiteLocalSupport
  filter_upwards [D.support] with v hv
  simp [toricBoundary,hv.1,hv.2]

theorem ToricLine.hilbert_exact (n : ℕ) :
    2 * D.hilbert n = (n:ℝ)^2 * D.divisor.inter D.divisor + n * D.boundary := by
  unfold hilbert LineDivisor.inter boundary
  rw [← placeMean_mul]
  simp_rw [← toricHilbert_norm,toricHilbert_exact,← D.local_pair]
  rw [placeMean_add ((D.divisor.local_support D.divisor).mul _)
    (D.boundary_support.mul _),placeMean_mul,placeMean_mul]

theorem arith_quadratic_limit {H : ℕ → ℝ} {a b : ℝ}
    (h : ∀ n, 2 * H n = (n:ℝ)^2 * a + n*b) :
    Tendsto (fun n : ℕ => 2 * H n / (n:ℝ)^2) atTop (𝓝 a) := by
  have hl : Tendsto (fun n : ℕ => a+b/(n:ℝ)) atTop (𝓝 a) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := a)).add
      ((tendsto_const_nhds (x := b)).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [h]
  field_simp

theorem ToricLine.hilbert_limit :
    Tendsto (fun n : ℕ => 2 * D.hilbert n / (n:ℝ)^2) atTop
      (𝓝 (D.divisor.inter D.divisor)) :=
  arith_quadratic_limit D.hilbert_exact

end
end Bogomolov
