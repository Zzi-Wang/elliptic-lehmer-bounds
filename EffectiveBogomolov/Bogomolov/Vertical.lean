import Bogomolov.TorusSample

/-! Local terms of the vertical metric on the square of the cycle.
These are actual integrals of the entries of the two real projections. -/
namespace Bogomolov
open MeasureTheory Module Real
noncomputable section
variable {E X ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype ι] [Fintype κ]
    (M : TorusSample E X ι κ) (A B : Finset ι) {f : E → ℝ}

def TorusSample.entry (i j : ι) := projection M.b M.T i j

def TorusSample.partialTrace (x : X) := ∑ i ∈ B, M.entry i i x

def blockIntegral (f : E → ℝ) :=
  ∫ z : X × X, f (M.p z.1) * f (M.p z.2) *
    (∑ i ∈ A, ∑ j ∈ B, M.entry i j z.1 * M.entry i j z.2) ∂M.ρ.prod M.ρ

def diagonalIntegral (f : E → ℝ) :=
  ∫ z : X × X, f (M.p z.1) * f (M.p z.2) *
    (M.partialTrace B z.1 + M.partialTrace B z.2) ∂M.ρ.prod M.ρ

def verticalIntegral (f : E → ℝ) :=
  ∫ z : X × X,
    tangentSq M.T M.p f z.1 * (M.partialTrace B z.2 * f (M.p z.2)^2) +
    (M.partialTrace B z.1 * f (M.p z.1)^2) * tangentSq M.T M.p f z.2 ∂M.ρ.prod M.ρ

theorem blockIntegral_eq (hf : Trig M.periods f) :
    blockIntegral M A B f =
      ∑ i ∈ A, ∑ j ∈ B, pairing M.b M.ρ M.p M.T i j f ^ 2 := by
  let F (i j : ι) (x : X) := M.entry i j x * f (M.p x)
  have hi (i j : ι) : Integrable (F i j) M.ρ :=
    projection_pair_integrable M.b M.hp M.hT M.ortho hf i j
  have he (z : X × X) :
      f (M.p z.1) * f (M.p z.2) *
        (∑ i ∈ A, ∑ j ∈ B, M.entry i j z.1 * M.entry i j z.2) =
      ∑ i ∈ A, ∑ j ∈ B, F i j z.1 * F i j z.2 := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold F
    ring
  unfold blockIntegral
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => (hi i j).mul_prod (hi i j)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => (hi i j).mul_prod (hi i j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_prod_mul (F i j) (F i j),sq]
  rfl

theorem blockIntegral_lower (hf : Trig M.periods f) {i j : ι} (hi : i ∈ A) (hj : j ∈ B) :
    |pairing M.b M.ρ M.p M.T i j f|^2 ≤ blockIntegral M A B f := by
  rw [sq_abs,blockIntegral_eq M A B hf]
  apply (Finset.single_le_sum (f := fun l => pairing M.b M.ρ M.p M.T i l f ^ 2)
    (fun _ _ => sq_nonneg _) hj).trans
  exact Finset.single_le_sum (f := fun l => ∑ k ∈ B, pairing M.b M.ρ M.p M.T l k f ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hi

theorem trace_integrable : Integrable (M.partialTrace B) M.ρ :=
  integrable_finsetSum B fun i _ => projection_integrable M.b M.hT M.ortho i i

theorem trace_nonneg (x : X) : 0 ≤ M.partialTrace B x :=
  Finset.sum_nonneg fun i _ => by rw [TorusSample.entry,projection_diag]; positivity

theorem diagonalIntegral_zero (hf : Trig M.periods f)
    (h0 : (∫ x, f (M.p x) ∂M.ρ) = 0) : diagonalIntegral M B f = 0 := by
  obtain ⟨C,hC⟩ := hf.bounded
  let F (x : X) := f (M.p x)
  let L (x : X) := M.partialTrace B x * F x
  have hi : Integrable F M.ρ := hf.integrable_comp M.hp
  have hj : Integrable L M.ρ := (trace_integrable M B).mul_bdd hi.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs];exact hC _)
  have he (z : X × X) :
      f (M.p z.1) * f (M.p z.2) * (M.partialTrace B z.1 + M.partialTrace B z.2) =
        L z.1 * F z.2 + F z.1 * L z.2 := by unfold L F; ring
  unfold diagonalIntegral
  simp_rw [he]
  rw [integral_add (hj.mul_prod hi) (hi.mul_prod hj),integral_prod_mul L F,
    integral_prod_mul F L,show (∫ x, F x ∂M.ρ) = 0 from h0]
  ring

theorem vertical_undifferentiated (hf : Trig M.periods f)
    {C : ℝ} (hb : ∀ y, |f y| ≤ C) :
    Integrable (fun x => M.partialTrace B x * f (M.p x)^2) M.ρ ∧
    (∫ x, M.partialTrace B x * f (M.p x)^2 ∂M.ρ) ≤
      (∫ x, M.partialTrace B x ∂M.ρ) * C^2 := by
  have h (x : X) : f (M.p x)^2 ≤ C^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb _) _
  have hi := (trace_integrable M B).mul_bdd
    (((hf.smooth.continuous.measurable.comp M.hp).pow_const 2).aestronglyMeasurable)
    (c := C^2) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact h x)
  refine ⟨hi,?_⟩
  rw [← integral_mul_const]
  exact integral_mono hi ((trace_integrable M B).mul_const _)
    (fun x => mul_le_mul_of_nonneg_left (h x) (trace_nonneg M B x))

theorem verticalIntegral_le (hf : Trig M.periods f) {C : ℝ} (hb : ∀ y, |f y| ≤ C)
    (hi : Integrable (tangentSq M.T M.p f) M.ρ) :
    verticalIntegral M B f ≤ 2*(∫ x, M.partialTrace B x ∂M.ρ) * C^2 *
      (∫ x, tangentSq M.T M.p f x ∂M.ρ) := by
  obtain ⟨hj,h⟩ := vertical_undifferentiated M B hf hb
  have hn : 0 ≤ ∫ x, tangentSq M.T M.p f x ∂M.ρ :=
    integral_nonneg fun x => by unfold tangentSq; positivity
  unfold verticalIntegral
  rw [integral_add (hi.mul_prod hj) (hj.mul_prod hi),
    integral_prod_mul (tangentSq M.T M.p f) (fun x => M.partialTrace B x * f (M.p x)^2),
    integral_prod_mul (fun x => M.partialTrace B x * f (M.p x)^2) (tangentSq M.T M.p f)]
  linarith [mul_le_mul_of_nonneg_right h hn]

theorem partialTrace_mean [DecidableEq ι] {q : ι → ℝ}
    (hQ : MeanDiagonal M.b M.ρ M.T q) {v : ℝ} (hB : ∀ j ∈ B, q j = v) :
    (∫ x, M.partialTrace B x ∂M.ρ) = B.card * v := by
  unfold TorusSample.partialTrace TorusSample.entry
  rw [integral_finsetSum B (fun i _ => projection_integrable M.b M.hT M.ortho i i)]
  simp only [hQ.diag]
  rw [Finset.sum_congr rfl (fun i hi => hB i hi),Finset.sum_const,nsmul_eq_mul]
end
end Bogomolov
