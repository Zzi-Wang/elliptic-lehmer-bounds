import Bogomolov.ChartJacobian
import Mathlib.MeasureTheory.Measure.Haar.Unique
open Set MeasureTheory Matrix Filter
open scoped ENNReal
namespace Bogomolov
noncomputable section
variable {J I : Type*} [Fintype J] [Fintype I]

theorem affineWeight_mass :
    (∫⁻ b : J → I → ℂ, ∫⁻ a, affineWeight b a) = 1 := by
  have h (b : J → I → ℂ) :
      (∫⁻ a, affineWeight b a) = ENNReal.ofReal (matrixNormal b) := by
    unfold affineWeight
    simp_rw [fun a => ENNReal.ofReal_mul (productWeight_pos a).le (q := matrixNormal b)]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,productWeight_lmass,one_mul]
  simp_rw [h]
  have hi : Integrable (matrixNormal (I := I) (J := J)) :=
    Integrable.fintype_prod (f := fun _ => productWeight) (μ := fun _ => volume)
      (fun _ => productWeight_integrable)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ =>
    Finset.prod_nonneg fun _ _ => (productWeight_pos _).le))]
  unfold matrixNormal
  rw [integral_fintype_prod_volume_eq_pow productWeight,productWeight_mass,
    one_pow,ENNReal.ofReal_one]

variable [DecidableEq J]

theorem multiplicity_measurable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {s : Set E} {f : E → E}
    (hs : MeasurableSet s) (hf : ∀ x ∈ s, ContDiffAt ℝ 1 f x) :
    AEMeasurable (multiplicityAt f s) μ := by
  obtain ⟨T,he,hd,hm,hi⟩ := regular_partition hs f
  have ht (n) : T n ⊆ s :=
    (subset_iUnion T n).trans (he.symm ▸ inter_subset_left)
  have hc (n) : ContinuousOn f (T n) :=
    continuousOn_of_forall_continuousAt fun x hx => (hf x (ht n hx)).continuousAt
  have hme (n) : MeasurableSet (f '' T n) :=
    (hm n).image_of_continuousOn_injOn (hc n) (hi n)
  have hu : Measurable (fun y => ∑' n, (f '' T n).indicator (fun _ => (1:ℝ≥0∞)) y) :=
    Measurable.tsum (fun n => measurable_const.indicator (hme n))
  refine hu.aemeasurable.congr ?_
  filter_upwards [multiplicity_regular μ hf] with y hy
  rw [hy,← he,multiplicity_union _ hm hd hc]
  exact tsum_congr fun i => (multiplicity_inj (hi i) y).symm

def chartAssembly (n : ℕ) :
    ((J → Fin n → ℂ) × (J → ℂ)) ≃ₗ[ℂ] (J → Fin (n+1) → ℂ) where
  toFun y j := Fin.cons (y.2 j) (y.1 j)
  invFun t := (fun j i => t j i.succ, fun j => t j 0)
  left_inv y := by simp
  right_inv t := by
    funext i j
    cases j using Fin.cases <;> simp
  map_add' y z := by
    funext i j
    cases j using Fin.cases <;> simp
  map_smul' c y := by
    funext i j
    cases j using Fin.cases <;> simp

omit [DecidableEq J] in
theorem ae_chartAssembly {n : ℕ} {p : (J → Fin (n+1) → ℂ) → Prop}
    (h : ∀ᵐ t, p t) :
    ∀ᵐ b : J → Fin n → ℂ, ∀ᵐ a : J → ℂ, p (fun j => Fin.cons (a j) (b j)) := by
  let e := (chartAssembly (J := J) n).toContinuousLinearEquiv
  have hh (k : ℕ) : Measure.IsAddHaarMeasure (volume : Measure (J → Fin k → ℂ)) := by
    have : MeasurableAdd (Fin k → ℂ) := ⟨fun _ => (continuous_const.add continuous_id).measurable,
      fun _ => (continuous_id.add continuous_const).measurable⟩
    exact Measure.pi.isAddHaarMeasure (fun _ : J => (volume : Measure (Fin k → ℂ)))
  have h₁ := hh n
  have h₂ := hh (n+1)
  have : Measure.IsAddHaarMeasure (volume : Measure ((J → Fin n → ℂ) × (J → ℂ))) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have : SigmaFinite (Measure.map e volume) := e.toHomeomorph.toMeasurableEquiv.sigmaFinite_map
  have := e.isAddHaarMeasure_map volume
  have he : QuasiMeasurePreserving e volume volume :=
    ⟨e.continuous.measurable.aemeasurable,Measure.absolutelyContinuous_isAddHaarMeasure _ _⟩
  exact Measure.ae_ae_of_ae_prod (he.ae h)

end
end Bogomolov
