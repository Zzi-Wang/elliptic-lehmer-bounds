import Bogomolov.GraphArea
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
/-! Hausdorff measure normalized to agree with Euclidean volume
on every isometrically embedded real plane of the given dimension.
Comparison of images only needs a metric inequality on the source set. -/
namespace Bogomolov
open MeasureTheory MeasureTheory.Measure Set Module Metric Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section

def geoAreaFactor (n : ℕ) : ℝ≥0 :=
  let V := EuclideanSpace ℝ (Fin n)
  (volume : Measure V).addHaarScalarFactor (hausdorffMeasure (finrank ℝ V))

def geoArea (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (n : ℕ) :
    Measure X := geoAreaFactor n • hausdorffMeasure n

theorem geoArea_reference (n : ℕ) :
    geoArea (EuclideanSpace ℝ (Fin n)) n = volume := by
  let V := EuclideanSpace ℝ (Fin n)
  have h := Measure.isAddLeftInvariant_eq_smul
    (volume : Measure V) (hausdorffMeasure (finrank ℝ V))
  change geoAreaFactor n • (hausdorffMeasure (n:ℝ) : Measure V) = _
  change (volume : Measure V) = geoAreaFactor n • hausdorffMeasure (finrank ℝ V) at h
  rw [show finrank ℝ V = n from finrank_euclideanSpace_fin] at h
  exact h.symm

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

theorem geoArea_volume {n : ℕ} (hn : finrank ℝ W = n) : geoArea W n = volume := by
  subst n
  let e := (stdOrthonormalBasis ℝ W).repr.symm
  have hm : Measure.map e (hausdorffMeasure (finrank ℝ W)) =
      hausdorffMeasure (finrank ℝ W) :=
    (e.toIsometryEquiv.measurePreserving_hausdorffMeasure _).map_eq
  have h := e.measurePreserving.map_eq
  rw [← geoArea_reference] at h
  unfold geoArea at h
  rw [Measure.map_smul _ e.continuous.measurable.aemeasurable,hm] at h
  exact h

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]

theorem geoArea_apply (n : ℕ) (s : Set X) :
    geoArea X n s = (geoAreaFactor n : ℝ≥0∞) * hausdorffMeasure n s := by
  rw [geoArea,_root_.smul_apply]
  rfl

theorem geoArea_isometry (n : ℕ) {f : X → Y} (hf : Isometry f) (s : Set X) :
    geoArea Y n (f '' s) = geoArea X n s := by
  rw [geoArea_apply,geoArea_apply,hf.hausdorffMeasure_image (Or.inl (by positivity))]

theorem geoArea_plane {n : ℕ} (hn : finrank ℝ W = n) {f : W → Y}
    (hf : Isometry f) (s : Set W) :
    geoArea Y n (f '' s) = volume s := by
  rw [geoArea_isometry _ hf,geoArea_volume hn]

theorem geoArea_lipschitz {s : Set X} {f : X → Y} {c : ℝ≥0}
    (h : LipschitzOnWith c f s) (n : ℕ) :
    geoArea Y n (f '' s) ≤ (c:ℝ≥0∞)^n * geoArea X n s := by
  have hl := h.hausdorffMeasure_image_le (d := (n:ℝ)) (by positivity)
  rw [ENNReal.rpow_natCast] at hl
  rw [geoArea_apply,geoArea_apply,mul_left_comm]
  exact mul_le_mul_right hl _

theorem geoArea_compare {s : Set Z} {f : Z → X} {g : Z → Y} {c : ℝ≥0}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ c * dist (g x) (g y)) (n : ℕ) :
    geoArea X n (f '' s) ≤ (c:ℝ≥0∞)^n * geoArea Y n (g '' s) := by
  classical
  rcases s.eq_empty_or_nonempty with hs|hs
  · simp [hs]
  have _ : Nonempty Z := ⟨hs.choose⟩
  let u := Function.invFunOn g s
  have hu (y : Y) (hy : y ∈ g '' s) : u y ∈ s ∧ g (u y) = y :=
    Function.invFunOn_pos hy
  have hl : LipschitzOnWith c (f ∘ u) (g '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have he := h _ (hu x hx).1 _ (hu y hy).1
    rw [(hu x hx).2,(hu y hy).2] at he
    exact he
  have hm : f '' s ⊆ (f ∘ u) '' (g '' s) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨hy,he⟩ := hu _ (mem_image_of_mem g hx)
    refine ⟨_,mem_image_of_mem g hx,?_⟩
    have hz := h _ hy _ hx
    rw [he,dist_self,mul_zero] at hz
    exact dist_le_zero.mp hz
  exact (measure_mono hm).trans (geoArea_lipschitz hl n)

end
end Bogomolov
