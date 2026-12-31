import Bogomolov.GeoTanMultiplicity
import Bogomolov.GeoTanFiberBound
import Bogomolov.GeoTanNegligible

/-! Uniform upper area growth in an affine algebraic chart. Finite
multiplicity holds away from null hypersurfaces, so this estimate
applies to balls meeting singular strata as well. -/
namespace Bogomolov
open Set Filter Topology Metric Module MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal
noncomputable section

theorem geoArea_haar {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    {n : ℕ} (hn : finrank ℝ Y = n) : (geoArea Y n).IsAddHaarMeasure := by
  subst n
  exact IsAddHaarMeasure.nnreal_smul (hausdorffMeasure (finrank ℝ Y)) (geoAreaFactor_ne _)

theorem geo_projection_rank (d : ℕ) : finrank ℝ (Fin d → ℂ) = 2*d := by
  rw [← finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex,finrank_pi,Fintype.card_fin]

variable {X I A : Type*} [MetricSpace X] [Fintype I] {P : A → I → ℂ} {S : Set A}
    {U : Set X} {g : X → I → ℂ} {i : I} {a : ℂ} {K : ℝ≥0}

theorem geo_slice_projection {d : ℕ}
    (hc : ∀ x ∈ U, ContinuousAt g x)
    (hs : ∀ x ∈ U, g x ∈ geoSliceSet (locusIdeal P S) i a)
    (hr : ∀ x ∈ U, finrank ℂ
      (geoSlice (geoAffineTangent (locusIdeal P S) (g x)) i) = d)
    (hk : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ K * dist (g x) (g y))
    {x : X} (hx : x ∈ U) :
    ∃ V ∈ 𝓝 x, ∃ j : Fin d → I, ∀ y ∈ U ∩ V, ∀ z ∈ U ∩ V,
      dist y z ≤ ((K:ℝ) * (2 * 3^d)) * dist (g y ∘ j) (g z ∘ j) := by
  obtain ⟨j,hj⟩ := geo_coordinate_control (hr x hx)
  have ho := geo_secant_projection a hj
  have h := ((hc x hx).tendsto.prodMap_nhds (hc x hx).tendsto).eventually ho
  rw [nhds_prod_eq,Filter.eventually_iff] at h
  obtain ⟨V,hV,W,hW,he⟩ := mem_prod_iff.mp h
  refine ⟨V ∩ W,inter_mem hV hW,j,fun y hy z hz => ?_⟩
  have h' := he (show (y,z) ∈ V ×ˢ W from ⟨hy.2.1,hz.2.2⟩) (hs _ hy.1) (hs _ hz.1)
  rw [mul_assoc]
  exact (hk y hy.1 z hz.1).trans (mul_le_mul_of_nonneg_left h' (by positivity))

variable [MeasurableSpace X] [BorelSpace X] [PolishSpace X]

theorem geo_coordinate_mass (ha : a ≠ 0)
    (hc : ∀ x ∈ U, ContinuousAt g x)
    (hs : ∀ x ∈ U, g x ∈ geoSliceSet (locusIdeal P S) i a)
    (hr : ∀ x ∈ U, finrank ℂ
      (geoSlice (geoAffineTangent (locusIdeal P S) (g x)) i) = dimension P S)
    (hk : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ K * dist (g x) (g y)) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ V ⊆ U, MeasurableSet V →
      ∀ z : I → ℂ, ∀ r : ℝ, 0 < r → MapsTo g V (ball z r) →
      geoArea X (2 * dimension P S) V ≤ C * ENNReal.ofReal r ^ (2 * dimension P S) := by
  classical
  let d := dimension P S
  let Y := Fin d → ℂ
  let J := Fin d → I
  let F := fun (j : J) (x : X) => g x ∘ j
  let μ := geoArea Y (2*d)
  have _ : Nonempty I := ⟨i⟩
  have _ : Nonempty J := ⟨fun _ => i⟩
  have _ := FiniteDimensional.proper_real Y
  have _ : μ.IsAddHaarMeasure := geoArea_haar (geo_projection_rank d)
  choose N hN using fun j : J => geo_fiber_bound (P := P) (S := S) ha i j μ
  let b : ℝ≥0 := K * (2 * 3^d)
  let C := (b : ℝ≥0∞)^(2*d) * ∑ j, N j * μ (ball 0 1)
  have hfin : μ (ball 0 1) < ⊤ := measure_ball_lt_top
  refine ⟨C,ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
    (ENNReal.sum_lt_top.mpr fun j _ => ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hfin),
    fun V hv hm z r hr' hz => ?_⟩
  let B := fun j : J => ball (z ∘ j) r
  have hi : InjOn g V := by
    intro x hx y hy he
    have h := hk _ (hv hx) _ (hv hy)
    rw [he,dist_self,mul_zero] at h
    exact dist_le_zero.mp h
  have hcont (j : J) : ContinuousOn (F j) V := by
    refine continuousOn_of_forall_continuousAt fun x hx => ?_
    exact (show Continuous (fun v : I → ℂ => v ∘ j) from
      continuous_pi fun k => continuous_apply (j k)).continuousAt.comp (hc x (hv hx))
  have hproj (j : J) : MapsTo (F j) V (B j) := by
    intro y hy
    have h := geo_coord_norm (g y - z) j
    change dist (g y ∘ j) (z ∘ j) < r
    rw [dist_eq_norm]
    exact h.trans_lt (show ‖g y - z‖ < r by simpa only [mem_ball,dist_eq_norm] using hz hy)
  have hmult (j : J) : ∀ᵐ y ∂μ, ∃ R : Finset (I → ℂ), R.card ≤ N j ∧
      ∀ x ∈ V, F j x = y → g x ∈ R := by
    filter_upwards [hN j] with y hy
    obtain ⟨R,hR,ht⟩ := hy
    exact ⟨R,hR,fun x hx => ht _ (hs x (hv hx))⟩
  have hlocal (x) (hx : x ∈ V) : ∃ W ∈ 𝓝 x, ∃ j : J,
      ∀ u ∈ V ∩ W, ∀ v ∈ V ∩ W, dist u v ≤ b * dist (F j u) (F j v) := by
    obtain ⟨W,hw,j,hj⟩ := geo_slice_projection hc hs hr hk (hv hx)
    refine ⟨W,hw,j,fun u hu v hy => ?_⟩
    simp only [b,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_pow]
    exact hj _ ⟨hv hu.1,hu.2⟩ _ ⟨hv hy.1,hy.2⟩
  refine (geo_area_finite_projections hm (2*d) hi F hcont
    (fun _ => measurableSet_ball) hproj hmult hlocal).trans_eq ?_
  change (b:ℝ≥0∞)^(2*d) * (∑ j, N j * μ (B j)) = C * (ENNReal.ofReal r)^(2*d)
  unfold C
  rw [mul_assoc,Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold B
  rw [μ.addHaar_ball_of_pos _ hr',geo_projection_rank,ENNReal.ofReal_pow hr'.le]
  ac_rfl

end
end Bogomolov