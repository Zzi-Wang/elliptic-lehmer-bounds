import Bogomolov.GeoTanSample

/-! Zariski genericity of the geometric probability and strict
positivity of the actual averaged projection on a transverse cycle.
For each fixed direction the exceptional algebraic set is null. -/
namespace Bogomolov
open Set Module Filter Topology MeasureTheory MvPolynomial
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {I A E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E)
    (he : GeoHermitian D.toKummerPresentation e) {S T : Set A} (hs : IntegralProper P S)

include hs in
theorem geoProb_generic (ht : @IsOpen _ (zariski P) T) (hne : (S ∩ T).Nonempty) :
    ∀ᵐ x ∂geoProb D e S, geoUniform D e x ∈ T := by
  let _ := zariski P
  have h : S \ T ⊂ S := by
    obtain ⟨x,hx,ht'⟩ := hne
    exact ⟨sdiff_subset,fun hsub => (hsub hx).2 ht'⟩
  have hc : IsClosed (S \ T) := hs.closed.inter ht.isClosed_compl
  have hm : MeasurableSet (geoPeriodicLift D e (S \ T)) :=
    (geoPeriodicLift_closed D e hc).measurableSet
  have hn : geoArea E (2*dimension P S) (geoPeriodicLift D e (S \ T)) = 0 := by
    rw [geoArea_apply,geo_proper_subset_null D e hs hc h (by linarith),mul_zero]
  have hz : geoCycleMeasure D e S (geoPeriodicLift D e (S \ T)) = 0 := by
    rw [geoCycleMeasure,Measure.restrict_apply hm]
    exact measure_mono_null inter_subset_left hn
  apply geoProb_ae D e hs
  have ha : ∀ᵐ x ∂geoCycleMeasure D e S, x ∉ geoPeriodicLift D e (S \ T) :=
    ae_iff.mpr (by simpa only [not_not,ofPred_mem_eq] using hz)
  filter_upwards [geoCycle_mem D e hs.closed,ha] with x hx hy
  exact Classical.byContradiction fun hh => hy ⟨hx,hh⟩

variable (ht : transverse P S)
include ht

theorem geoSample_plane_avoids {W : Submodule ℝ E} (hW : W ≠ ⊤) :
    ∀ᵐ x ∂(geoSample D e he hs).ρ, ¬ (geoSample D e he hs).plane x ≤ W := by
  obtain ⟨n,f,hf,⟨a,ha,hne⟩,h⟩ := geoPlane_avoids D e hs ht hW
  have hgen := geoProb_generic D e hs (basic_open P hf) ⟨a,ha,hne⟩
  filter_upwards [geoSample_plane D e he hs,hgen,geoProb_mem D e hs] with x hx hv hm
  rw [hx]
  exact (h _ hm.2 hv).2

theorem geoSample_mean_positive {u : E} (hu : u ≠ 0) :
    0 < ⟪u,(geoSample D e he hs).mean u⟫ := by
  let M := geoSample D e he hs
  let W := LinearMap.ker (innerSL ℝ u).toLinearMap
  have hW : W ≠ ⊤ := by
    intro h
    have hm : u ∈ W := h.symm ▸ Submodule.mem_top
    exact hu (inner_self_eq_zero.mp (show ⟪u,u⟫ = 0 from LinearMap.mem_ker.mp hm))
  apply lt_of_le_of_ne (M.mean_range _).1
  intro hz
  obtain ⟨x,hx,hx'⟩ := ((geoSample_plane_avoids D e he hs ht hW).and
    ((M.mean_zero_iff u).mp hz.symm)).exists
  apply hx
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact LinearMap.mem_ker.mpr (hx' k)

theorem geoSample_mean_kernel (u : E) (h : (geoSample D e he hs).mean u = 0) : u = 0 := by
  by_contra hn
  exact (geoSample_mean_positive D e he hs ht hn).ne (by rw [h,inner_zero_right])

theorem geoSample_frequencies_positive (i : Fin (2*ambientDim P)) :
    0 < (geoSample D e he hs).frequencies (geoUniform_dimension D e) i :=
  (geoSample D e he hs).frequency_pos _ (geoSample_mean_kernel D e he hs ht) i

end
end Bogomolov