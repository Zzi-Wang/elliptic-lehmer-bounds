import Bogomolov.GeoTanGreedy
import Bogomolov.GeoTanTangential

/-! Measurable orthonormal frames for a field of projections. The
projection need only be measurable up to a null set. In particular
the construction applies to the actual periodic geometric measure. -/
namespace Bogomolov
open Set Module MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
variable {E X ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace X] [Fintype ι]

theorem geo_measurable_list_frame {p : ι → X → E} (hp : ∀ i, Measurable (p i)) (n : ℕ) :
    ∃ T : X → Fin n → E, (∀ k, Measurable fun x => T x k) ∧
      ∀ x, ∀ U : Submodule ℝ E, Submodule.span ℝ (range (fun i => p i x)) = U →
        n ≤ finrank ℝ U → Orthonormal ℝ (T x) ∧ ∀ k, T x k ∈ U := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _ => 0,fun k => Fin.elim0 k,fun x _ _ _ => ?_⟩
    exact ⟨⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun k => Fin.elim0 k⟩
  | succ n ih =>
    obtain ⟨T,hT,h⟩ := ih
    let r := fun i x => geoResidual (T x) (p i x)
    have hm (i) : Measurable (r i) := by
      unfold r geoResidual
      fun_prop
    obtain ⟨u,hu,hs⟩ := geo_list_select hm Finset.univ
    let v := fun x => ‖u x‖⁻¹ • u x
    have hv : Measurable v := hu.norm.inv.smul hu
    refine ⟨fun x => Fin.cons (v x) (T x),?_,fun x U hx hn => ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hv
      | succ i => exact hT i
    · obtain ⟨ho,hmem⟩ := h x U hx (Nat.le_of_succ_le hn)
      have hnz := geoResidual_nonzero hx ho hn
      obtain ⟨hne,i,_,he⟩ := (hs x).resolve_left (fun hz => hnz fun j => hz j (Finset.mem_univ _))
      have hi : p i x ∈ U := hx ▸ Submodule.subset_span (mem_range_self i)
      have hu' : u x ∈ U := he ▸ geoResidual_mem hmem hi
      refine ⟨geo_prepend_orthonormal ho hne (fun j => ?_),?_⟩
      · rw [← he]
        exact geoResidual_inner ho _ _
      · intro j
        cases j using Fin.cases with
        | zero => exact U.smul_mem _ hu'
        | succ j => exact hmem j

theorem geo_measurable_frame {μ : Measure X} {V : X → Submodule ℝ E} {n : ℕ}
    (h : ∀ v, AEMeasurable (fun x => (V x).starProjection v) μ)
    (hr : ∀ᵐ x ∂μ, finrank ℝ (V x) = n) :
    ∃ T : X → Fin n → E, (∀ k, Measurable fun x => T x k) ∧
      ∀ᵐ x ∂μ, Orthonormal ℝ (T x) ∧ Submodule.span ℝ (range (T x)) = V x := by
  let b := stdOrthonormalBasis ℝ E
  let p := fun i => (h (b i)).mk _
  have hm (i) : Measurable (p i) := (h (b i)).measurable_mk
  have hp : ∀ᵐ x ∂μ, ∀ i, p i x = (V x).starProjection (b i) :=
    ae_all_iff.mpr fun i => (h (b i)).ae_eq_mk.symm
  obtain ⟨T,hT,he⟩ := geo_measurable_list_frame hm n
  refine ⟨T,hT,?_⟩
  filter_upwards [hp,hr] with x hx hn
  have hs : Submodule.span ℝ (range (fun i => p i x)) = V x := by
    rw [show (fun i => p i x) = (V x).starProjection.toLinearMap ∘ b from funext hx,
      range_comp,← Submodule.map_span,show Submodule.span ℝ (range b) = ⊤ from b.toBasis.span_eq,
      ← LinearMap.range_eq_map,Submodule.range_starProjection]
  obtain ⟨ho,hmem⟩ := he _ _ hs hn.ge
  refine ⟨ho,Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (range_subset_iff.mpr hmem)) ?_⟩
  rw [finrank_span_eq_card ho.linearIndependent,Fintype.card_fin,hn]

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} (D : PolarizedModel P)
    (e : geoLie D.toKummerPresentation ≃ₗ[ℝ] E) {S : Set A}

theorem geoLift_frame_exists (hs : IntegralProper P S) :
    ∃ T : E → Fin (2 * dimension P S) → E, (∀ k, Measurable fun x => T x k) ∧
      ∀ᵐ x ∂geoCycleMeasure D e S, Orthonormal ℝ (T x) ∧
        Submodule.span ℝ (range (T x)) = geoLiftPlane D e S x := by
  apply geo_measurable_frame (geoLiftPlane_measurable D e hs)
  filter_upwards [geoCycle_regular_ae D e hs] with x hx
  exact geoPlane_rank _ e (geoRegularOpen_subset P S hx)

end
end Bogomolov