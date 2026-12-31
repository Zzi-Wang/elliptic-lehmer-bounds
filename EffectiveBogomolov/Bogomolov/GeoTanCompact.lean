import Bogomolov.GeoTanLie

/-! Compactness, separation and countability for the complex group.
The compactness proof parametrizes the group by the link of its
homogeneous ideal in the unit sphere. -/
namespace Bogomolov
open Set Filter Topology Module Metric MvPolynomial
noncomputable section
variable {I A : Type*} [Fintype I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P)

def geoLink (P : A → I → ℂ) :=
  sphere (0 : I → ℂ) 1 ∩ {z | ∀ f ∈ locusIdeal P univ, eval z f = 0}

omit [AddCommGroup A] in
theorem geoLink_compact (P : A → I → ℂ) : IsCompact (geoLink P) := by
  apply (isCompact_sphere _ _).inter_right
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun _ =>
    isClosed_eq f.continuous_eval continuous_const

omit [AddCommGroup A] in
theorem geoLink_ne (z : geoLink P) : z.val ≠ 0 := by
  have hn := z.prop.1
  intro h
  rw [h,mem_sphere,dist_self] at hn
  exact zero_ne_one hn

theorem geo_compact :
    let _ := geoTopology D.toKummerPresentation
    CompactSpace A := by
  let _ := geoTopology D.toKummerPresentation
  have _ : CompactSpace (geoLink P) := isCompact_iff_compactSpace.mp (geoLink_compact P)
  let q : geoLink P → A := fun z => geoPull P z.val
  have hq (z : geoLink P) : ∃ c : ℂ, c ≠ 0 ∧ z.val = c • P (q z) :=
    geoPull_rep D.toKummerPresentation (geoLink_ne z) z.prop.2
  have hc : Continuous q := by
    apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨c,hc,he⟩ := hq z
    exact geo_tendsto_scaled D.toKummerPresentation continuous_subtypeVal.continuousAt
      (Eventually.of_forall hq) hc he
  refine Function.Surjective.compactSpace hc ?_
  intro x
  let c := ((‖P x‖ : ℂ))⁻¹
  have hp : ‖P x‖ ≠ 0 := norm_ne_zero_iff.mpr (D.nonzero x)
  have hn : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hp)
  have h : c • P x ∈ geoLink P := by
    refine ⟨?_,geo_scaled_point (mem_univ _) _⟩
    rw [mem_sphere,dist_zero_right,norm_smul]
    simp only [c,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hp]
  exact ⟨⟨_,h⟩,geoPull_eq D hn rfl⟩

theorem geo_second_countable :
    let _ := geoTopology D.toKummerPresentation
    SecondCountableTopology A := by
  let _ := geoTopology D.toKummerPresentation
  have _ : SecondCountableTopology (Projectivization ℂ (I → ℂ)) :=
    Projectivization.isOpenQuotientMap_mk'.secondCountableTopology
  exact (IsInducing.induced (geoClass D.toKummerPresentation)).secondCountableTopology

theorem geo_hausdorff :
    let _ := geoTopology D.toKummerPresentation
    T2Space A := by
  let _ := geoTopology D.toKummerPresentation
  have _ := geo_topological_group D
  obtain ⟨a,_,_⟩ := geo_ambient_atlas D
  let _ := a
  have _ := ChartedSpace.t1Space (geoLie D.toKummerPresentation) A
  infer_instance

end
end Bogomolov
