import Bogomolov.GeoTanChow

/-! Torsion on the actual compact complex model. A compact set of
representatives makes each fixed torsion subgroup finite and gives
arbitrarily fine torsion approximations in the covering space. -/
namespace Bogomolov
open Set Module Filter Topology Metric
noncomputable section

def geoTorsion (A : Type*) [AddCommGroup A] : Set A := {x | ∃ n : ℕ, 0 < n ∧ n • x = 0}

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → ℂ}
    (D : PolarizedModel P)

include D in
theorem geo_torsion_finite {n : ℕ} (hn : 0 < n) : {x : A | n • x = 0}.Finite := by
  let V := geoLie D.toKummerPresentation
  let Γ := (geoExp D).ker
  have _ : DiscreteTopology Γ := geoExp_discrete D
  have _ := FiniteDimensional.proper_real V
  obtain ⟨K,hK,h⟩ := geoExp_compact_cover D
  let s := (fun z : V => n • z) '' K
  have hs : IsCompact s := hK.image (by fun_prop)
  have ht : (s ∩ (Γ : Set V)).Finite := Metric.finite_isBounded_inter_isClosed
    DiscreteTopology.isDiscrete hs.isBounded AddSubgroup.isClosed_of_discreteTopology
  refine (ht.image fun v => geoExp D ((n:ℝ)⁻¹ • v)).subset ?_
  intro x hx
  obtain ⟨z,rfl⟩ := geoExp_surjective D x
  obtain ⟨y,hy,he⟩ := h z
  have hy' : n • y ∈ Γ := by
    rw [show Γ = _ from rfl,AddMonoidHom.mem_ker,map_nsmul,he]
    exact hx
  refine ⟨_,⟨mem_image_of_mem _ hy,hy'⟩,?_⟩
  change geoExp D ((n:ℝ)⁻¹ • n • y) = _
  rw [← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (by positivity : (n:ℝ) ≠ 0),he]

theorem geo_torsion_lifts_dense :
    Dense ((geoExp D) ⁻¹' geoTorsion A) := by
  obtain ⟨K,hK,h⟩ := geoExp_compact_cover D
  obtain ⟨R,hR,hK'⟩ := hK.isBounded.subset_ball_lt 0 0
  intro z
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt (R / ε)
  have hn' : (0:ℝ) < n := lt_trans (by positivity) hn
  obtain ⟨y,hy,he⟩ := h (n • z)
  let w := z - (n:ℝ)⁻¹ • y
  have hmul : n • w = n • z - y := by
    unfold w
    rw [smul_sub,← Nat.cast_smul_eq_nsmul ℝ n ((n:ℝ)⁻¹ • y),smul_inv_smul₀ hn'.ne']
  refine ⟨w,⟨n,Nat.cast_pos.mp hn',?_⟩,?_⟩
  · rw [← map_nsmul,hmul,map_sub,he,sub_self]
  · rw [dist_eq_norm,show z-w = (n:ℝ)⁻¹ • y from sub_sub_cancel _ _,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn'),inv_mul_lt_iff₀ hn']
    exact (mem_ball_zero_iff.mp (hK' hy)).trans ((div_lt_iff₀ hε).mp hn)

theorem geo_torsion_dense :
    let _ := geoTopology D.toKummerPresentation
    Dense (geoTorsion A) := by
  let _ := geoTopology D.toKummerPresentation
  change Dense (geoTorsion A)
  intro x
  obtain ⟨z,rfl⟩ := geoExp_surjective D x
  exact closure_mono (image_preimage_subset _ _)
    (image_closure_subset_closure_image (geoExp_continuous D)
      ⟨z,geo_torsion_lifts_dense D z,rfl⟩)

end
end Bogomolov