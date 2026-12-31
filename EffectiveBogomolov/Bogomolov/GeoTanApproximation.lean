import Bogomolov.GeoTanCharacters

/-! Approximation in finitely many coordinates. A polynomial separates
the chosen point from the other candidates in its normalization fibre.
An approximating sequence of characters has a subsequence converging
to that point in all prescribed coordinates. -/
namespace Bogomolov
open Set Module MvPolynomial Filter Topology
noncomputable section
variable {I R : Type*} [Fintype I]

theorem geo_separator (s : I → Finset ℂ) (x : I → ℂ) :
    ∃ f : MvPolynomial I ℂ, eval x f = 0 ∧
      ∀ y : I → ℂ, (∀ i, y i ∈ s i) → eval y f = 0 → y = x := by
  classical
  let L := fun i (a : ℂ) => C ((x i-a)⁻¹) * (X i - C a)
  let g := fun i => ∏ a ∈ (s i).erase (x i), L i a
  refine ⟨1 - ∏ i, g i,?_,fun y hy he => ?_⟩
  · have h (i) : eval x (g i) = 1 := by
      rw [show g i = ∏ a ∈ (s i).erase (x i), L i a from rfl,map_prod]
      refine Finset.prod_eq_one fun a ha => ?_
      have hne : x i ≠ a := (Finset.mem_erase.mp ha).1.symm
      simp only [L,map_mul,map_sub,eval_C,eval_X,inv_mul_cancel₀ (sub_ne_zero.mpr hne)]
    rw [map_sub,map_one,map_prod,Finset.prod_eq_one (fun i _ => h i),sub_self]
  · funext i
    by_contra h
    have hm : y i ∈ (s i).erase (x i) := Finset.mem_erase.mpr ⟨h,hy i⟩
    have hz : eval y (g i) = 0 := by
      unfold g
      rw [map_prod]
      exact Finset.prod_eq_zero hm (by simp [L])
    rw [map_sub,map_one,map_prod,Finset.prod_eq_zero (Finset.mem_univ i) hz,sub_zero] at he
    exact one_ne_zero he

variable [CommRing R] [Algebra ℂ R] [IsDomain R] [Algebra.FiniteType ℂ R]

theorem geo_character_approximation (x : R →ₐ[ℂ] ℂ) {f : R} (hf : f ≠ 0) (v : I → R) :
    ∃ p : ℕ → R →ₐ[ℂ] ℂ, (∀ n, p n f ≠ 0) ∧
      Tendsto (fun n => p n ∘ v) atTop (𝓝 (x ∘ v)) := by
  classical
  obtain ⟨m,j,hj,hi⟩ := exists_integral_inj_algHom_of_fg ℂ R
  let B := MvPolynomial (Fin m) ℂ
  let _ := j.toRingHom.toAlgebra
  have _ : IsScalarTower ℂ B R :=
    IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  have _ : Algebra.IsIntegral B R := algebraMap_isIntegral_iff.mp hi
  have _ : Module.IsTorsionFree B R := Module.isTorsionFree_iff_algebraMap_injective.mpr hj
  let g := fun i => minpoly B (v i)
  have hm (i) : (g i).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  let t := geoParameter (Fin m) x
  let s := fun i => ((g i).map (eval t)).roots.toFinset
  obtain ⟨b,hb₀,hb⟩ := geo_separator s (x ∘ v)
  let u : R := aeval v b
  have hval (q : R →ₐ[ℂ] ℂ) : eval (q ∘ v) b = q u := by
    unfold u
    rw [comp_aeval_apply,aeval_eq_eval]
    rfl
  have hz : x u = 0 := (hval x).symm.trans hb₀
  obtain ⟨p,hp,hp',hp''⟩ := geo_approximate_one (Fin m) x hf u
  obtain ⟨y,φ,hφ,hy,hy'⟩ := geo_bounded_roots g hm hp' (fun n => p n ∘ v)
    (fun n i => geoParameter_root (Fin m) (p n) (v i))
  have hmem (i) : y i ∈ s i :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ((hm i).map _).ne_zero).mpr (hy' i))
  have hlim : Tendsto (fun n => eval (p (φ n) ∘ v) b) atTop (𝓝 (eval y b)) :=
    b.continuous_eval.continuousAt.tendsto.comp hy
  simp only [hval] at hlim
  have he : eval y b = 0 :=
    (tendsto_nhds_unique hlim (hp''.comp hφ.tendsto_atTop)).trans hz
  rw [hb y hmem he] at hy
  exact ⟨p ∘ φ,fun n => hp _,hy⟩

end
end Bogomolov