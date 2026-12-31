import Bogomolov.GeoTanExtendedLaw

/-! Splitting the coefficients of a homogeneous polynomial across a
field extension. In particular, no new equations on the original
points appear after extending the field. -/
namespace Bogomolov
open MvPolynomial Module Set
noncomputable section
variable {I J A F L : Type*} [Field F] [Field L] [Algebra F L]

def geoSplitPoly (w : L →ₗ[F] F) (f : MvPolynomial I L) :=
  ∑ d ∈ f.support, monomial d (w (f.coeff d))

theorem geoSplitPoly_hom (w : L →ₗ[F] F) {f : MvPolynomial I L} {n : ℕ}
    (hf : f.IsHomogeneous n) : (geoSplitPoly w f).IsHomogeneous n := by
  apply IsHomogeneous.sum
  intro d hd
  apply isHomogeneous_monomial
  exact by_contra fun h => mem_support_iff.mp hd (hf.coeff_eq_zero h)

theorem geoSplitPoly_eval (w : L →ₗ[F] F) (f : MvPolynomial I L) (v : I → F) :
    eval v (geoSplitPoly w f) = w (eval (algebraMap F L ∘ v) f) := by
  rw [eval_eq (algebraMap F L ∘ v),map_sum,geoSplitPoly,map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [eval_monomial]
  let a := ∏ i ∈ d.support, v i ^ d i
  have he : (∏ i ∈ d.support, (algebraMap F L ∘ v) i ^ d i) = algebraMap F L a := by
    simp only [a,Function.comp_apply,map_prod,map_pow]
  rw [he,mul_comm (f.coeff d),← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  rfl

theorem geoSplitPoly_sum (b : Basis J F L) (f : MvPolynomial I L) :
    ∃ t : Finset J, f = ∑ j ∈ t,
      C (b j) * MvPolynomial.map (algebraMap F L) (geoSplitPoly (b.coord j) f) := by
  classical
  let t := f.support.biUnion fun d => (b.repr (f.coeff d)).support
  refine ⟨t,?_⟩
  simp only [geoSplitPoly,map_sum,Finset.mul_sum,map_monomial,C_mul_monomial]
  rw [Finset.sum_comm]
  refine f.as_sum.trans (Finset.sum_congr rfl fun d hd => ?_)
  rw [← map_sum]
  apply congrArg (monomial d)
  have hs : (b.repr (f.coeff d)).support ⊆ t :=
    Finset.subset_biUnion_of_mem (fun d => (b.repr (f.coeff d)).support) hd
  have he := b.linearCombination_repr (f.coeff d)
  rw [Finsupp.linearCombination_apply,Finsupp.sum_of_support_subset _ hs _ (by simp)] at he
  simpa only [Basis.coord_apply,Algebra.smul_def,mul_comm] using he.symm

theorem geo_scalar_equations (P : A → I → F) {f : MvPolynomial I L}
    (hf : f ∈ equations (fun x => algebraMap F L ∘ P x)) :
    f ∈ Ideal.map (MvPolynomial.map (algebraMap F L)) (Ideal.span (equations P)) := by
  obtain ⟨⟨n,hn⟩,he⟩ := hf
  let b := Module.Free.chooseBasis F L
  obtain ⟨t,ht⟩ := geoSplitPoly_sum b f
  rw [ht]
  refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _
    (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨⟨n,geoSplitPoly_hom _ hn⟩,?_⟩))
  intro x
  rw [geoSplitPoly_eval,he x,map_zero]

theorem geo_scalar_locus (P : A → I → F) (S : Set A) :
    locusIdeal (fun x => algebraMap F L ∘ P x) S =
    Ideal.map (MvPolynomial.map (algebraMap F L)) (locusIdeal P S) := by
  refine le_antisymm (Ideal.span_le.mpr fun _ hf =>
    geo_scalar_equations (fun x : S => P x) hf) ?_
  apply Ideal.map_le_iff_le_comap.mpr
  apply Ideal.span_le.mpr
  rintro f ⟨⟨n,hn⟩,he⟩
  refine Ideal.subset_span ⟨⟨n,hn.map _⟩,fun x => ?_⟩
  rw [eval_map,← eval₂_comp,he x,map_zero]

theorem geo_scalar_continuous (P : A → I → F) :
    @Continuous A A (zariski P) (zariski (fun x => algebraMap F L ∘ P x)) id := by
  apply continuous_def.mpr
  intro s hs x hx
  obtain ⟨n,f,hf,hx',h⟩ := hs x hx
  let b := Module.Free.chooseBasis F L
  have hw : ∃ i, b.coord i (eval (algebraMap F L ∘ P x) f) ≠ 0 := by
    by_contra! hn
    apply hx'
    apply b.repr.injective
    rw [map_zero]
    exact Finsupp.ext fun i => hn i
  obtain ⟨i,hi⟩ := hw
  refine ⟨n,geoSplitPoly (b.coord i) f,geoSplitPoly_hom _ hf,?_,fun y hy => h y ?_⟩
  · rw [geoSplitPoly_eval]
    exact hi
  · intro h
    exact hy (by rw [geoSplitPoly_eval,h,map_zero])

end
end Bogomolov
