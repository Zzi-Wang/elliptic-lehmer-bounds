import Bogomolov.GeoTanFiberPoly
import Bogomolov.GeoTanArea
import Mathlib.Topology.Algebra.MvPolynomial

/-! Generic uniform finiteness of all coordinate projections in an
affine chart. Exceptional algebraic subsets have Haar measure zero,
by slicing along lines through a point off the hypersurface. -/
namespace Bogomolov
open Set Module Filter Topology Metric MeasureTheory MeasureTheory.Measure MvPolynomial
noncomputable section
variable {I J : Type*}

theorem geo_line_roots {x : J → ℂ} {f : MvPolynomial J ℂ} (hx : eval x f ≠ 0)
    (y : J → ℂ) : {t : ℝ | eval (AffineMap.homothety x t y) f = 0}.Finite := by
  let L := fun j => Polynomial.X * Polynomial.C (y j - x j) + Polynomial.C (x j)
  have he (t : ℝ) (g : MvPolynomial J ℂ) :
      Polynomial.eval (t:ℂ) (aeval L g) = eval (AffineMap.homothety x t y) g := by
    induction g using MvPolynomial.induction_on with
    | C c =>
      rw [aeval_C,Polynomial.algebraMap_apply,Polynomial.eval_C,eval_C]
      rfl
    | add g h hg hh => rw [map_add,Polynomial.eval_add,hg,hh,map_add]
    | mul_X g i hg =>
      rw [map_mul,Polynomial.eval_mul,hg,map_mul,aeval_X,eval_X]
      simp only [L,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
        AffineMap.homothety_apply,vsub_eq_sub,vadd_eq_add,Pi.add_apply,Pi.smul_apply,
        Pi.sub_apply,Complex.real_smul]
  have hn : aeval L f ≠ 0 := by
    intro h
    have h' := he 0 f
    rw [h,Polynomial.eval_zero] at h'
    exact hx (by simpa using h'.symm)
  refine ((Polynomial.finite_setOfPred_isRoot hn).preimage Complex.ofReal_injective.injOn).subset ?_
  intro t ht
  exact (he t f).trans ht

theorem geo_polynomial_ae [Fintype J] (μ : Measure (J → ℂ)) [μ.IsAddHaarMeasure]
    {f : MvPolynomial J ℂ} (hf : f ≠ 0) :
    ∀ᵐ z ∂μ, eval z f ≠ 0 := by
  have hex : ∃ x, eval x f ≠ 0 := by
    by_contra! h
    exact hf (MvPolynomial.funext fun z => (h z).trans (map_zero _).symm)
  obtain ⟨x,hx⟩ := hex
  have hl (y : J → ℂ) : ∀ᵐ t : ℝ, eval (AffineMap.homothety x t y) f ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    exact (geo_line_roots hx y).measure_zero volume
  have hc : Continuous (fun p : (J → ℂ) × ℝ => AffineMap.homothety x p.2 p.1) := by
    simp only [AffineMap.homothety_apply,vsub_eq_sub,vadd_eq_add]
    fun_prop
  have hm : MeasurableSet {p : (J → ℂ) × ℝ | eval (AffineMap.homothety x p.2 p.1) f ≠ 0} :=
    (isOpen_ne_fun (f.continuous_eval.comp hc) continuous_const).measurableSet
  have h : ∀ᵐ t : ℝ, ∀ᵐ y ∂μ, eval (AffineMap.homothety x t y) f ≠ 0 :=
    (ae_ae_comm hm).mp (ae_of_all μ hl)
  obtain ⟨t,ht,hn⟩ := (h.and (ae_ne volume 0)).exists
  have hs : Function.Surjective (AffineMap.homothety x t) := by
    intro y
    refine ⟨AffineMap.homothety x t⁻¹ y,?_⟩
    rw [← AffineMap.homothety_mul_apply,mul_inv_cancel₀ hn]
    simp
  rw [ae_iff] at ht ⊢
  let Z := {z | ¬ eval z f ≠ 0}
  have ht' : μ (AffineMap.homothety x t ⁻¹' Z) = 0 := ht
  have hv := μ.addHaar_image_homothety x t (AffineMap.homothety x t ⁻¹' Z)
  rw [image_preimage_eq_inter_range,hs.range_eq,inter_univ,ht',mul_zero] at hv
  exact hv

variable [Fintype I] {A : Type*} {P : A → I → ℂ} {S : Set A}

theorem geo_fiber_bound {a : ℂ} (ha : a ≠ 0)
    (i : I) (j : Fin (dimension P S) → I)
    (μ : Measure (Fin (dimension P S) → ℂ)) [μ.IsAddHaarMeasure] :
    ∃ N : ℕ, ∀ᵐ y ∂μ, ∃ R : Finset (I → ℂ), R.card ≤ N ∧
      ∀ z ∈ geoSliceSet (locusIdeal P S) i a, z ∘ j = y → z ∈ R := by
  classical
  choose g n hg hn using fun k => geo_fiber_candidates (P := P) (S := S) ha i j k
  refine ⟨∏ k, n k,?_⟩
  have h : ∀ᵐ y ∂μ, ∀ k, eval y (g k) ≠ 0 :=
    eventually_all.mpr fun k => geo_polynomial_ae μ (hg k)
  filter_upwards [h] with y hy
  choose R hr hm using fun k => hn k y (hy k)
  refine ⟨Fintype.piFinset R,?_,fun z hz h => ?_⟩
  · rw [Fintype.card_piFinset]
    exact Finset.prod_le_prod fun k _ => hr k
  · exact Fintype.mem_piFinset.mpr fun k => hm k z hz h

end
end Bogomolov