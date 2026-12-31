import Bogomolov.MetricRegularGraph

/-! Simultaneous tensor coordinates for any finite collection of
endomorphisms. Indexed families retain multiplicities. -/

open Set Module MvPolynomial
namespace Bogomolov
noncomputable section

variable {I J A F ι : Type*} [Field F] [Fintype ι] {d : ℕ}

def metricTensorPoint (v : ι → I → F) (w : ι → I) := ∏ i, v i (w i)

theorem metricTensorPoint_nonzero {v : ι → I → F} (h : ∀ i, v i ≠ 0) :
    metricTensorPoint v ≠ 0 := by
  choose w hw using fun i => Function.ne_iff.mp (h i)
  exact Function.ne_iff.mpr ⟨w,Finset.prod_ne_zero_iff.mpr fun i _ => hw i⟩

theorem metricTensorPoint_smul (v : ι → I → F) (c : ι → F) :
    metricTensorPoint (fun i => c i • v i) = (∏ i, c i) • metricTensorPoint v := by
  funext w
  simp [metricTensorPoint,Finset.prod_mul_distrib]

theorem metricTensorPoint_map {L : Type*} [Field L] (σ : F →+* L) (v : ι → I → F) :
    metricTensorPoint (fun i => σ ∘ v i) = σ ∘ metricTensorPoint v := by
  funext w
  simp [metricTensorPoint]

theorem metricTensorPoint_norm [Finite I] (w : AbsoluteValue F ℝ) (v : ι → I → F) :
    coordNorm w (metricTensorPoint v) = ∏ i, coordNorm w (v i) := by
  unfold coordNorm metricTensorPoint
  simp_rw [map_prod,Real.iSup_prod_eq_prod_iSup_of_nonnegHomClass w (x := v)]

theorem metricTensorPoint_log [Finite I] (w : AbsoluteValue F ℝ) {v : ι → I → F}
    (hv : ∀ i, v i ≠ 0) :
    coordLog w (metricTensorPoint v) = ∑ i, coordLog w (v i) := by
  rw [coordLog,metricTensorPoint_norm,Real.log_prod (fun i _ => (coordNorm_pos w (hv i)).ne')]
  rfl

theorem metricTensorPoint_forms [Fintype I] (ι : Type*) [Fintype ι]
    (p : J → MvPolynomial I F) (hp : ∀ j, (p j).IsHomogeneous d) :
    ∃ q : (ι → J) → MvPolynomial (ι → I) F, (∀ j, (q j).IsHomogeneous d) ∧
      ∀ v, formsEval q (metricTensorPoint v) = metricTensorPoint (fun i => formsEval p (v i)) := by
  classical
  obtain ⟨a,ha⟩ := homogeneousEval_of_poly p hp
  let q := fun j : ι → J => ∑ u : ι → Fin d → I,
    C (∏ i, a (j i,u i)) * tensorForm (fun k i => u i k)
  refine ⟨q,fun j => IsHomogeneous.sum _ _ _ (fun _ _ => (tensorForm_hom _).C_mul _),?_⟩
  intro v
  funext j
  change eval (metricTensorPoint v) (q j) = ∏ i, eval (v i) (p (j i))
  simp only [q,map_sum,map_mul,eval_C,eval_tensorForm,← ha,homogeneousEval]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.prod_mul_distrib]
  exact congrArg (fun z => (∏ i, a (j i,u i))*z)
    (Finset.prod_comm (f := fun k i => v i (u i k)))

variable [AddCommGroup A]

def metricFamily (P : A → I → F) (u : ι → AddMonoid.End A) (x : A) (w : ι → I) :=
  ∏ i, P (u i x) (w i)

theorem metricFamily_nonzero {P : A → I → F} (hp : ∀ x, P x ≠ 0)
    (u : ι → AddMonoid.End A) (x : A) : metricFamily P u x ≠ 0 :=
  metricTensorPoint_nonzero (v := fun i => P (u i x)) (fun _ => hp _)

end
end Bogomolov
