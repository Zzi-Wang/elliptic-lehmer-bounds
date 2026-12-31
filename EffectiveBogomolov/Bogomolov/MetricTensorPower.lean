import Bogomolov.MetricRegularGraph

/-! The full ordered tensor power of a polarized projective model
carries quadratic addition formulas and a rigid Veronese morphism. -/

open Set MvPolynomial
namespace Bogomolov
noncomputable section

variable {I J A F : Type*} [Field F] [Fintype I] {d n : ℕ}

theorem metricVeronese_forms (n : ℕ) (p : J → MvPolynomial I F)
    (hp : ∀ j, (p j).IsHomogeneous d) :
    ∃ q : (Fin n → J) → MvPolynomial (Fin n → I) F, (∀ j, (q j).IsHomogeneous d) ∧
      ∀ x, formsEval q (veronese n x) = veronese n (formsEval p x) := by
  obtain ⟨a,ha⟩ := homogeneousEval_of_poly p hp
  let q := fun j : Fin n → J => ∑ u : Fin n → Fin d → I,
    C (∏ i, a (j i,u i)) * tensorForm (fun k i => u i k)
  refine ⟨q,fun j => IsHomogeneous.sum _ _ _ (fun _ _ => (tensorForm_hom _).C_mul _),?_⟩
  intro x
  funext j
  change eval (veronese n x) (q j) = ∏ i, eval x (p (j i))
  simp only [q,map_sum,map_mul,eval_C,eval_tensorForm,← ha,homogeneousEval]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.prod_mul_distrib]
  exact congrArg (fun z => (∏ i, a (j i,u i))*z) (Finset.prod_comm (f := fun k i => x (u i k)))

def metricVPair (w : Fin n → I × J) := (fun k => (w k).1, fun k => (w k).2)
def metricVJoin (t : (Fin n → I) × (Fin n → J)) := fun k => (t.1 k,t.2 k)

variable [AddCommGroup A] {P : A → I → F} (H : PolarizedModel P)

omit [Fintype I] [AddCommGroup A] in
theorem metricVPair_segre (n : ℕ) (x y : A) :
    veronese n (segre P x y) = segre (seriesPower P n) x y ∘ metricVPair := by
  funext k
  exact Finset.prod_mul_distrib

def PolarizedModel.tensorPower (hn : 0 < n) : PolarizedModel (seriesPower P n) := by
  let h := metricVeronese_forms n H.forms H.quadratic
  let q := h.choose
  refine ⟨⟨fun a => veronese_ne _ (H.nonzero _),closed_veronese hn H.closed,
    fun k => rename metricVPair (q (metricVJoin k)),
    fun k => (h.choose_spec.1 _).rename_isHomogeneous,?_⟩,
    separates_veronese hn H.nonzero H.separates,?_⟩
  · intro x y
    obtain ⟨c,hc,he⟩ := H.image x y
    have hv := h.choose_spec.2 (segre P x y)
    change formsEval H.forms (segre P x y) = _ at he
    rw [he,veronese_scalar] at hv
    refine ⟨c^n,pow_ne_zero _ hc,?_⟩
    funext k
    rw [eval_rename,← metricVPair_segre]
    exact (congrFun hv (metricVJoin k)).trans
      (congrArg (fun z : (Fin n → I × I) → F => ((c^n) • z) (metricVJoin k)) (metricVPair_segre (P := P) n (x+y) (x-y)))
  · exact (topology_veronese hn H.nonzero).symm ▸ H.integral

omit [Fintype I] in
theorem metricVeronese_eval (x : I → F) :
    formsEval (tensorForm (n := n)) x = veronese n x := funext (eval_tensorForm x)

def metricVeroneseHom (P : A → I → F) (n : ℕ) :
    RigidHom P (seriesPower P n) (AddMonoidHom.id A) n where
  forms := tensorForm
  homogeneous := tensorForm_hom
  image x := ⟨1,one_ne_zero,by rw [one_smul]; exact metricVeronese_eval _⟩
  origin := metricVeronese_eval _

end
end Bogomolov
