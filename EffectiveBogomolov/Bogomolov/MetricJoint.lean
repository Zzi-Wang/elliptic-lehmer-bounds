import Bogomolov.MetricRows

/-! Joint tensor embeddings by homomorphisms into a polarized group.
The source can itself be a product; the maps may have kernels. -/

open Set Module MvPolynomial
namespace Bogomolov
noncomputable section

variable {I J A Y F ι : Type*} [Field F] [Fintype ι] [AddCommGroup A] [AddCommGroup Y]
    {P : A → I → F} {R : Y → J → F} (u : ι → Y →+ A)

def metricJoint (P : A → I → F) (u : ι → Y →+ A) (x : Y) (w : ι → I) :=
  ∏ i, P (u i x) (w i)

theorem metricJoint_nonzero (hp : ∀ x, P x ≠ 0) (x : Y) : metricJoint P u x ≠ 0 :=
  metricTensorPoint_nonzero (v := fun i => P (u i x)) (fun _ => hp _)

theorem metricJoint_segre (P : A → I → F) (x y : Y) :
    metricTensorPoint (fun i => segre P (u i x) (u i y)) =
      segre (metricJoint P u) x y ∘ metricFamilyPair := by
  funext k
  exact Finset.prod_mul_distrib

theorem metricJoint_regular {d : ι → ℕ}
    (h : ∀ i, RegularSeries R (P ∘ u i) (d i)) :
    RegularSeries R (metricJoint P u) (∑ i, d i) := by
  intro x
  choose c hc he using fun i => h i x
  refine ⟨fun a => ∏ i, c i a,Finset.prod_ne_zero_iff.mpr (fun _ _ => hc _),fun w => ?_⟩
  have h' := metricTensorSeries_prod (d := d)
    (f := fun i => c i * (fun y => P (u i y) (w i))) (fun i => he i _) Finset.univ
  convert h' using 1
  funext y
  simp [metricJoint,Finset.prod_mul_distrib]

variable [Fintype I] [Fintype J] (H : PolarizedModel P) (G : PolarizedModel R)
    {d : ℕ} (hR : RegularSeries R (metricJoint P u) d) (h : MetricRows R (metricJoint P u))

def metricJointModel (hR : RegularSeries R (metricJoint P u) d) (h : MetricRows R (metricJoint P u)) :
    PolarizedModel (metricJoint P u) := by
  classical
  let f := metricTensorPoint_forms ι H.forms H.quadratic
  let q := f.choose
  have hn := metricJoint_nonzero u H.nonzero
  refine ⟨⟨hn,h.closed hn hR G.closed,
    fun k => rename metricFamilyPair (q (metricFamilyJoin k)),
    fun k => (f.choose_spec.1 _).rename_isHomogeneous,?_⟩,
    h.separates hn G.separates,?_⟩
  · intro x y
    choose c hc he using fun i => H.image (u i x) (u i y)
    have ht := f.choose_spec.2 (fun i => segre P (u i x) (u i y))
    have hu (i) : formsEval H.forms (segre P (u i x) (u i y)) =
        c i • segre P (u i (x+y)) (u i (x-y)) := by rw [map_add,map_sub]; exact he i
    simp_rw [hu] at ht
    rw [metricTensorPoint_smul,metricJoint_segre,metricJoint_segre] at ht
    refine ⟨∏ i, c i,Finset.prod_ne_zero_iff.mpr (fun _ _ => hc _),?_⟩
    funext k
    rw [eval_rename]
    exact congrFun ht (metricFamilyJoin k)
  · rw [h.topology hn hR]
    exact G.integral

variable (v : ι → (A × A) →+ A)

omit [Fintype I] in
theorem metricJoint_rows (P : A → I → F) {i j : ι} (hne : i ≠ j)
    (h₁ : v i = AddMonoidHom.fst A A) (h₂ : v j = AddMonoidHom.snd A A) :
    MetricRows (segreSquare P) (metricJoint P v) := by
  classical
  intro w
  let ρ := fun a : I × I => Function.update (Function.update w i a.1) j a.2
  let t := (Finset.univ.erase j).erase i
  let c := fun x => ∏ k ∈ t, P (v k x) (w k)
  refine ⟨ρ,c,⟨(w i,w j),by simp [ρ]⟩,fun x => ?_⟩
  funext a
  rw [Function.comp_apply,metricJoint,← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
    ← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ i⟩)]
  have hπ (k) (hk : k ∈ t) : ρ a k = w k := by
    obtain ⟨hi,hj⟩ := Finset.mem_erase.mp hk
    simp [ρ,hi,(Finset.mem_erase.mp hj).1]
  have hh : (∏ k ∈ t, P (v k x) (ρ a k)) = c x :=
    Finset.prod_congr rfl fun k hk => congrArg (P (v k x)) (hπ k hk)
  rw [hh,h₁,h₂]
  simp [segreSquare,ρ,hne,segre,mul_assoc]

omit [Fintype I] [Fintype J] in
theorem metricJoint_map {L : Type*} [Field L] (τ : F →+* L) (P : A → I → F) (y : Y) :
    τ ∘ metricJoint P u y = metricJoint (fun x => τ ∘ P x) u y := by
  funext w
  simp [metricJoint]

end
end Bogomolov
