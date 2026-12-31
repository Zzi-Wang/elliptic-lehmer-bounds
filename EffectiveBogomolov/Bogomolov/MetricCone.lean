import Bogomolov.MetricCompletion

/-! Extension from the coordinate vectors of the presentation to the
entire cone, including points over larger fields. The equations of the
cone are the homogeneous vanishing equations of the presentation,
independent of the lift and its certificate. -/

open MvPolynomial Projectivization
namespace Bogomolov
noncomputable section

variable {I J K L A B : Type*} [Field K] [Field L] {m d : ℕ}
    {P : A → I → K} {T : B → J → K}

/-- Nonzero vectors on the affine cone over the projective closure. -/
def metricCone (P : A → I → K) : Set (I → K) :=
  {x | x ≠ 0 ∧ ∀ f ∈ equations P, eval x f = 0}

theorem metricCone_mk (hn : ∀ a, P a ≠ 0) (a : A) : P a ∈ metricCone P :=
  ⟨hn a,fun _ hf => hf.2 a⟩

theorem metricCone_scale {x : I → K} (hx : x ∈ metricCone P) {c : K} (hc : c ≠ 0) :
    c • x ∈ metricCone P := by
  refine ⟨smul_ne_zero hc hx.1,fun f hf => ?_⟩
  obtain ⟨d,hd⟩ := hf.1
  rw [hd.eval_smul,hx.2 f hf,mul_zero]

theorem metricCone_eval {x : I → K} (hx : x ∈ metricCone P)
    {f g : MvPolynomial I K} (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (he : ∀ a, eval (P a) f = eval (P a) g) : eval x f = eval x g := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact hx.2 _ ⟨⟨_,hf.sub hg⟩,fun a => by rw [map_sub,he,sub_self]⟩

theorem metricCone_image {x : I → K} (hx : x ∈ metricCone P)
    {p : J → MvPolynomial I K} (hp : ∀ j, (p j).IsHomogeneous d)
    (he : ∀ a, ∃ b : B, ∃ c : K, (fun j => eval (P a) (p j)) = c • T b)
    (hn : (fun j => eval x (p j)) ≠ 0) :
    (fun j => eval x (p j)) ∈ metricCone T := by
  refine ⟨hn,fun f hf => ?_⟩
  obtain ⟨k,hk⟩ := hf.1
  rw [← eval_substitute]
  refine hx.2 _ ⟨⟨_,hk.aeval p hp⟩,fun a => ?_⟩
  obtain ⟨b,c,hc⟩ := he a
  rw [eval_substitute,hc,hk.eval_smul,hf.2,mul_zero]

variable [Fintype I]

def tensorPolynomial (a : J × (Fin d → I) → K) (j : J) : MvPolynomial I K :=
  ∑ u : Fin d → I, C (a (j,u)) * ∏ k, X (u k)

theorem tensorPolynomial_homogeneous (a : J × (Fin d → I) → K) (j : J) :
    (tensorPolynomial a j).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro u _
  apply IsHomogeneous.C_mul
  simpa using IsHomogeneous.prod Finset.univ (fun k => X (u k) : Fin d → MvPolynomial I K)
    (fun _ => 1) (fun _ _ => isHomogeneous_X _ _)

theorem tensorPolynomial_eval (a : J × (Fin d → I) → K) (x : I → K) (j : J) :
    eval x (tensorPolynomial a j) = homogeneousEval a x j := by
  simp [tensorPolynomial,homogeneousEval]

theorem tensorPolynomial_map (a : J × (Fin d → I) → K) (σ : K →+* L) (j : J) :
    MvPolynomial.map σ (tensorPolynomial a j) = tensorPolynomial (σ ∘ a) j := by
  simp [tensorPolynomial]

variable (Q : QuarticLift I K m)

def QuarticLift.forms (Q : QuarticLift I K m) := tensorPolynomial Q.coeff

theorem QuarticLift.forms_homogeneous (i : I) : (Q.forms i).IsHomogeneous 4 :=
  tensorPolynomial_homogeneous _ _

theorem QuarticLift.eval_forms (x : I → K) : (fun i => eval x (Q.forms i)) = Q.step x :=
  funext (tensorPolynomial_eval _ x)

theorem QuarticLift.eval_forms_map (σ : K →+* L) (x : I → L) :
    (fun i => eval x (MvPolynomial.map σ (Q.forms i))) = (Q.map σ).step x := by
  simp only [QuarticLift.forms,tensorPolynomial_map,tensorPolynomial_eval]
  rfl

theorem QuarticLift.certified_cone (he : ∀ a, Q.certified (P a)) {x : I → K}
    (hx : x ∈ metricCone P) : Q.certified x := by
  intro i
  let p := ∑ j, tensorPolynomial Q.inverse (i,j) * Q.forms j
  have hp : p.IsHomogeneous (m+4) :=
    IsHomogeneous.sum _ _ _ (fun j _ =>
      (tensorPolynomial_homogeneous _ _).mul (Q.forms_homogeneous j))
  have h (y : I → K) : eval y p = ∑ j, homogeneousEval Q.inverse y (i,j) * Q.step y j := by
    simp only [p,map_sum,map_mul,tensorPolynomial_eval,QuarticLift.forms,QuarticLift.step]
  rw [← h,← show eval x (X i) = x i from eval_X i,← map_pow]
  exact metricCone_eval hx hp (isHomogeneous_X_pow _ _) fun a => by
    rw [h,map_pow,eval_X,he a i]

variable [AddCommGroup A]

theorem QuarticLift.represents_map (h : Q.represents P) (σ : K →+* L) :
    (Q.map σ).represents (fun a => σ ∘ P a) := by
  refine ⟨fun a => ((Q.valid_map_iff σ (P a)).mpr (Q.valid_of_represents h a)).1,
    fun a => (Q.certified_map_iff σ _).mpr (h.2.1 a),fun a => ?_⟩
  obtain ⟨c,hc,he⟩ := h.2.2 a
  refine ⟨σ c,(map_ne_zero σ).mpr hc,?_⟩
  rw [Q.step_map,he]
  ext
  simp

theorem QuarticLift.step_cone (h : Q.represents P) {x : I → K}
    (hx : x ∈ metricCone P) : Q.step x ∈ metricCone P := by
  rw [← Q.eval_forms]
  apply metricCone_image hx Q.forms_homogeneous
  · intro a
    obtain ⟨c,_,he⟩ := h.2.2 a
    exact ⟨2 • a,c,(Q.eval_forms _).trans he⟩
  · rw [Q.eval_forms]
    exact Q.step_nonzero hx.1 (Q.certified_cone h.2.1 hx)

theorem QuarticLift.iterate_cone (h : Q.represents P) {x : I → K}
    (hx : x ∈ metricCone P) (n : ℕ) : Q.step^[n] x ∈ metricCone P := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact Q.step_cone h ih

theorem QuarticLift.valid_cone (h : Q.represents P) {x : I → K}
    (hx : x ∈ metricCone P) : Q.valid x :=
  ⟨hx.1,fun n => Q.certified_cone h.2.1 (Q.iterate_cone h hx n)⟩

theorem QuarticLift.valid_cone_map (h : Q.represents P) (σ : K →+* L) {x : I → L}
    (hx : x ∈ metricCone (fun a => σ ∘ P a)) : (Q.map σ).valid x :=
  (Q.map σ).valid_cone (Q.represents_map h σ) hx

end
end Bogomolov
