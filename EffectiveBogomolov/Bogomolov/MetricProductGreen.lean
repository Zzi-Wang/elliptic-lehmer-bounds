import Bogomolov.MetricProduct

/-! The canonical metric of a Segre product is the exterior tensor
product. This identity holds on all extended cone points. -/

open MvPolynomial
namespace Bogomolov
noncomputable section

variable {I J K L A B : Type*} [Field K] [Field L] {d m n l : ℕ}
    {P : A → I → K} {T : B → J → K}

theorem boxCoords_map (σ : K →+* L) (x : I → K) (y : J → K) :
    σ ∘ boxCoords x y = boxCoords (σ ∘ x) (σ ∘ y) := by
  ext; simp [boxCoords]

theorem metricCone_segre_eval {p : MvPolynomial (I × J) K} {f : MvPolynomial I K}
    {g : MvPolynomial J K} (hp : p.IsHomogeneous d) (hf : f.IsHomogeneous d)
    (hg : g.IsHomogeneous d)
    (he : ∀ a b, eval (boxCoords (P a) (T b)) p = eval (P a) f * eval (T b) g)
    {x : I → K} {y : J → K} (hx : x ∈ metricCone P) (hy : y ∈ metricCone T) :
    eval (boxCoords x y) p = eval x f * eval y g := by
  have h (a : A) : eval (boxCoords (P a) y) p = eval (P a) f * eval y g := by
    let q (u : I × J) : MvPolynomial J K := C (P a u.1) * X u.2
    have hq (z : J → K) : (fun k => eval z (q k)) = boxCoords (P a) z := by
      ext; simp [q,boxCoords]
    have eq := metricCone_eval hy (show (aeval q p).IsHomogeneous d from by
      simpa using hp.aeval q (fun _ => isHomogeneous_C_mul_X ..))
      (hg.C_mul (eval (P a) f)) (fun b => by
        rw [eval_substitute,hq,map_mul,eval_C,he])
    rwa [eval_substitute,hq,map_mul,eval_C] at eq
  let q (u : I × J) : MvPolynomial I K := C (y u.2) * X u.1
  have hq (z : I → K) : (fun k => eval z (q k)) = boxCoords z y := by
    ext; simp [q,boxCoords,mul_comm]
  have eq := metricCone_eval hx (show (aeval q p).IsHomogeneous d from by
      simpa using hp.aeval q (fun _ => isHomogeneous_C_mul_X ..))
    (hf.C_mul (eval y g)) (fun a => by
      rw [eval_substitute,hq,map_mul,eval_C,h,mul_comm])
  rwa [eval_substitute,hq,map_mul,eval_C,mul_comm] at eq

variable [Fintype I] [Fintype J] [AddCommGroup A] [AddCommGroup B]
    (Q : QuarticLift I K m) (R : QuarticLift J K n) (D : QuarticLift (I × J) K l)
    (hQ : Q.rigid P) (hR : R.rigid T) (hD : D.rigid (segreProduct P T))
    (H : PolarizedModel P) (G : PolarizedModel T) [IsAlgClosed K]

include H G hQ hR hD

theorem rigid_product_step (a : A) (b : B) :
    D.step (boxCoords (P a) (T b)) = boxCoords (Q.step (P a)) (R.step (T b)) := by
  obtain ⟨p,hp,he⟩ := segre_forms Q.forms R.forms Q.forms_homogeneous R.forms_homogeneous
  have hc (x : A × B) : (fun k => eval (segreProduct P T x) (p k)) =
      boxCoords (Q.step (P x.1)) (R.step (T x.2)) := by
    rw [segreProduct,he,Q.eval_forms,R.eval_forms]
  have h (x : A × B) : ∃ c : K, c ≠ 0 ∧ (fun k => eval (segreProduct P T x) (p k)) =
      c • segreProduct P T (2 • x) := by
    obtain ⟨u,hu,hu'⟩ := hQ.1.2.2 x.1
    obtain ⟨v,hv,hv'⟩ := hR.1.2.2 x.2
    exact ⟨u*v,mul_ne_zero hu hv,by rw [hc,hu',hv',boxCoords_scale]; rfl⟩
  have h₀ : (fun k => eval (segreProduct P T 0) (p k)) = segreProduct P T 0 := by
    rw [hc,Prod.fst_zero,Prod.snd_zero,hQ.2,hR.2]
    rfl
  let M := H.productModel G
  obtain ⟨k,E,hE,hE'⟩ := rigid_lift_of_forms M.closed M.nonzero p hp h h₀
  exact (M.rigid_step D E hD hE (a,b)).trans ((hE' _).trans (hc (a,b)))

variable (σ : K →+* L) {x : I → L} {y : J → L}

theorem rigid_product_step_extension (hx : x ∈ metricCone (fun a => σ ∘ P a))
    (hy : y ∈ metricCone (fun b => σ ∘ T b)) :
    (D.map σ).step (boxCoords x y) =
      boxCoords ((Q.map σ).step x) ((R.map σ).step y) := by
  have h (a : A) (b : B) : (D.map σ).step (boxCoords (σ ∘ P a) (σ ∘ T b)) =
      boxCoords ((Q.map σ).step (σ ∘ P a)) ((R.map σ).step (σ ∘ T b)) := by
    rw [← boxCoords_map,D.step_map,Q.step_map,R.step_map,
      rigid_product_step Q R D hQ hR hD H G,boxCoords_map]
  rw [← (D.map σ).eval_forms,← (Q.map σ).eval_forms,← (R.map σ).eval_forms]
  funext k
  apply metricCone_segre_eval ((D.map σ).forms_homogeneous k)
    ((Q.map σ).forms_homogeneous k.1) ((R.map σ).forms_homogeneous k.2) _ hx hy
  intro a b
  have e := h a b
  rw [← (D.map σ).eval_forms,← (Q.map σ).eval_forms,← (R.map σ).eval_forms] at e
  exact congrFun e k

theorem rigid_product_iterate (hx : x ∈ metricCone (fun a => σ ∘ P a))
    (hy : y ∈ metricCone (fun b => σ ∘ T b)) (k : ℕ) :
    (D.map σ).step^[k] (boxCoords x y) =
      boxCoords ((Q.map σ).step^[k] x) ((R.map σ).step^[k] y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      Function.iterate_succ_apply',ih]
    exact rigid_product_step_extension Q R D hQ hR hD H G σ
      ((Q.map σ).iterate_cone (Q.represents_map hQ.1 σ) hx k)
      ((R.map σ).iterate_cone (R.represents_map hR.1 σ) hy k)

theorem rigid_product_green (w : AbsoluteValue L ℝ)
    (hx : x ∈ metricCone (fun a => σ ∘ P a)) (hy : y ∈ metricCone (fun b => σ ∘ T b)) :
    (D.map σ).green w (boxCoords x y) =
      (Q.map σ).green w x + (R.map σ).green w y := by
  have hx' := Q.valid_cone_map hQ.1 σ hx
  have hy' := R.valid_cone_map hR.1 σ hy
  have h : boxCoords x y ∈ metricCone (fun a => σ ∘ segreProduct P T a) := by
    simp only [segreProduct,boxCoords_map]
    exact metricCone_box (P := fun a => σ ∘ P a) (R := fun b => σ ∘ T b) hx hy
  apply tendsto_nhds_unique ((D.map σ).green_limit w (D.valid_cone_map hD.1 σ h))
  apply (((Q.map σ).green_limit w hx').add ((R.map σ).green_limit w hy')).congr'
  refine Filter.Eventually.of_forall fun k => ?_
  dsimp only [QuarticLift.stage]
  rw [rigid_product_iterate Q R D hQ hR hD H G σ hx hy,← mul_add]
  exact congrArg (fun a => (1/4:ℝ)^k * a) (coordLog_segre w
    ((Q.map σ).valid_iterate hx' k).1 ((R.map σ).valid_iterate hy' k).1).symm

end
end Bogomolov
