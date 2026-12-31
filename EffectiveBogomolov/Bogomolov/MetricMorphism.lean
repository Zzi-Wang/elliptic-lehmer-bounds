import Bogomolov.MetricFormBounds
import Bogomolov.MetricRigidLift

/-! Homomorphisms given by homogeneous coordinates and normalized at the
origin. The commutation relation with the rigid lifts is an equality of
vectors and persists on the entire cone under field extension. -/

open MvPolynomial
namespace Bogomolov
noncomputable section

variable {I J U K L A B D : Type*} [Field K] [Field L]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup D] {d e m n : ℕ}
    {P : A → I → K} {T : B → J → K} {S : D → U → K}
    {u : A →+ B} {r : B →+ D}

structure RigidHom (P : A → I → K) (T : B → J → K) (u : A →+ B) (d : ℕ) where
  forms : J → MvPolynomial I K
  homogeneous : ∀ j, (forms j).IsHomogeneous d
  image : ∀ a, ∃ c : K, c ≠ 0 ∧ formsEval forms (P a) = c • T (u a)
  origin : formsEval forms (P 0) = T 0

def RigidHom.act (f : RigidHom P T u d) := formsEval f.forms

theorem RigidHom.scale (f : RigidHom P T u d) (c : K) (x : I → K) :
    f.act (c • x) = (c^d) • f.act x :=
  formsEval_scale f.homogeneous c x

theorem RigidHom.nonzero (f : RigidHom P T u d) (hn : ∀ b, T b ≠ 0) (a : A) :
    f.act (P a) ≠ 0 := by
  obtain ⟨c,hc,he⟩ := f.image a
  rw [RigidHom.act,he]
  exact smul_ne_zero hc (hn _)

def RigidHom.map (f : RigidHom P T u d) (σ : K →+* L) :
    RigidHom (fun a => σ ∘ P a) (fun b => σ ∘ T b) u d := by
  refine ⟨MvPolynomial.map σ ∘ f.forms,fun i => (f.homogeneous i).map σ,fun a => ?_,?_⟩
  · obtain ⟨c,hc,he⟩ := f.image a
    exact ⟨σ c,(map_ne_zero σ).mpr hc,by rw [formsEval_map,he]; ext; simp⟩
  · rw [formsEval_map,f.origin]

theorem RigidHom.act_map (f : RigidHom P T u d) (σ : K →+* L) (x : I → K) :
    (f.map σ).act (σ ∘ x) = σ ∘ f.act x :=
  formsEval_map σ _ _

theorem RigidHom.act_cone (f : RigidHom P T u d) {x : I → K}
    (hx : x ∈ metricCone P) (hn : f.act x ≠ 0) : f.act x ∈ metricCone T := by
  refine metricCone_image hx f.homogeneous (fun a => ?_) hn
  obtain ⟨c,_,he⟩ := f.image a
  exact ⟨u a,c,he⟩

theorem RigidHom.eq_on_cone (f : RigidHom P T u d) {v : A →+ B} (g : RigidHom P T v e)
    (hd : d = e) (he : ∀ a, f.act (P a) = g.act (P a))
    {x : I → K} (hx : x ∈ metricCone P) : f.act x = g.act x := by
  subst e
  exact funext fun j => metricCone_eval hx (f.homogeneous j) (g.homogeneous j)
    (fun a => congrFun (he a) j)

def RigidHom.trans (f : RigidHom P T u d) (g : RigidHom T S r e) :
    RigidHom P S (r.comp u) (d*e) := by
  let p := fun j => aeval f.forms (g.forms j)
  have h (x : I → K) : formsEval p x = g.act (f.act x) :=
    funext fun j => eval_substitute f.forms x (g.forms j)
  refine ⟨p,fun j => (g.homogeneous j).aeval _ f.homogeneous,fun a => ?_,?_⟩
  · obtain ⟨c,hc,he⟩ := f.image a
    obtain ⟨b,hb,hg⟩ := g.image (u a)
    change f.act _ = _ at he
    change g.act _ = _ at hg
    exact ⟨_,mul_ne_zero (pow_ne_zero e hc) hb,by rw [h,he,g.scale,hg,smul_smul]; rfl⟩
  · rw [h,show f.act (P 0) = T 0 from f.origin]
    exact g.origin

theorem RigidHom.act_trans (f : RigidHom P T u d) (g : RigidHom T S r e) (x : I → K) :
    (f.trans g).act x = g.act (f.act x) :=
  funext fun j => eval_substitute f.forms x (g.forms j)

variable [Fintype I] [Fintype J]

def QuarticLift.asHom (Q : QuarticLift I K m) (hQ : Q.rigid P) :
    RigidHom P P (2 • AddMonoidHom.id A) 4 := by
  refine ⟨Q.forms,Q.forms_homogeneous,fun a => ?_,(Q.eval_forms _).trans hQ.2⟩
  obtain ⟨c,hc,he⟩ := hQ.1.2.2 a
  exact ⟨c,hc,(Q.eval_forms _).trans he⟩

theorem QuarticLift.act_asHom (Q : QuarticLift I K m) (hQ : Q.rigid P) (x : I → K) :
    (Q.asHom hQ).act x = Q.step x := Q.eval_forms x

variable [IsAlgClosed K]

theorem RigidHom.unique (f : RigidHom P T u d) {v : A →+ B} (g : RigidHom P T v e)
    (H : PolarizedModel P) (hn : ∀ b, T b ≠ 0) (hd : d = e) (hu : ∀ a, u a = v a)
    (a : A) : f.act (P a) = g.act (P a) := by
  subst e
  have he (x : A) : ∃ c : K, f.act (P x) = c • g.act (P x) := by
    obtain ⟨b,_,hb⟩ := f.image x
    obtain ⟨c,hc,hc'⟩ := g.image x
    exact ⟨b*c⁻¹,by unfold RigidHom.act; rw [hb,hc',hu,mul_smul,inv_smul_smul₀ hc]⟩
  exact funext (projective_rigidity H.nonzero H.closed H.integral f.homogeneous g.homogeneous
    (g.nonzero hn) he 0 (congrFun (f.origin.trans g.origin.symm)) a)

theorem RigidHom.commutes (f : RigidHom P T u d) (H : PolarizedModel P)
    (Q : QuarticLift I K m) (R : QuarticLift J K n) (hQ : Q.rigid P) (hR : R.rigid T)
    (a : A) : f.act (Q.step (P a)) = R.step (f.act (P a)) := by
  have h := ((Q.asHom hQ).trans f).unique (f.trans (R.asHom hR)) H hR.1.1
    (Nat.mul_comm _ _) (fun x => map_nsmul u 2 x) a
  rw [RigidHom.act_trans,RigidHom.act_trans,Q.act_asHom,R.act_asHom] at h
  exact h

theorem RigidHom.commutes_extension (f : RigidHom P T u d) (H : PolarizedModel P)
    (Q : QuarticLift I K m) (R : QuarticLift J K n) (hQ : Q.rigid P) (hR : R.rigid T)
    (σ : K →+* L) {x : I → L} (hx : x ∈ metricCone (fun a => σ ∘ P a)) :
    (f.map σ).act ((Q.map σ).step x) = (R.map σ).step ((f.map σ).act x) := by
  let q := (Q.map σ).asHom (Q.rigid_map hQ σ)
  let r := (R.map σ).asHom (R.rigid_map hR σ)
  have e (a : A) : (q.trans (f.map σ)).act (σ ∘ P a) =
      ((f.map σ).trans r).act (σ ∘ P a) := by
    unfold q r
    rw [RigidHom.act_trans,RigidHom.act_trans,QuarticLift.act_asHom,QuarticLift.act_asHom,
      Q.step_map,f.act_map,f.act_map,R.step_map,f.commutes H Q R hQ hR]
  have h := (q.trans (f.map σ)).eq_on_cone ((f.map σ).trans r) (Nat.mul_comm _ _) e hx
  unfold q r at h
  rw [RigidHom.act_trans,RigidHom.act_trans,QuarticLift.act_asHom,QuarticLift.act_asHom] at h
  exact h

end
end Bogomolov
