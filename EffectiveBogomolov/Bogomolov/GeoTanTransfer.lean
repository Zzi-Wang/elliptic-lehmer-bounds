import Bogomolov.GeoTanExtension

/-! Polynomial coordinates on germs of rational points. The closed
image condition transfers by finite generation of the homogeneous ideal. -/
namespace Bogomolov
open Filter MvPolynomial Set
noncomputable section
variable {Y A I F : Type*} [Field F] {l : Ultrafilter Y} {P : A → I → F}

abbrev GeoGerm (l : Ultrafilter Y) (A : Type*) := (l : Filter Y).Germ A

def geoPoint (P : A → I → F) (x : GeoGerm l A) (i : I) : GeoGerm l F :=
  Germ.map (fun a => P a i) x

theorem geo_germ_zero (f : Y → F) :
    Germ.ofFun (l := (l : Filter Y)) f = 0 ↔ ∀ᶠ y in (l : Filter Y), f y = 0 :=
  Germ.coe_eq

theorem geo_germ_nonzero (f : Y → F) :
    Germ.ofFun (l := (l : Filter Y)) f ≠ 0 ↔ ∀ᶠ y in (l : Filter Y), f y ≠ 0 :=
  (not_congr (geo_germ_zero f)).trans Ultrafilter.eventually_not.symm

theorem geo_germ_eval (p : Y → I → F) (f : MvPolynomial I F) :
    eval (fun i => Germ.ofFun (l := (l : Filter Y)) (fun y => p y i))
      (MvPolynomial.map (geoConst (l : Filter Y)) f) =
    Germ.ofFun (fun y => eval (p y) f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp only [map_C,eval_C]; rfl
  | add f g ih ig =>
    simp only [map_add,ih,ig]
    rfl
  | mul_X f i ih =>
    simp only [map_mul,map_X,eval_X,ih]
    rfl

omit [Field F] in
theorem geo_germ_repr (v : I → GeoGerm l F) :
    ∃ p : Y → I → F, v = fun i => Germ.ofFun (fun y => p y i) := by
  choose f hf using fun i => show ∃ g : Y → F, v i = Germ.ofFun g from
    Germ.inductionOn (v i) fun g => ⟨g,rfl⟩
  exact ⟨fun y i => f i y,funext hf⟩

theorem geo_germ_vanish [Finite I] {U : Ideal (MvPolynomial I F)}
    {p : Y → I → F} (h : ∀ f ∈ U, ∀ᶠ y in (l : Filter Y), eval (p y) f = 0) :
    ∀ᶠ y in (l : Filter Y), ∀ f ∈ U, eval (p y) f = 0 := by
  obtain ⟨W,hW,he⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian U)
  have hw : ∀ᶠ y in (l : Filter Y), ∀ f ∈ W, eval (p y) f = 0 :=
    (eventually_all_finite hW).mpr fun f hf => h f (he ▸ Submodule.subset_span hf)
  filter_upwards [hw] with y hy
  have hsub : U ≤ RingHom.ker (eval (p y)) := by
    rw [← he]
    exact Ideal.span_le.mpr fun _ hf => hy _ hf
  exact fun _ hf => hsub hf

theorem geo_germ_points [Finite I] [Nonempty A] (hc : projectivelyClosed P)
    (v : I → GeoGerm l F) (hv : v ≠ 0)
    (he : ∀ f ∈ equations P, eval v (MvPolynomial.map (geoConst (l : Filter Y)) f) = 0) :
    ∃ x : GeoGerm l A, ∃ c : GeoGerm l F, c ≠ 0 ∧ v = c • geoPoint P x := by
  classical
  obtain ⟨p,rfl⟩ := geo_germ_repr v
  have hn : ∀ᶠ y in (l : Filter Y), p y ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    filter_upwards [(geo_germ_nonzero (l := l) (fun y => p y i)).mp hi] with y hy
    exact fun h => hy (congrFun h i)
  let U := Ideal.span (equations P)
  have hU : U ≤ RingHom.ker ((eval (fun i => Germ.ofFun (l := (l : Filter Y))
      (fun y => p y i))).comp (MvPolynomial.map (geoConst (l : Filter Y)))) :=
    Ideal.span_le.mpr fun _ hf => he _ hf
  have hW : ∀ᶠ y in (l : Filter Y), ∀ f ∈ U, eval (p y) f = 0 := by
    apply geo_germ_vanish
    intro f hf
    apply (geo_germ_zero _).mp
    rw [← geo_germ_eval]
    exact hU hf
  choose! x c hcx hex using fun y (hy : p y ≠ 0 ∧ ∀ f ∈ U, eval (p y) f = 0) =>
    hc (p y) hy.1 (fun f hf => hy.2 f (Ideal.subset_span hf))
  refine ⟨Germ.ofFun x,Germ.ofFun c,(geo_germ_nonzero _).mpr ?_,?_⟩
  · exact (hn.and hW).mono hcx
  · funext i
    apply Germ.coe_eq.mpr
    filter_upwards [hn.and hW] with y hy
    exact congrFun (hex y hy) i

variable [AddCommGroup A]

theorem geoPoint_ne [Finite I] (H : KummerPresentation P) (x : GeoGerm l A) :
    geoPoint P x ≠ 0 := by
  induction x using Germ.inductionOn with
  | _ x =>
    intro he
    have hz : ∀ᶠ y in (l : Filter Y), ∀ i, P (x y) i = 0 :=
      eventually_all.mpr fun i => (geo_germ_zero (fun y => P (x y) i)).mp (congrFun he i)
    obtain ⟨y,hy⟩ := hz.exists
    exact H.nonzero _ (funext hy)

theorem geoPoint_separates [Finite I] (H : PolarizedModel P)
    (x y : GeoGerm l A) (c : GeoGerm l F) (hc : c ≠ 0)
    (he : geoPoint P x = c • geoPoint P y) : x = y := by
  induction x,y,c using Germ.inductionOn₃ with
  | _ x y c =>
    have hz : ∀ᶠ z in (l : Filter Y), ∀ i, P (x z) i = c z * P (y z) i :=
      eventually_all.mpr fun i => Germ.coe_eq.mp (congrFun he i)
    apply Germ.coe_eq.mpr
    filter_upwards [hz,(geo_germ_nonzero c).mp hc] with z hz' hc'
    exact H.separates _ _ _ hc' (funext hz')

theorem geoPoint_image (H : KummerPresentation P) (x y : GeoGerm l A) :
    ∃ c : GeoGerm l F, c ≠ 0 ∧
      (fun i => eval (segre (geoPoint P) x y) (MvPolynomial.map (geoConst (l : Filter Y))
        (H.forms i))) = c • segre (geoPoint P) (x+y) (x-y) := by
  induction x,y using Germ.inductionOn₂ with
  | _ x y =>
    choose c hc he using fun z => H.image (x z) (y z)
    refine ⟨Germ.ofFun c,(geo_germ_nonzero _).mpr (Eventually.of_forall hc),?_⟩
    funext i
    have h := geo_germ_eval (l := l) (fun z => segre P (x z) (y z)) (H.forms i)
    refine h.trans ?_
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun z => congrFun (he z) i

end
end Bogomolov
