import Bogomolov.GeoTanProjective

/-! Translation in the embedded abelian group, with explicit homogeneous
charts extracted from the given Segre addition-difference equations. -/
namespace Bogomolov
open MvPolynomial TrivSqZeroExt Set
noncomputable section
variable {I A F : Type*} [Field F] [AddCommGroup A] {P : A → I → F}
    (H : KummerPresentation P) {f g : A → A}

def KummerPresentation.entry (x : A) : I :=
  Classical.choose (Function.ne_iff.mp (H.nonzero x))

theorem KummerPresentation.entry_ne (x : A) : P x (H.entry x) ≠ 0 :=
  (Function.ne_iff.mp (H.nonzero x)).choose_spec

def addChart (m : GeoMap P f) (n : GeoMap P g) (j : I) (i : I) :=
  aeval (fun k => m.pol k.1 * n.pol k.2) (H.forms (i,j))

theorem addChart_value (m : GeoMap P f) (n : GeoMap P g) (j : I) (x : A)
    {a b : F} (ha : (fun i => eval (P x) (m.pol i)) = a • P (f x))
    (hb : (fun i => eval (P x) (n.pol i)) = b • P (g x)) :
    ∃ c : F, c ≠ 0 ∧ (fun i => eval (P x) (addChart H m n j i)) =
      ((a*b)^2*c*P (f x-g x) j) • P (f x+g x) := by
  obtain ⟨c,hc,he⟩ := H.image (f x) (g x)
  have h₁ (i) : eval (P x) (m.pol i) = a * P (f x) i := congrFun ha i
  have h₂ (i) : eval (P x) (n.pol i) = b * P (g x) i := congrFun hb i
  have hm : (fun k : I × I => eval (P x) (m.pol k.1 * n.pol k.2)) =
      (a*b) • segre P (f x) (g x) := by
    funext k
    rw [map_mul,h₁,h₂]
    simp only [Pi.smul_apply,smul_eq_mul,segre]
    ring
  refine ⟨c,hc,?_⟩
  funext i
  rw [addChart,eval_substitute,hm,(H.quadratic (i,j)).eval_smul]
  have hx : eval (segre P (f x) (g x)) (H.forms (i,j)) =
      c * (P (f x+g x) i * P (f x-g x) j) := congrFun he (i,j)
  rw [hx,Pi.smul_apply,smul_eq_mul]
  ring

def GeoMap.add (m : GeoMap P f) (n : GeoMap P g) (j : I) :
    GeoMap P (fun x => f x + g x) where
  deg := (m.deg+n.deg)*2
  pol := addChart H m n j
  hom i := (H.quadratic _).aeval _ fun k => (m.hom k.1).mul (n.hom k.2)
  represents x := by
    obtain ⟨a,ha⟩ := m.represents x
    obtain ⟨b,hb⟩ := n.represents x
    obtain ⟨c,_,he⟩ := addChart_value H m n j x ha hb
    exact ⟨_,he⟩

theorem GeoMap.Live.add {m : GeoMap P f} {n : GeoMap P g} {x : A}
    (hm : m.Live x) (hn : n.Live x) {j : I} (hj : P (f x-g x) j ≠ 0) :
    (m.add H n j).Live x := by
  obtain ⟨a,ha,he⟩ := hm
  obtain ⟨b,hb,he'⟩ := hn
  obtain ⟨c,hc,h⟩ := addChart_value H m n j x he he'
  exact ⟨_,mul_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero ha hb)) hc) hj,h⟩

omit [AddCommGroup A] in
theorem GeoMap.ident_live (P : A → I → F) (x : A) : (GeoMap.ident P).Live x :=
  ⟨1,one_ne_zero,by ext; simp [GeoMap.ident]⟩

omit [AddCommGroup A] in
theorem GeoMap.const_live (P : A → I → F) (a x : A) : (GeoMap.const P a).Live x :=
  ⟨1,one_ne_zero,by ext; simp [GeoMap.const]⟩

omit [AddCommGroup A] in
theorem GeoMap.jet_ident (P : A → I → F) (v : I → DualNumber F) :
    (GeoMap.ident P).jet v = v := by ext1; simp [GeoMap.jet,GeoMap.ident]

omit [AddCommGroup A] in
theorem GeoMap.jet_const (P : A → I → F) (a : A) (v : I → DualNumber F) :
    (GeoMap.const P a).jet v = fun i => inl (P a i) := by
  ext1
  simp [GeoMap.jet,GeoMap.const,TrivSqZeroExt.algebraMap_eq_inl]

def dualAdd (j : I) (v w : I → DualNumber F) (i : I) :=
  aeval (fun k => v k.1*w k.2) (H.forms (i,j))

theorem GeoMap.jet_add (m : GeoMap P f) (n : GeoMap P g) (j : I) (v : I → DualNumber F) :
    (m.add H n j).jet v = dualAdd H j (m.jet v) (n.jet v) := by
  funext i
  unfold GeoMap.jet GeoMap.add addChart dualAdd
  simp only [comp_aeval_apply,map_mul]

def GeoMap.back (m : GeoMap P f) (x : A) : GeoMap P (fun y => f y + -f x) :=
  m.add H (GeoMap.const P (-f x)) (H.entry (f x - -f x))

theorem GeoMap.Live.back {m : GeoMap P f} {x : A} (hm : m.Live x) :
    (m.back H x).Live x :=
  hm.add H (GeoMap.const_live _ _ _) (H.entry_ne _)

def velocity (x : A) (v : I → DualNumber F) :=
  normJet (H.entry 0) (((GeoMap.ident P).back H x).jet v)

theorem GeoMap.velocity (m : GeoMap P f) (x : A) (v : I → DualNumber F) :
    Bogomolov.velocity H (f x) (m.jet v) =
      normJet (H.entry 0) ((m.back H x).jet v) := by
  unfold Bogomolov.velocity GeoMap.back
  rw [GeoMap.jet_add,GeoMap.jet_add,GeoMap.jet_ident,GeoMap.jet_const,GeoMap.jet_const]
  rfl

theorem velocity_smul {x : A} {v : I → DualNumber F} (hv : ConeJet P univ x v)
    {c : DualNumber F} (hc : c.fst ≠ 0) :
    velocity H x (c • v) = velocity H x v := by
  unfold velocity
  rw [GeoMap.jet_smul]
  apply normJet_smul
  · exact ((GeoMap.ident_live P x).back H).ne hv
      (by simpa only [id_eq,add_neg_cancel] using H.entry_ne 0)
  · rw [fst_pow]
    exact pow_ne_zero _ hc

theorem velocity_translated {x : A} {m : GeoMap P f} (hm : m.Live x)
    {v : I → DualNumber F} (hv : ConeJet P univ x v)
    (he : ∀ y, f y + -f x = y + -x) :
    velocity H (f x) (m.jet v) = velocity H x v := by
  rw [m.velocity H]
  refine GeoMap.normalized_agree (hm.back H) ((GeoMap.ident_live P x).back H)
    hv (mem_univ _) (fun y _ => he y) ?_
  simpa only [add_neg_cancel] using H.entry_ne 0

theorem velocity_origin {v : I → DualNumber F} (hv : ConeJet P univ 0 v) :
    velocity H 0 v = normJet (H.entry 0) v := by
  have h := GeoMap.normalized_agree ((GeoMap.ident_live P 0).back H)
    (GeoMap.ident_live P 0) hv (mem_univ _) (by simp) (i := H.entry 0)
    (by simpa using H.entry_ne 0)
  rw [GeoMap.jet_ident] at h
  exact h

end
end Bogomolov
