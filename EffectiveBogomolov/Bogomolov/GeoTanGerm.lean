import Bogomolov.GeoTanLift
import Bogomolov.Transversality

/-! Polynomial incidence relations transfer from a family of points to
representatives of an infinitesimal lift over an ultrafilter. Noetherianity
upgrades pointwise transfer to simultaneous transfer for a whole ideal. -/
namespace Bogomolov
open Filter MvPolynomial TrivSqZeroExt Set
noncomputable section

variable {I J Y F A : Type*} [Field F] {l : Filter Y}

def pointEvaluation (p : Y → I → F) : MvPolynomial I F →+* (Y → F) where
  toFun f := fun y => eval (p y) f
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

def jetEvaluation (v : Y → I → DualNumber F) :
    MvPolynomial I F →+* (Y → DualNumber F) where
  toFun f := fun y => aeval (v y) f
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

theorem jet_fst (v : I → DualNumber F) (f : MvPolynomial I F) :
    (aeval v f).fst = eval (fun i => (v i).fst) f := by
  change (fstHom F F F) (aeval v f) = _
  rw [comp_aeval_apply,aeval_eq_eval]
  rfl

/-- A point of the affine tangent cone to S at the nonzero representative P x. -/
def ConeJet (P : A → I → F) (S : Set A) (x : A) (v : I → DualNumber F) : Prop :=
  (∀ i, (v i).fst = P x i) ∧ ∀ f ∈ locusIdeal P S, aeval v f = 0

def atRep (l : Filter Y) (z : l.Germ (DualNumber F)) : Y → DualNumber F :=
  Classical.choose (show ∃ g, Germ.ofFun g = z from Germ.inductionOn z fun f => ⟨f,rfl⟩)

omit [Field F] in
theorem atRep_eq (l : Filter Y) (z : l.Germ (DualNumber F)) :
    Germ.ofFun (atRep l z) = z :=
  Classical.choose_spec (show ∃ g, Germ.ofFun g = z from Germ.inductionOn z fun f => ⟨f,rfl⟩)

/-- A section of the map that forgets the infinitesimal component,
fixing the ground field. -/
structure JetSection (l : Filter Y) (F : Type*) [Field F] where
  δ : l.Germ F →+* l.Germ (DualNumber F)
  section_eq : ∀ z, jetResidue _ (δ z) = z
  constants : ∀ c : F, δ (Germ.const c) = Germ.const (inl c)

variable (s : JetSection l F)

def JetSection.act (f : Y → F) (y : Y) : DualNumber F :=
  ⟨f y, (atRep l (s.δ (Germ.ofFun f)) y).snd⟩

theorem JetSection.act_fst (f : Y → F) (y : Y) :
    (s.act f y).fst = f y := rfl

theorem JetSection.action (f : Y → F) : Germ.ofFun (s.act f) = s.δ (Germ.ofFun f) := by
  let g := atRep l (s.δ (Germ.ofFun f))
  have hg : Germ.ofFun (l := l) g = s.δ (Germ.ofFun f) := atRep_eq _ _
  have he : Germ.ofFun (l := l) (fun y => (g y).fst) = Germ.ofFun f :=
    (congrArg (jetResidue l) hg).trans (s.section_eq _)
  rw [← hg,Germ.coe_eq]
  filter_upwards [Germ.coe_eq.mp he] with y hy
  exact TrivSqZeroExt.ext hy.symm rfl

theorem JetSection.act_const (c : F) :
    ∀ᶠ y in l, s.act (fun _ => c) y = inl c :=
  Germ.coe_eq.mp ((s.action _).trans (s.constants c))

theorem JetSection.act_mul (f g : Y → F) :
    ∀ᶠ y in l, s.act (fun y => f y * g y) y = s.act f y * s.act g y := by
  apply (Germ.coe_eq (l := l) (f := s.act (fun y => f y * g y))
    (g := s.act f * s.act g)).mp
  rw [s.action,Germ.coe_mul,s.action,s.action,← map_mul]
  rfl

def JetSection.vector (p : Y → I → F) (y : Y) (i : I) :=
  s.act (fun z => p z i) y

theorem JetSection.polynomial (p : Y → I → F) (f : MvPolynomial I F) :
    ∀ᶠ y in l, s.act (fun y => eval (p y) f) y = aeval (s.vector p y) f := by
  have he : s.δ.comp ((Germ.coeRingHom l).comp (pointEvaluation p)) =
      (Germ.coeRingHom l).comp (jetEvaluation (s.vector p)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change s.δ (Germ.ofFun fun y => eval (p y) (C c)) =
        Germ.ofFun (fun y => aeval (s.vector p y) (C c))
      simp only [eval_C,aeval_C,TrivSqZeroExt.algebraMap_eq_inl]
      exact s.constants c
    · intro i
      change s.δ (Germ.ofFun fun y => eval (p y) (X i)) =
        Germ.ofFun (fun y => aeval (s.vector p y) (X i))
      simp only [eval_X,aeval_X]
      exact (s.action _).symm
  exact Germ.coe_eq.mp ((s.action _).trans (DFunLike.congr_fun he f))

theorem JetSection.equation (p : Y → I → F) (f : MvPolynomial I F)
    (h : ∀ y, eval (p y) f = 0) :
    ∀ᶠ y in l, aeval (s.vector p y) f = 0 := by
  have he := s.polynomial p f
  simp_rw [h] at he
  filter_upwards [he,s.act_const 0] with y hy hz
  rw [← hy,hz,inl_zero]

theorem JetSection.jet [Finite I] (P : A → I → F) {S : Set A} (p : Y → A)
    (h : ∀ y, p y ∈ S) :
    ∀ᶠ y in l, ConeJet P S (p y) (s.vector (P ∘ p) y) := by
  obtain ⟨U,hU,hI⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian (locusIdeal P S))
  have hu : ∀ᶠ y in l, ∀ f ∈ U, aeval (s.vector (P ∘ p) y) f = 0 := by
    refine (eventually_all_finite hU).mpr fun f hf => s.equation _ _ ?_
    have hm : f ∈ locusIdeal P S := hI ▸ Submodule.subset_span hf
    exact fun y => locus_eval P hm (h y)
  filter_upwards [hu] with y hy
  refine ⟨fun _ => rfl,?_⟩
  have hle : locusIdeal P S ≤ RingHom.ker (aeval (s.vector (P ∘ p) y)).toRingHom := by
    rw [← hI]
    exact Ideal.span_le.mpr fun f hf => hy f hf
  exact fun _ he => hle he

theorem jet_section_exists [CharZero F] (l : Ultrafilter Y) (p : Y → I → F)
    (v : Y → I → DualNumber F) (hfst : ∀ y i, (v y i).fst = p y i)
    (hrel : ∀ f : MvPolynomial I F,
      (∀ᶠ y in (l : Filter Y), eval (p y) f = 0) →
        ∀ᶠ y in (l : Filter Y), aeval (v y) f = 0) :
    ∃ s : JetSection (l : Filter Y) F, ∀ i,
      ∀ᶠ y in (l : Filter Y), s.vector p y i = v y i := by
  let j := (Germ.coeRingHom (l : Filter Y)).comp (pointEvaluation p)
  let u := (Germ.coeRingHom (l : Filter Y)).comp (jetEvaluation v)
  have hc (f) : jetResidue _ (u f) = j f := by
    change Germ.ofFun (l := (l : Filter Y)) (fun y => (aeval (v y) f).fst) =
      Germ.ofFun (fun y => eval (p y) f)
    simp only [jet_fst,hfst]
  have hr (f) (hf : j f = 0) : u f = 0 := by
    change Germ.ofFun (l := (l : Filter Y)) (fun y => eval (p y) f) = Germ.ofFun (fun _ => 0) at hf
    exact Germ.coe_eq.mpr (hrel f (Germ.coe_eq.mp hf))
  obtain ⟨δ,hs,hδ⟩ := geo_jet_lift l j u hc hr
  have he (c : F) : δ (Germ.const c) = Germ.const (inl c) := by
    have h := hδ (C c)
    change δ (Germ.ofFun fun y => eval (p y) (C c)) =
      Germ.ofFun (fun y => aeval (v y) (C c)) at h
    simp only [eval_C,aeval_C,TrivSqZeroExt.algebraMap_eq_inl] at h
    exact h
  let s : JetSection (l : Filter Y) F := ⟨δ,hs,he⟩
  refine ⟨s,fun i => ?_⟩
  have h := hδ (X i)
  change δ (Germ.ofFun fun y => eval (p y) (X i)) =
    Germ.ofFun (fun y => aeval (v y) (X i)) at h
  simp only [eval_X,aeval_X] at h
  exact Germ.coe_eq.mp ((s.action _).trans h)

end
end Bogomolov
