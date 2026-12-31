import Bogomolov.GeoTanAddition

/-! The differential of addition in the invariant frame. The sum of
directions is first computed in the dual numbers, then transported through
the projective addition charts. -/
namespace Bogomolov
open MvPolynomial TrivSqZeroExt Set
noncomputable section
variable {I A F : Type*} [Field F]

def JetSplit (u v w : DualNumber F) : Prop :=
  u.fst = v.fst ∧ u.fst = w.fst ∧ u.snd = v.snd + w.snd

variable {u v w r s t : DualNumber F}

theorem JetSplit.left (a : DualNumber F) : JetSplit a a (inl a.fst) :=
  ⟨rfl,rfl,(add_zero _).symm⟩

theorem JetSplit.right (a : DualNumber F) : JetSplit a (inl a.fst) a :=
  ⟨rfl,rfl,(zero_add _).symm⟩

theorem JetSplit.add (h : JetSplit u v w) (k : JetSplit r s t) :
    JetSplit (u+r) (v+s) (w+t) := by
  unfold JetSplit
  simp only [fst_add,snd_add,← h.1,← h.2.1,← k.1,← k.2.1,h.2.2,k.2.2]
  exact ⟨trivial,trivial,by ring⟩

theorem JetSplit.mul (h : JetSplit u v w) (k : JetSplit r s t) :
    JetSplit (u*r) (v*s) (w*t) := by
  unfold JetSplit
  simp only [fst_mul,DualNumber.snd_mul,← h.1,← h.2.1,← k.1,← k.2.1,h.2.2,k.2.2]
  exact ⟨trivial,trivial,by ring⟩

theorem JetSplit.inv (h : JetSplit u v w) : JetSplit u⁻¹ v⁻¹ w⁻¹ := by
  unfold JetSplit
  simp only [fst_inv,snd_inv,← h.1,← h.2.1,h.2.2,smul_add,neg_add]
  exact ⟨trivial,trivial,trivial⟩

theorem jetSplit_poly {p q r : I → DualNumber F} (h : ∀ i, JetSplit (p i) (q i) (r i))
    (f : MvPolynomial I F) : JetSplit (aeval p f) (aeval q f) (aeval r f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C,TrivSqZeroExt.algebraMap_eq_inl]
    exact JetSplit.left (inl c)
  | add f g ih ig =>
    rw [map_add,map_add,map_add]
    exact ih.add ig
  | mul_X f i ih =>
    rw [map_mul,map_mul,map_mul,aeval_X,aeval_X,aeval_X]
    exact ih.mul (h i)

theorem normJet_split {p q r : I → DualNumber F} (h : ∀ i, JetSplit (p i) (q i) (r i))
    (i : I) : normJet i p = normJet i q + normJet i r :=
  funext fun j => ((h i).inv.mul (h j)).2.2

variable [AddCommGroup A] {P : A → I → F} (H : KummerPresentation P)

theorem velocity_split {p q r : I → DualNumber F} (h : ∀ i, JetSplit (p i) (q i) (r i))
    (x : A) : velocity H x p = velocity H x q + velocity H x r :=
  normJet_split (fun i => jetSplit_poly h (((GeoMap.ident P).back H x).pol i)) _

theorem velocity_const (x : A) : velocity H x (fun i => inl (P x i)) = 0 := by
  let p : I → DualNumber F := fun i => inl (P x i)
  have h : ∀ i, JetSplit (p i) (p i) (p i) := fun i => JetSplit.left (p i)
  exact (add_left_cancel ((add_zero _).trans (velocity_split H h x))).symm

theorem velocity_add {x y : A} {p q : I → DualNumber F}
    (hp : ConeJet P univ x p) (hq : ConeJet P univ y q)
    {j : I} (hj : P (x-y) j ≠ 0) :
    velocity H (x+y) (dualAdd H j p q) = velocity H x p + velocity H y q := by
  have he := velocity_translated H
    ((GeoMap.ident_live P x).add H (GeoMap.const_live P y x) hj) hp
    (by intro a; simp only [id_eq]; abel)
  have he' := velocity_translated H
    ((GeoMap.const_live P x y).add H (GeoMap.ident_live P y) hj) hq
    (by intro a; simp only [id_eq]; abel)
  simp only [GeoMap.jet_add,GeoMap.jet_ident,GeoMap.jet_const,id_eq] at he he'
  rw [← he,← he']
  refine velocity_split H (fun i => jetSplit_poly (p := fun k : I × I => p k.1*q k.2)
    (q := fun k => p k.1*inl (P y k.2)) (r := fun k => inl (P x k.1)*q k.2)
    (fun k => ?_) (H.forms (i,j))) _
  rw [← hp.1,← hq.1]
  exact (JetSplit.left _).mul (JetSplit.right _)

omit [AddCommGroup A] in
theorem GeoMap.Live.rescale {f : A → A} {m : GeoMap P f} {x : A}
    (hm : m.Live x) {p : I → DualNumber F} (hp : ConeJet P univ x p) :
    ∃ (w : I → DualNumber F) (c : DualNumber F),
      ConeJet P univ (f x) w ∧ c.fst ≠ 0 ∧ m.jet p = c • w := by
  obtain ⟨a,ha,he⟩ := hm
  let c : DualNumber F := inl a
  have hc : c.fst ≠ 0 := ha
  refine ⟨c⁻¹ • m.jet p,c,⟨?_,?_⟩,hc,?_⟩
  · intro i
    simp only [Pi.smul_apply,smul_eq_mul,fst_mul,fst_inv,m.jet_fst hp]
    change a⁻¹ * _ = _
    rw [show eval (P x) (m.pol i) = a * P (f x) i from congrFun he i,inv_mul_cancel_left₀ ha]
  · suffices locusIdeal P univ ≤ RingHom.ker (aeval (c⁻¹ • m.jet p)).toRingHom from
      fun _ hf => this hf
    apply Ideal.span_le.mpr
    rintro f ⟨⟨n,hf⟩,hv⟩
    change aeval (c⁻¹ • m.jet p) f = 0
    rw [jet_homogeneous_smul hf,m.jet_zero hp f (Ideal.subset_span ⟨⟨_,hf⟩,hv⟩),mul_zero]
  · rw [smul_smul,TrivSqZeroExt.mul_inv_cancel hc,one_smul]

theorem velocity_transport {x : A} {p : I → DualNumber F}
    (hp : ConeJet P univ x p) (y : A) :
    ∃ w, ConeJet P univ y w ∧ velocity H y w = velocity H x p := by
  let a := y - x
  have ha : x+a = y := by unfold a; abel
  have hm := (GeoMap.ident_live P x).add H (GeoMap.const_live P a x)
    (H.entry_ne (x-a))
  obtain ⟨w,c,hw,hc,he⟩ := hm.rescale hp
  have ht := velocity_translated H hm hp (by intro z; simp only [id_eq]; abel)
  rw [he,velocity_smul H hw hc] at ht
  simp only [id_eq,ha] at ht hw
  exact ⟨w,hw,ht⟩

end
end Bogomolov
