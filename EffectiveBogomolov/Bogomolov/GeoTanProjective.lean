import Bogomolov.GeoTanDominance

/-! First-order projective coordinates. An infinitesimal tangent vector is
recorded by the second component after division by a nonzero chart
coordinate, so scalar multiples of the homogeneous representative have no
effect. Polynomial presentations may vanish off their chosen chart. -/
namespace Bogomolov
open MvPolynomial TrivSqZeroExt Set
noncomputable section

variable {I J A F : Type*} [Field F]

def normJet (i : I) (v : I → DualNumber F) (j : I) := ((v i)⁻¹ * v j).snd

theorem normJet_eq {v w : I → DualNumber F} {i : I}
    (hv : (v i).fst ≠ 0) (hw : (w i).fst ≠ 0)
    (he : ∀ j, v j * w i = w j * v i) :
    normJet i v = normJet i w := by
  funext j
  have h : (v i)⁻¹ * v j = (w i)⁻¹ * w j := by
    calc
      _ = (v i)⁻¹ * (w i)⁻¹ * (v j * w i) := by
        rw [show (v i)⁻¹ * (w i)⁻¹ * (v j * w i) =
          (v i)⁻¹ * v j * ((w i)⁻¹ * w i) by ring, TrivSqZeroExt.inv_mul_cancel hw,mul_one]
      _ = _ := by
        rw [he,show (v i)⁻¹ * (w i)⁻¹ * (w j * v i) =
          (w i)⁻¹ * w j * ((v i)⁻¹ * v i) by ring, TrivSqZeroExt.inv_mul_cancel hv,mul_one]
  exact congrArg TrivSqZeroExt.snd h

theorem normJet_smul {i : I} {v : I → DualNumber F} (hv : (v i).fst ≠ 0)
    {c : DualNumber F} (hc : c.fst ≠ 0) :
    normJet i (c • v) = normJet i v := by
  refine normJet_eq ?_ hv ?_
  · change (c*v i).fst ≠ 0
    rw [fst_mul]
    exact mul_ne_zero hc hv
  · intro j
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

theorem jet_homogeneous_smul {f : MvPolynomial I F} {n : ℕ} (hf : f.IsHomogeneous n)
    (c : DualNumber F) (v : I → DualNumber F) :
    aeval (c • v) f = c^n * aeval v f := by
  have h := (hf.map (algebraMap F (DualNumber F))).eval_smul c v
  simpa only [eval_map,aeval_def] using h

variable {P : A → I → F} {x : A} {S : Set A} {v : I → DualNumber F}

theorem ConeJet.ambient (h : ConeJet P S x v) : ConeJet P univ x v :=
  ⟨h.1,fun _ hf => h.2 _ (locus_antitone P (subset_univ _) hf)⟩

theorem ConeJet.smul_zero (h : ConeJet P S x v) (a : DualNumber F) :
    ∀ p ∈ locusIdeal P S, aeval (a • v) p = 0 := by
  suffices locusIdeal P S ≤ RingHom.ker (aeval (a • v)).toRingHom from fun _ hp => this hp
  apply Ideal.span_le.mpr
  rintro p ⟨⟨n,hp⟩,he⟩
  change aeval (a • v) p = 0
  rw [jet_homogeneous_smul hp,h.2 p (Ideal.subset_span ⟨⟨n,hp⟩,he⟩),mul_zero]

theorem coneJet_const (hx : x ∈ S) (P : A → I → F) :
    ConeJet P S x (fun i => inl (P x i)) := by
  refine ⟨fun _ => rfl, fun p hp => ?_⟩
  have h := congrArg (algebraMap F (DualNumber F)) (locus_eval P hp hx)
  have he : aeval (fun i => inl (P x i) : I → DualNumber F) p =
      algebraMap F (DualNumber F) (eval (P x) p) := by
    clear h hp
    induction p using MvPolynomial.induction_on with
    | C c => rw [aeval_C,eval_C]
    | add p q ih iq => rw [map_add,map_add,map_add,ih,iq]
    | mul_X p i ih => rw [map_mul,map_mul,map_mul,aeval_X,eval_X,ih]; rfl
  rw [he,h,map_zero]

structure GeoMap (P : A → I → F) (f : A → A) where
  deg : ℕ
  pol : I → MvPolynomial I F
  hom : ∀ i, (pol i).IsHomogeneous deg
  represents : ∀ x, ∃ c : F, (fun i => eval (P x) (pol i)) = c • P (f x)

def GeoMap.ident (P : A → I → F) : GeoMap P id where
  deg := 1
  pol := X
  hom _ := isHomogeneous_X _ _
  represents x := ⟨1, by ext; simp⟩

def GeoMap.const (P : A → I → F) (a : A) : GeoMap P (fun _ => a) where
  deg := 0
  pol i := C (P a i)
  hom _ := isHomogeneous_C ..
  represents x := ⟨1,by ext; simp⟩

variable {f g : A → A}

def GeoMap.jet (m : GeoMap P f) (v : I → DualNumber F) (i : I) := aeval v (m.pol i)

def GeoMap.Live (m : GeoMap P f) (x : A) : Prop :=
  ∃ c : F, c ≠ 0 ∧ (fun i => eval (P x) (m.pol i)) = c • P (f x)

theorem GeoMap.jet_fst (m : GeoMap P f) (h : ConeJet P S x v) (i : I) :
    (m.jet v i).fst = eval (P x) (m.pol i) := by
  rw [GeoMap.jet, Bogomolov.jet_fst,funext h.1]

theorem GeoMap.jet_smul (m : GeoMap P f) (a : DualNumber F) (v : I → DualNumber F) :
    m.jet (a • v) = a^m.deg • m.jet v :=
  funext fun i => jet_homogeneous_smul (m.hom i) a v

theorem GeoMap.Live.ne {m : GeoMap P f} (hm : m.Live x) (h : ConeJet P S x v)
    {i : I} (hi : P (f x) i ≠ 0) : (m.jet v i).fst ≠ 0 := by
  obtain ⟨a,ha,he⟩ := hm
  rw [m.jet_fst h, show eval (P x) (m.pol i) = a * P (f x) i from congrFun he i]
  exact mul_ne_zero ha hi

theorem GeoMap.agree (m : GeoMap P f) (n : GeoMap P g) (h : ConeJet P S x v)
    (he : ∀ y ∈ S, f y = g y) (i j : I) :
    m.jet v j * n.jet v i = n.jet v j * m.jet v i := by
  let p := m.pol j * n.pol i - m.pol i * n.pol j
  have hp : p.IsHomogeneous (m.deg+n.deg) :=
    ((m.hom j).mul (n.hom i)).sub ((m.hom i).mul (n.hom j))
  have hv (y : S) : eval (P y) p = 0 := by
    obtain ⟨a,ha⟩ := m.represents y
    obtain ⟨b,hb⟩ := n.represents y
    have h₁ (k : I) : eval (P y) (m.pol k) = a * P (f y) k := congrFun ha k
    have h₂ (k : I) : eval (P y) (n.pol k) = b * P (g y) k := congrFun hb k
    unfold p
    rw [map_sub,map_mul,map_mul,h₁,h₁,h₂,h₂,he y y.prop]
    ring
  have hz := h.2 p (Ideal.subset_span ⟨⟨_,hp⟩,hv⟩)
  unfold p at hz
  rw [map_sub,map_mul,map_mul,sub_eq_zero] at hz
  exact hz.trans (mul_comm ..)

theorem GeoMap.normalized_agree {m : GeoMap P f} {n : GeoMap P g} (hm : m.Live x) (hn : n.Live x)
    (h : ConeJet P S x v) (hx : x ∈ S) (he : ∀ y ∈ S, f y = g y)
    {i : I} (hi : P (f x) i ≠ 0) : normJet i (m.jet v) = normJet i (n.jet v) :=
  normJet_eq (hm.ne h hi) (hn.ne h (by rw [← he x hx]; exact hi)) (m.agree n h he i)

theorem GeoMap.jet_zero (m : GeoMap P f) (h : ConeJet P S x v) :
    ∀ p ∈ locusIdeal P univ, aeval (m.jet v) p = 0 := by
  suffices locusIdeal P univ ≤ RingHom.ker (aeval (m.jet v)).toRingHom from fun _ hp => this hp
  apply Ideal.span_le.mpr
  rintro p ⟨⟨d,hd⟩,hv⟩
  have hz (y : S) : eval (P y) (aeval m.pol p) = 0 := by
    obtain ⟨a,ha⟩ := m.represents y
    rw [eval_substitute,ha,hd.eval_smul,hv ⟨f y,mem_univ _⟩,mul_zero]
  have hh := h.2 (aeval m.pol p) (Ideal.subset_span ⟨⟨_,hd.aeval m.pol m.hom⟩,hz⟩)
  rw [comp_aeval_apply] at hh
  exact hh

end
end Bogomolov
