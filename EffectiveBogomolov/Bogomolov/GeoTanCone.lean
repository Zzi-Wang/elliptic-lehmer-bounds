import Bogomolov.GeoTanSpeed

/-! Passing from density on projective points to a generic point of
the affine cone. Scalar parameters restore homogeneity and disappear
after taking the invariant velocity. -/
namespace Bogomolov
open Filter MvPolynomial TrivSqZeroExt Set
noncomputable section
variable {I A Y F : Type*} [Field F] {P : A → I → F} {S : Set A}

theorem geo_component_vanish [Infinite F] {p : MvPolynomial I F} {z : I → F}
    (h : ∀ a : F, eval (a • z) p = 0)
    {n : ℕ} (hn : n ∈ Finset.range (p.totalDegree+1)) :
    eval z (homogeneousComponent n p) = 0 := by
  let q : Polynomial F := ∑ k ∈ Finset.range (p.totalDegree+1),
    Polynomial.C (eval z (homogeneousComponent k p)) * Polynomial.X ^ k
  have hq : q = 0 := by
    apply Polynomial.funext
    intro a
    rw [Polynomial.eval_zero,← h a]
    unfold q
    have he := congrArg (eval (a • z)) (sum_homogeneousComponent p)
    rw [map_sum] at he
    rw [← he,Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
      (homogeneousComponent_isHomogeneous i p).eval_smul,mul_comm]
  have he := congrArg (fun r : Polynomial F => r.coeff n) hq
  simpa only [q,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,
    Finset.sum_ite_eq,ite_eq_left hn,Polynomial.coeff_zero] using he

theorem geo_cone_dense [Infinite F] {p : Y → A}
    (h : S ⊆ @closure A (zariski P) (range p)) :
    ∀ f ∉ locusIdeal P S, ∃ y : Y × F, eval (y.2 • P (p y.1)) f ≠ 0 := by
  let _ := zariski P
  intro f hf
  by_contra! hn
  apply hf
  rw [← sum_homogeneousComponent f]
  refine Ideal.sum_mem _ fun n hn' => ?_
  have hh := homogeneousComponent_isHomogeneous n f
  refine Ideal.subset_span ⟨⟨n,hh⟩,fun x => ?_⟩
  by_contra hx
  obtain ⟨_,ha,y,rfl⟩ := mem_closure_iff.mp (h x.prop) _ (basic_open P hh) hx
  exact ha (geo_component_vanish (z := P (p y)) (p := f) (fun a => hn (y,a)) hn')

variable [Finite I] [AddCommGroup A] (H : KummerPresentation P)

theorem JetSection.vector_smul {l : Filter Y} (s : JetSection l F)
    (p : Y → I → F) (a : Y → F) :
    ∀ᶠ y in l, s.vector (fun z => a z • p z) y = s.act a y • s.vector p y := by
  have hs : ∀ᶠ y in l, ∀ i, s.act (fun z => a z * p z i) y =
      s.act a y * s.act (fun z => p z i) y :=
    eventually_all.mpr fun i => s.act_mul a (fun z => p z i)
  exact hs.mono fun _ hy => funext hy

theorem geo_velocity_lift [CharZero F]
    (hi : @IsIrreducible A (zariski P) univ) {p : Y → A}
    (hd : @Dense A (zariski P) (range p)) {v : Y → I → DualNumber F}
    (hv : ∀ y, ConeJet P univ 0 (v y)) :
    ∃ (l : Ultrafilter (Y × F)) (s : JetSection (l : Filter (Y × F)) F),
      ∀ᶠ y in (l : Filter (Y × F)), s.speed H (p ∘ Prod.fst) y = normJet (H.entry 0) (v y.1) := by
  choose w hw he using fun y => velocity_transport H (hv y) (p y)
  let q := fun y : Y × F => y.2 • P (p y.1)
  let u := fun y : Y × F => (inl y.2 : DualNumber F) • w y.1
  have hu (y : Y × F) (i : I) : (u y i).fst = q y i := by
    simp only [u,q,Pi.smul_apply,smul_eq_mul,fst_mul,fst_inl,(hw _).1]
  obtain ⟨l,s,hgen,hs⟩ := generic_jet_lift (Q := q) (locus_prime hi)
    (geo_cone_dense (fun x _ => hd x)) u hu (fun y => (hw y.1).smul_zero (inl y.2))
  have hn : X (H.entry 0) ∉ locusIdeal P univ := by
    intro h
    exact H.entry_ne 0 (by simpa using locus_eval P h (mem_univ 0))
  refine ⟨l,s,?_⟩
  filter_upwards [hs,hgen _ hn,s.vector_smul (P ∘ (p ∘ Prod.fst)) Prod.snd,
    s.jet P (p ∘ Prod.fst) (fun _ => mem_univ _)] with y hy hn' hs' hj
  simp only [q,eval_X,Pi.smul_apply,smul_eq_mul] at hn'
  have hc : y.2 ≠ 0 := left_ne_zero_of_mul hn'
  have hEq : s.act Prod.snd y • s.vector (P ∘ (p ∘ Prod.fst)) y =
      (inl y.2 : DualNumber F) • w y.1 := hs'.symm.trans hy
  unfold JetSection.speed
  rw [← velocity_smul H hj (c := s.act Prod.snd y) hc,hEq]
  exact (velocity_smul H (hw y.1) (c := inl y.2) hc).trans ((he _).trans (velocity_origin H (hv y.1)))

end
end Bogomolov
