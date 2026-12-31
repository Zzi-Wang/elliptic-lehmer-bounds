import Bogomolov.GeoTanBaseChange

/-! Specialization on arbitrary homogeneous subvarieties. Finite
generation of the homogeneous ideal permits simultaneous
specialization of all defining equations of a closed locus. -/
namespace Bogomolov
open Set Filter Module MvPolynomial
noncomputable section
variable {I A C F L Y : Type*} [Field F] [Field L] {l : Ultrafilter Y}
    {σ : F →+* L} {P : A → I → F} {S : Set A} {Q : C → I → L}

theorem geo_germ_locus [Finite I] (x : GeoGerm l A) (hS : @IsClosed _ (zariski P) S) :
    Germ.LiftPred (· ∈ S) x ↔ ∀ f ∈ equations (fun z : S => P z),
      eval (geoPoint P x) (MvPolynomial.map (geoConst (l : Filter Y)) f) = 0 := by
  induction x using Germ.inductionOn with
  | _ x =>
    have he (f : MvPolynomial I F) :
        eval (geoPoint P (Germ.ofFun (l := (l : Filter Y)) x))
          (MvPolynomial.map (geoConst (l : Filter Y)) f) =
          Germ.ofFun (fun y => eval (P (x y)) f) :=
      geo_germ_eval (fun y => P (x y)) f
    rw [Germ.liftPred_coe]
    constructor
    · intro hx f hf
      rw [he,geo_germ_zero]
      exact hx.mono fun _ h => hf.2 ⟨_,h⟩
    · intro hz
      have hsub : locusIdeal P S ≤ RingHom.ker
          ((eval (geoPoint P (Germ.ofFun (l := (l : Filter Y)) x))).comp
            (MvPolynomial.map (geoConst (l : Filter Y)))) :=
        Ideal.span_le.mpr (fun _ h => hz _ h)
      have hv : ∀ᶠ y in (l : Filter Y), ∀ f ∈ locusIdeal P S, eval (P (x y)) f = 0 := by
        apply geo_germ_vanish
        intro f hf
        apply (geo_germ_zero _).mp
        rw [← he]
        exact hsub hf
      filter_upwards [hv] with y hy
      by_contra hn
      obtain ⟨_,f,_,hf,hf'⟩ := separate_form P hS hn
      exact hf' (hy f hf)

variable [Finite I] {i : A → C}
    (hi : ∀ x, ∃ a : L, a ≠ 0 ∧ Q (i x) = a • (σ ∘ P x))

include hi in
omit [Finite I] in
theorem geo_scalar_closure (z : C) (S : Set A) :
    z ∈ @closure _ (zariski Q) (i '' S) ↔ ∀ f ∈ equations (fun x : S => P x),
      eval (Q z) (MvPolynomial.map σ f) = 0 := by
  let _ := σ.toAlgebra
  let _ := zariski Q
  have h : locusIdeal Q (closure (i '' S)) = Ideal.map (MvPolynomial.map σ) (locusIdeal P S) := by
    rw [geo_locus_closure,geo_reparam_locus hi]
    exact geo_scalar_locus P S
  constructor
  · intro hx f hf
    apply locus_eval _ _ hx
    rw [h]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span hf)
  · intro he
    by_contra hn
    obtain ⟨_,f,_,hf,hne⟩ := separate_form Q isClosed_closure hn
    rw [h,locusIdeal,Ideal.map_span] at hf
    have hsub : Ideal.span (MvPolynomial.map σ '' equations (fun a : S => P a)) ≤
        RingHom.ker (eval (Q z)) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨g,hg,rfl⟩
      exact he _ hg
    exact hne (hsub hf)

include hi in
theorem GeoExtension.germ_closure (B : GeoExtension σ l) (z : C) (v : GeoGerm l A)
    (hv : ∃ a : GeoGerm l F, a ≠ 0 ∧ B.lift ∘ Q z = a • geoPoint P v)
    (hS : @IsClosed _ (zariski P) S) :
    z ∈ @closure _ (zariski Q) (i '' S) ↔ Germ.LiftPred (· ∈ S) v := by
  obtain ⟨a,ha,he⟩ := hv
  rw [geo_scalar_closure hi,geo_germ_locus v hS]
  refine forall_congr' fun f => forall_congr' fun hf => ?_
  obtain ⟨n,hn⟩ := hf.1
  rw [← map_eq_zero_iff B.lift B.lift.injective,B.map_eval,he,
    (hn.map _).eval_smul,mul_eq_zero,or_iff_right (pow_ne_zero _ ha)]

end
end Bogomolov