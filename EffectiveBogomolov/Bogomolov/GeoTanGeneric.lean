import Bogomolov.GeoTanAlgebraic

/-! Generic injectivity of projection to a transcendence basis on
the Zariski tangent space, simultaneously on a family of actual points.
A nonzero kernel vector would induce a nonzero derivation trivial on
the transcendence basis. -/
namespace Bogomolov
open Filter TrivSqZeroExt MvPolynomial Set Module
noncomputable section
variable {I J Y F : Type*} [Field F] {l : Ultrafilter Y}

def geoDualOut (l : Ultrafilter Y) :
    GeoGerm l (DualNumber F) →+* DualNumber (GeoGerm l F) where
  toFun x := ⟨Germ.map TrivSqZeroExt.fst x,Germ.map TrivSqZeroExt.snd x⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by
    induction x,y using Germ.inductionOn₂
    rfl
  map_mul' x y := by
    induction x,y using Germ.inductionOn₂
    rfl

def geoDualEval (l : Ultrafilter Y) (Q v : Y → I → F) :
    MvPolynomial I F →+* DualNumber (GeoGerm l F) :=
  (geoDualOut l).comp ((Germ.coeRingHom _).comp (jetEvaluation fun y => geoJet (Q y) (v y)))

theorem geoDualEval_fst (l : Ultrafilter Y) (Q v : Y → I → F) (f : MvPolynomial I F) :
    (geoDualEval l Q v f).fst = Germ.ofFun (fun y => eval (Q y) f) := by
  change Germ.ofFun (fun y => (aeval (geoJet (Q y) (v y)) f).fst) = _
  simp only [geoDeriv_eval,fst_mk]

theorem geoDualEval_snd (l : Ultrafilter Y) (Q v : Y → I → F) (f : MvPolynomial I F) :
    (geoDualEval l Q v f).snd = Germ.ofFun (fun y => geoDeriv (Q y) f (v y)) := rfl

theorem geoDualEval_X (l : Ultrafilter Y) (Q v : Y → I → F) (i : I) :
    (geoDualEval l Q v (X i)).snd = Germ.ofFun (fun y => v y i) := by
  change Germ.ofFun (fun y => (aeval (geoJet (Q y) (v y)) (X i : MvPolynomial I F)).snd) = _
  simp only [aeval_X,geoJet,snd_mk]

theorem geoDualEval_C (l : Ultrafilter Y) (Q v : Y → I → F) (a : F) :
    (geoDualEval l Q v (C a)).snd = 0 := by
  change Germ.ofFun (fun y => (aeval (geoJet (Q y) (v y)) (C a)).snd) = _
  simp only [aeval_C,TrivSqZeroExt.algebraMap_eq_inl,snd_inl]
  rfl

variable [CharZero F] {U : Ideal (MvPolynomial I F)} {Q : Y → I → F} {j : J → I}

theorem geo_generic_zero (hu : U.IsPrime)
    (hQ : ∀ y f, f ∈ U → eval (Q y) f = 0)
    (hd : ∀ f ∉ U, ∀ᶠ y in (l : Filter Y), eval (Q y) f ≠ 0)
    (hb : IsTranscendenceBasis F (geoCoord U ∘ j)) {v : Y → I → F}
    (hv : ∀ᶠ y in (l : Filter Y), v y ∈ geoAffineTangent U (Q y) ∧ v y ∘ j = 0)
    (i : I) : ∀ᶠ y in (l : Filter Y), v y i = 0 := by
  let φ := geoDualEval l Q v
  have hφ (f) (hf : f ∈ U) : φ f = 0 := by
    apply TrivSqZeroExt.ext
    · rw [fst_zero,geoDualEval_fst,geo_germ_zero]
      exact Eventually.of_forall fun y => hQ y f hf
    · rw [snd_zero,geoDualEval_snd,geo_germ_zero]
      exact hv.mono fun _ h => geoAffineTangent_iff.mp h.1 f hf
  let ψ := Ideal.Quotient.lift U φ hφ
  have hi (a) (ha : (ψ a).fst = 0) : a = 0 := by
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
    change (geoDualEval l Q v p).fst = 0 at ha
    rw [geoDualEval_fst,geo_germ_zero] at ha
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    by_contra hn
    obtain ⟨y,hy,hne⟩ := (ha.and (hd p hn)).exists
    exact hne hy
  have hc (a : F) : (ψ (algebraMap F (MvPolynomial I F ⧸ U) a)).snd = 0 :=
    geoDualEval_C _ _ _ _
  have hj (k : J) : (ψ ((geoCoord U ∘ j) k)).snd = 0 := by
    change (geoDualEval l Q v (X (j k))).snd = 0
    rw [geoDualEval_X,geo_germ_zero]
    exact hv.mono fun _ h => congrFun h.2 k
  have hz := geo_hom_unique hb ψ hi hc hj (geoCoord U i)
  change (geoDualEval l Q v (X i)).snd = 0 at hz
  rwa [geoDualEval_X,geo_germ_zero] at hz

theorem geo_generic_injective [Finite I] (hu : U.IsPrime)
    (hQ : ∀ y f, f ∈ U → eval (Q y) f = 0)
    (hd : ∀ f ∉ U, ∀ᶠ y in (l : Filter Y), eval (Q y) f ≠ 0)
    (hb : IsTranscendenceBasis F (geoCoord U ∘ j)) :
    ∀ᶠ y in (l : Filter Y), ∀ v ∈ geoAffineTangent U (Q y), v ∘ j = 0 → v = 0 := by
  classical
  by_contra hn
  have he := Ultrafilter.eventually_not.mpr hn
  push Not at he
  choose! v hv he' hn' using fun y (h : ∃ v ∈ geoAffineTangent U (Q y),
      v ∘ j = 0 ∧ v ≠ 0) => h
  have hb' : ∀ᶠ y in (l : Filter Y), v y ∈ geoAffineTangent U (Q y) ∧ v y ∘ j = 0 :=
    he.mono fun y h => ⟨hv y h,he' y h⟩
  have hz : ∀ᶠ y in (l : Filter Y), ∀ i, v y i = 0 :=
    eventually_all.mpr (geo_generic_zero hu hQ hd hb hb')
  obtain ⟨y,hy,hy'⟩ := (he.and hz).exists
  exact hn' y hy (funext hy')

end
end Bogomolov
