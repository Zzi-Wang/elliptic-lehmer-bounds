import Mordell.General.FormRestriction
import Mordell.AlgebraicGeometry.ProjectiveSpace.KPointCoordinates
import Bogomolov.Biforms

/-! Evaluation of bidegree sections on rational points in the standard charts. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Faltings
open scoped MonoidalCategory LinearAlgebra.Projectivization
open Stacks.ProjectiveFromSections (resT resO)
noncomputable section
universe u
namespace SchemeBridge
attribute [local instance] MvPolynomial.gradedAlgebra
  Stacks.SheafInternalHom.schemeMonoidalCategory
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse
variable {K : Type u} [Field K] {n : ℕ} {Y : Scheme.{u}}

abbrev projMap (K : Type u) [Field K] (n : ℕ) :=
  projectiveSpaceOver n (Spec (.of K)) ↘ Spec (.of K)

abbrev projPair (K : Type u) [Field K] (n : ℕ) :=
  pullback (projMap K n) (projMap K n)

abbrev pairFst (ψ : Y ⟶ projPair K n) := ψ ≫ pullback.fst (projMap K n) (projMap K n)
abbrev pairSnd (ψ : Y ⟶ projPair K n) := ψ ≫ pullback.snd (projMap K n) (projMap K n)

abbrev projTwisting (K : Type u) [Field K] (n : ℕ) (d : ℤ) :=
  (Scheme.Modules.pullback (projectiveSpaceOver.toIntegralAtUniverse n (Spec (.of K)))).obj
    (projectiveSpaceAtUniverseTwistingSheaf.{u} n d)

abbrev pairBundle (ψ : Y ⟶ projPair K n) (d e : ℕ) : Y.Modules :=
  (Scheme.Modules.pullback ψ).obj
    ((Scheme.Modules.pullback (pullback.fst (projMap K n) (projMap K n))).obj
        (projTwisting K n d) ⊗
      (Scheme.Modules.pullback (pullback.snd (projMap K n) (projMap K n))).obj
        (projTwisting K n e))

abbrev biForms (K : Type u) [Field K] (n d e : ℕ) :=
  MvPolynomial.weightedHomogeneousSubmodule K
    (Bogomolov.biWeight (Fin (n+1)) (Fin (n+1))) (d,e)

def biSection (ψ : Y ⟶ projPair K n) {d e : ℕ} (G : biForms K n d e) :
    Γ(pairBundle ψ d e, ⊤) :=
  vojtaFormRestriction ψ d e (G.val.map (Scheme.ΓSpecIso (.of K)).inv.hom)

abbrev pointEval (t : Spec (.of K) ⟶ Y) (U : Y.Opens) (h : ⊤ ≤ t ⁻¹ᵁ U) :
    Γ(Y,U) →+* K := (t.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of K)).hom).hom

abbrev pointIntegral (y : Spec (.of K) ⟶ projectiveSpaceOver n (Spec (.of K))) :=
  y ≫ projectiveSpaceOver.toIntegralAtUniverse n (Spec (.of K))

theorem exists_pair_chart (ψ : Y ⟶ projPair K n) (t : Spec (.of K) ⟶ Y) :
    ∃ i j : Fin (n+1), ⊤ ≤ t ⁻¹ᵁ chartPair ψ i j := by
  obtain ⟨i,hi⟩ := exists_mem_basicOpen_X_pow n 1
    (pointIntegral (t ≫ pairFst ψ) (IsLocalRing.closedPoint K))
  obtain ⟨j,hj⟩ := exists_mem_basicOpen_X_pow n 1
    (pointIntegral (t ≫ pairSnd ψ) (IsLocalRing.closedPoint K))
  rw [pow_one] at hi hj
  refine ⟨i,j,fun a _ => ?_⟩
  rw [Subsingleton.elim a (IsLocalRing.closedPoint K)]
  exact ⟨hi,hj⟩

theorem pointEval_res {t : Spec (.of K) ⟶ Y} {U V : Y.Opens} (e : U ≤ V)
    (h : ⊤ ≤ t ⁻¹ᵁ U) (v : Γ(Y,V)) :
    pointEval t U h (resO e v) =
      pointEval t V (h.trans ((TopologicalSpace.Opens.map t.base).map (homOfLE e)).le) v := by
  exact ConcreteCategory.congr_hom
    (Scheme.Hom.map_appLE_assoc t h (homOfLE e).op (Scheme.ΓSpecIso (.of K)).hom) v

theorem pointEval_app {Z : Scheme.{u}} {t : Spec (.of K) ⟶ Y} (f : Y ⟶ Z)
    (U : Z.Opens) (h : ⊤ ≤ t ⁻¹ᵁ f ⁻¹ᵁ U) (v : Γ(Z,U)) :
    pointEval t _ h (f.app U v) = pointEval (t ≫ f) U h v := by
  exact ConcreteCategory.congr_hom
    (Scheme.Hom.comp_appLE_assoc t f U ⊤ h (Scheme.ΓSpecIso (.of K)).hom).symm v

theorem pointEval_ratio {Z : Scheme.{u}} (p : Z ⟶ projectiveSpaceOver n (Spec (.of K)))
    (t : Spec (.of K) ⟶ Y) (f : Y ⟶ Z) (i a : Fin (n+1)) {U : Z.Opens}
    (e : U ≤ p ⁻¹ᵁ projectiveSpaceOver.toIntegralAtUniverse n (Spec (.of K)) ⁻¹ᵁ projChart n i)
    (h : ⊤ ≤ t ⁻¹ᵁ f ⁻¹ᵁ U) :
    pointEval t _ h (f.app U (resO e (p.app _
      ((projectiveSpaceOver.toIntegralAtUniverse n (Spec (.of K))).app _ (projRatio n i a))))) =
    intVal (pointIntegral (t ≫ f ≫ p)) i
      (fun _ ha => e (h ha)) a := by
  erw [pointEval_app,pointEval_res e,pointEval_app p,pointEval_app]
  exact congrFun (intVal_congr (show ((t ≫ f) ≫ p) ≫ _ = pointIntegral (t ≫ f ≫ p) by
    rw [Category.assoc t f p]) rfl _ _) a


theorem pointEval_top {t : Spec (.of K) ⟶ Y} {f : Y ⟶ Spec (.of K)} (ht : t ≫ f = 𝟙 _)
    {U : Y.Opens} (h : ⊤ ≤ t ⁻¹ᵁ U) (v : K) :
    pointEval t U h (resO le_top (f.appTop ((Scheme.ΓSpecIso (.of K)).inv v))) = v := by
  let v' := (Scheme.ΓSpecIso (.of K)).inv v
  refine (pointEval_res (V := ⊤) le_top h (f.appTop v')).trans ?_
  refine (pointEval_app (t := t) f ⊤ (le_refl _) v').trans ?_
  have h' (a : Spec (.of K) ⟶ Spec (.of K)) (ha : a = 𝟙 _) (hh : ⊤ ≤ a ⁻¹ᵁ ⊤) :
      pointEval a ⊤ hh ((Scheme.ΓSpecIso (.of K)).inv v) = v := by
    subst a
    have hh' : Scheme.Hom.appLE (𝟙 (Spec (.of K))) ⊤ ⊤ hh = 𝟙 _ := by
      unfold Scheme.Hom.appLE
      erw [Scheme.Hom.id_app, Category.id_comp]
      exact (Spec (.of K)).presheaf.map_id (Opposite.op ⊤)
    unfold pointEval
    rw [hh',Category.id_comp]
    exact ConcreteCategory.congr_hom ((Scheme.ΓSpecIso (.of K)).inv_hom_id) v
  exact h' _ ht _

theorem pointEval_coeff (ψ : Y ⟶ projPair K n) (t : Spec (.of K) ⟶ Y)
    (ht : t ≫ pairFst ψ ≫ projMap K n = 𝟙 _) {U : Y.Opens} (h : ⊤ ≤ t ⁻¹ᵁ U) :
    ((pointEval t U h).comp (coeffMap ψ U)).comp (Scheme.ΓSpecIso (.of K)).inv.hom =
      RingHom.id K := by
  ext v
  exact pointEval_top (f := ψ ≫ pullback.fst _ _ ≫ projMap K n)
    (by rwa [pairFst,Category.assoc ψ] at ht) h v


variable (ψ : Y ⟶ projPair K n) (t : Spec (.of K) ⟶ Y) {i j : Fin (n+1)}

abbrev pairVal₁ (h : ⊤ ≤ t ⁻¹ᵁ chartPair ψ i j) : Fin (n+1) → K :=
  intVal (pointIntegral (t ≫ pairFst ψ)) i (fun _ ha => (h ha).1)

abbrev pairVal₂ (h : ⊤ ≤ t ⁻¹ᵁ chartPair ψ i j) : Fin (n+1) → K :=
  intVal (pointIntegral (t ≫ pairSnd ψ)) j (fun _ ha => (h ha).2)

abbrev chartScalar {d e : ℕ} (i j : Fin (n+1)) (G : biForms K n d e) :=
  (G.val.map (Scheme.ΓSpecIso (.of K)).inv.hom).eval₂
    (coeffMap ψ (chartPair ψ i j)) (Sum.elim (xiFst ψ i j) (xiSnd ψ i j))

theorem chartScalar_section {d e : ℕ} (G : biForms K n d e) :
    resT (chartPair ψ i j) (biSection ψ G) =
      chartScalar ψ i j G • resT (chartPair ψ i j) (baseSec ψ d e i j) := by
  apply resT_vojtaFormRestriction
  have hG : G.val.IsWeightedHomogeneous (Bogomolov.biWeight _ _) (d,e) := G.property
  exact fun _ hc => hG fun hz => hc (by rw [MvPolynomial.coeff_map,hz,map_zero])

theorem chartScalar_eval (ht : t ≫ pairFst ψ ≫ projMap K n = 𝟙 _)
    (h : ⊤ ≤ t ⁻¹ᵁ chartPair ψ i j) {d e : ℕ} (G : biForms K n d e) :
    pointEval t _ h (chartScalar ψ i j G) =
      MvPolynomial.eval (Sum.elim (pairVal₁ ψ t h) (pairVal₂ ψ t h)) G.val := by
  have he : (fun b => pointEval t _ h (Sum.elim (xiFst ψ i j) (xiSnd ψ i j) b)) =
      Sum.elim (pairVal₁ ψ t h) (pairVal₂ ψ t h) := by
    funext b
    cases b with
    | inl a => exact pointEval_ratio (pullback.fst (projMap K n) (projMap K n)) t ψ i a inf_le_left h
    | inr a => exact pointEval_ratio (pullback.snd (projMap K n) (projMap K n)) t ψ j a inf_le_right h
  unfold chartScalar
  rw [MvPolynomial.hom_eval₂,MvPolynomial.eval₂_map,pointEval_coeff ψ t ht h,he]
  rfl

end SchemeBridge
end

