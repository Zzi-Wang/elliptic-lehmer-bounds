import SchemeBridge.BiFiber

/-! Values of corresponding forms differ by one scalar on each rational fibre. -/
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

def represents (z : Spec (.of K) ⟶ projectiveSpaceOver n (Spec (.of K))) (x : Fin (n+1) → K) :
    Prop :=
  ∃ (hz : z ≫ projMap K n = 𝟙 _) (hx : x ≠ 0),
    kPointProjectivization z hz = Projectivization.mk K x hx

theorem represents.integral {z : Spec (.of K) ⟶ projectiveSpaceOver n (Spec (.of K))}
    {x : Fin (n+1) → K} (h : represents z x) (i : Fin (n+1))
    (hi : ⊤ ≤ pointIntegral z ⁻¹ᵁ projChart n i) :
    ∃ c : K, c ≠ 0 ∧ intVal (pointIntegral z) i hi = c • x := by
  obtain ⟨hz,hx,he⟩ := h
  obtain ⟨hn,hi'⟩ := kPointProjectivization_eq_mk_intVal z hz i hi
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp (hi'.symm.trans he)
  exact ⟨c.val,c.ne_zero,hc.symm⟩

def biValue {d e : ℕ} (x y : Fin (n+1) → K) (G : biForms K n d e) : K :=
  MvPolynomial.eval (Sum.elim x y) G.val

theorem represents.chart {ψ : Y ⟶ projPair K n} {t : Spec (.of K) ⟶ Y}
    {i j : Fin (n+1)} (h : ⊤ ≤ t ⁻¹ᵁ chartPair ψ i j)
    {x y : Fin (n+1) → K} (hx : represents (t ≫ pairFst ψ) x) (hy : represents (t ≫ pairSnd ψ) y)
    (d e : ℕ) :
    ∃ c : K, c ≠ 0 ∧ ∀ G : biForms K n d e,
      pointEval t _ h (chartScalar ψ i j G) = c * biValue x y G := by
  obtain ⟨a,ha,he⟩ := hx.integral i (fun _ hb => (h hb).1)
  obtain ⟨b,hb,hf⟩ := hy.integral j (fun _ ht => (h ht).2)
  change pairVal₁ ψ t h = _ at he
  change pairVal₂ ψ t h = _ at hf
  have ht : t ≫ pairFst ψ ≫ projMap K n = 𝟙 _ := (Category.assoc _ _ _).symm.trans hx.choose
  refine ⟨a^d * b^e,mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb),fun G => ?_⟩
  rw [chartScalar_eval ψ t ht h, he,hf]
  exact Bogomolov.biform_scale G.property a b x y

theorem biValue_transport {ψ φ : Y ⟶ projPair K n} {t : Spec (.of K) ⟶ Y}
    {d e a b : ℕ} (T : pairBundle φ d e ≅ pairBundle ψ a b)
    {p q x y : Fin (n+1) → K}
    (hp : represents (t ≫ pairFst φ) p) (hq : represents (t ≫ pairSnd φ) q)
    (hx : represents (t ≫ pairFst ψ) x) (hy : represents (t ≫ pairSnd ψ) y) :
    ∃ c : K, c ≠ 0 ∧ ∀ (F : biForms K n d e) (G : biForms K n a b),
      T.hom.app ⊤ (biSection φ F) = biSection ψ G →
        biValue x y G = c * biValue p q F := by
  obtain ⟨i,j,hu⟩ := exists_pair_chart φ t
  obtain ⟨k,l,hv⟩ := exists_pair_chart ψ t
  obtain ⟨u,hu',h₁⟩ := represents.chart hu hp hq d e
  obtain ⟨v,hv',h₂⟩ := represents.chart hv hx hy a b
  have hs : (chartPair φ i j : Set Y) ⊆ Stacks.Ample.nonvanishingLocus
      (pairBundle φ d e) (baseSec φ d e i j) := fun _ h => mem_nonvanishingLocus_baseSec φ d e i j h
  have hr : chartPair ψ k l ≤ Stacks.ProjectiveFromSections.nvOpen
      (pairBundle ψ a b) (baseSec ψ a b k l) := fun _ h => mem_nonvanishingLocus_baseSec ψ a b k l h
  obtain ⟨c,hc,hw⟩ := transport_chart_scalars T hs hr t hu hv
  refine ⟨c*u/v,div_ne_zero (mul_ne_zero hc hu') hv',fun F G he => ?_⟩
  have hh := hw _ _ _ _ (chartScalar_section φ F) (chartScalar_section ψ G) he
  rw [h₁,h₂] at hh
  apply mul_left_cancel₀ hv'
  rw [hh,← mul_assoc v, mul_div_cancel₀ _ hv',mul_assoc]

end SchemeBridge
end

