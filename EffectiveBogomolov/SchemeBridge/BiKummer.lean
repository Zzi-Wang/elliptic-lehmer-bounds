import SchemeBridge.BiSquare

/-! High Veronese embeddings of a polarized abelian variety have global
bidegree (2,2) equations for the pair of sum and difference maps. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Picard
open scoped MonoidalCategory MonObj
noncomputable section
universe u
namespace SchemeBridge
open CategoryTheory.CartesianMonoidalCategory
attribute [local instance] pointGroup
variable {K : Type u} [Field K] {A : Over (Spec (.of K))}
    [GrpObj A] [IsAbelianVariety K A] [IsProjectiveVariety K A.hom]
    {n : ℕ} (φ : Faltings.ProjectiveEmbedding A.hom n)

open Bogomolov

theorem eventually_biSection_surjective {Y : Scheme.{u}} (ψ : Y ⟶ projPair K n)
    [IsClosedImmersion ψ] :
    ∃ d₀ : ℕ, ∀ a b : ℕ, d₀ ≤ a → d₀ ≤ b → Function.Surjective (biSection ψ (d := a) (e := b)) :=
  Faltings.exists_surjective_vojtaFormRestriction ψ

variable [IsAlgClosed K] (L : Polarization A) {k : ℕ}

theorem exists_polarized_veronese (hφ : mapPic φ.hom = k • L.pic) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → 0 < d ∧
      Nonempty (PolarizedModel (veronese d ∘ coord A φ)) := by
  let _ := inputPair_closed φ
  obtain ⟨m,hm⟩ := eventually_biSection_surjective (inputPair φ)
  refine ⟨m+1,fun d hd => ⟨by omega,?_⟩⟩
  obtain ⟨T⟩ := polarized_pair_iso φ L hφ d
  let F : ((Fin d → Fin (n+1)) × (Fin d → Fin (n+1))) → biForms K n d d :=
    fun i => ⟨biTensor K i.1 i.2,biTensor_hom K i.1 i.2⟩
  have hh (i) := hm (2*d) (2*d) (by omega) (by omega)
    (T.hom.app ⊤ (biSection (outputPair φ) (F i)))
  choose G hG using hh
  refine ⟨highModel A φ (d := d) (by omega) (fun i => (G i).val) (fun i => (G i).property) ?_⟩
  intro x y
  obtain ⟨hx,hy⟩ := inputPair_represents φ x y
  obtain ⟨hp,hq⟩ := outputPair_represents φ x y
  obtain ⟨c,hc,ht⟩ := biValue_transport T hp hq hx hy
  refine ⟨c,hc,funext fun i => (ht (F i) (G i) (hG i).symm).trans ?_⟩
  exact congrArg (c * ·) (eval_biTensor (coord A φ (x+y)) (coord A φ (x-y)) i.1 i.2)

end SchemeBridge
end

