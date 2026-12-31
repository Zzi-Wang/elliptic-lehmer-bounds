import SchemeBridge.GlobalSections
import SchemeBridge.BiValues
import Bogomolov.DiagonalForms

/-! Comparison of the dimension of the diagonal series and the Hilbert
function by evaluating sections in local frames. -/
open CategoryTheory AlgebraicGeometry Faltings Bogomolov
noncomputable section
universe u
namespace SchemeBridge
variable {K : Type u} [Field K] {Y : Scheme.{u}} {n : ℕ}

theorem biValue_frame {ψ : Y ⟶ projPair K n} {t : Spec (.of K) ⟶ Y}
    {x y : Fin (n+1) → K} (hx : represents (t ≫ pairFst ψ) x)
    (hy : represents (t ≫ pairSnd ψ) y) (d e : ℕ) :
    ∃ (E : PointFrame (pairBundle ψ d e) t) (c : K), c ≠ 0 ∧
      ∀ G : biForms K n d e, E.value (biSection ψ G) = c * biValue x y G := by
  obtain ⟨i,j,h⟩ := exists_pair_chart ψ t
  let E : PointFrame (pairBundle ψ d e) t :=
    ⟨chartPair ψ i j,h,baseSec ψ d e i j,fun _ hu => mem_nonvanishingLocus_baseSec ψ d e i j hu⟩
  obtain ⟨c,hc,he⟩ := represents.chart h hx hy d e
  refine ⟨E,c,hc,fun G => ?_⟩
  exact (E.value_of_smul (a := chartScalar ψ i j G) (chartScalar_section ψ G)).trans (he G)

variable [IsAlgClosed K] [IsIntegral Y] (f : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f]

theorem scaled_section_injective {M : Y.Modules} [Stacks.Ample.IsInvertibleModule Y M]
    {I : Type*} [Nonempty I] (t : I → RationalPoint f) (ht : Function.Surjective t)
    (E : ∀ i, PointFrame M (t i).val) (c : I → K) (hc : ∀ i, c i ≠ 0) :
    Function.Injective (LinearMap.pi fun i => c i • PointFrame.evalLinear f (t i) (E i)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro s hs
  have hv (q : RationalPoint f) : ∃ D : PointFrame M q.val, D.value s = 0 := by
    obtain ⟨i,rfl⟩ := ht q
    have hx : c i * (E i).value s = 0 := congrFun hs i
    exact ⟨E i,(mul_eq_zero.mp hx).resolve_left (hc i)⟩
  choose D hD using hv
  exact PointFrame.detect f (t (Classical.arbitrary I)) D s hD

theorem diagonal_biSection_dimension {A : Type*} (P : A → Fin (n+1) → K)
    (S : Set A) (hs : S.Nonempty) (t : S → RationalPoint f) (ht : Function.Surjective t)
    (ψ : Y ⟶ projPair K n)
    (h₁ : ∀ i : S, represents ((t i).val ≫ pairFst ψ) (P i))
    (h₂ : ∀ i : S, represents ((t i).val ≫ pairSnd ψ) (P i))
    (d e : ℕ) (hr : Function.Surjective (biSection ψ (d := d) (e := e))) :
    hilbert (locusIdeal P S) (d+e) =
      (Module.finrank K (globalModule f (pairBundle ψ d e)) : ℤ) := by
  have : Nonempty S := hs.to_subtype
  choose E c hc hE using fun i => biValue_frame (h₁ i) (h₂ i) d e
  let T := LinearMap.pi fun i => (c i)⁻¹ • PointFrame.evalLinear f (t i) (E i)
  have hi : Function.Injective T :=
    scaled_section_injective f t ht E _ (fun i => inv_ne_zero (hc i))
  have he (G : biForms K n d e) (i : S) : T (biSection ψ G) i = biValue (P i) (P i) G := by
    change (c i)⁻¹ * (E i).value (biSection ψ G) = _
    rw [hE,inv_mul_cancel_left₀ (hc i)]
  apply diagonal_dimension P S d e T hi
  ext g
  constructor
  · rintro ⟨s,rfl⟩
    obtain ⟨G,hG⟩ := hr s
    refine ⟨G.val,G.property,fun i => ?_⟩
    exact (he G i).symm.trans (congrArg (fun x => T x i) hG)
  · rintro ⟨G,hG,hg⟩
    exact ⟨biSection ψ ⟨G,hG⟩,funext fun i => (he ⟨G,hG⟩ i).trans (hg i)⟩

end SchemeBridge
end

