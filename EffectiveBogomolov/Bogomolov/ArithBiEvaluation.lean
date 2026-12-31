import Bogomolov.ArithBiGrowth
import Bogomolov.ArithProjection

/-! Multiplicative bidegrees, their evaluation spaces, and monotonicity
of the Plücker height by projection along nonzero sections. -/
namespace Bogomolov
open Set Module
noncomputable section

variable {Y I J F : Type*} [Field F] {P : Y → I → F} {Q : Y → J → F}

theorem scale_eval_span [Fintype I] {c : Y → F}
    (h : ∀ z ∈ linearSeries P, z ≠ 0 → c*z ≠ 0) :
    Submodule.span F (range (fun x => c x • P x)) = Submodule.span F (range P) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _))
  · let f := (LinearMap.mulLeft F c).comp (linearSeries P).subtype
    have hf : Function.Injective f := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro z hz
      apply Subtype.ext
      by_contra hn
      exact h z z.prop hn hz
    have he : linearSeries (fun x => c x • P x) = LinearMap.range f := by
      rw [LinearMap.range_comp,Submodule.range_subtype,linearSeries,linearSeries,
        Submodule.map_span,← Set.range_comp]
      rfl
    change arithRank (fun x => c x • P x) = arithRank P
    rw [← linearSeries_rank,← linearSeries_rank,he,LinearMap.finrank_range_of_inj hf]

theorem scaledDiagonal_series (P : Y → I → F) (Q : Y → J → F) (a b : ℕ) :
    linearSeries (scaledDiagonal P Q a b) = biSeries P Q (a,b) := by
  rw [scaledDiagonal,linearSeries_diagonal,linearSeries_pow,linearSeries_pow]
  rfl

theorem scaledDiagonal_nonzero (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (a b : ℕ) (x : Y) : scaledDiagonal P Q a b x ≠ 0 :=
  outerVector_ne (veronese_ne _ (hp x)) (veronese_ne _ (hq x))

def biEvaluation (P : Y → I → F) (Q : Y → J → F) (k : Grid) :=
  Submodule.span F (range (scaledDiagonal P Q k.1 k.2))

theorem biEvaluation_rank [Fintype I] [Fintype J] (P : Y → I → F) (Q : Y → J → F) (k : Grid) :
    (finrank F (biEvaluation P Q k):ℤ) = biRank P Q k := by
  change (arithRank (scaledDiagonal P Q k.1 k.2):ℤ) = _
  rw [← linearSeries_rank,scaledDiagonal_series]
  rfl

theorem scaledDiagonal_product (P : Y → I → F) (Q : Y → J → F) (k l : Grid) (x : Y)
    (i : (Fin k.1 → I) × (Fin k.2 → J)) (j : (Fin l.1 → I) × (Fin l.2 → J)) :
    scaledDiagonal P Q k.1 k.2 x i * scaledDiagonal P Q l.1 l.2 x j =
      scaledDiagonal P Q (k+l).1 (k+l).2 x (Fin.append i.1 j.1,Fin.append i.2 j.2) := by
  change (seriesPower P _ _ _ * seriesPower Q _ _ _) *
    (seriesPower P _ _ _ * seriesPower Q _ _ _) =
      seriesPower P (k.1+l.1) x (Fin.append i.1 j.1) *
      seriesPower Q (k.2+l.2) x (Fin.append i.2 j.2)
  rw [← seriesPower_prod P,← seriesPower_prod Q]
  ring

variable [Fintype I] [Fintype J]

theorem biEvaluation_scale (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ)
    {k l : Grid} {c : Y → F} (hc : c ∈ biSeries P Q l) (hn : c ≠ 0) :
    Submodule.span F (range (fun x => c x • scaledDiagonal P Q k.1 k.2 x)) = biEvaluation P Q k := by
  apply scale_eval_span
  rw [scaledDiagonal_series]
  exact fun _ hz hz' => biSeries_regular hp hq hi hc hz hn hz'

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]

def biHeight (P : Y → I → F) (Q : Y → J → F) (k : Grid) :=
  grassHeight (biEvaluation P Q k)

theorem biHeight_monotone (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible Y (zariski (diagonalSeries P Q)) univ) :
    Monotone (biHeight P Q) := by
  intro k l hkl
  let m := l-k
  have h : m+k = l := Prod.ext (Nat.sub_add_cancel hkl.1) (Nat.sub_add_cancel hkl.2)
  obtain ⟨x,_⟩ := hi.1
  obtain ⟨i,hi'⟩ := Function.ne_iff.mp (scaledDiagonal_nonzero hp hq m.1 m.2 x)
  let c := fun y => scaledDiagonal P Q m.1 m.2 y i
  have hc : c ∈ biSeries P Q m := by
    rw [← scaledDiagonal_series]
    exact coordinate_section _ _
  let f := fun j : (Fin k.1 → I) × (Fin k.2 → J) => (Fin.append i.1 j.1,Fin.append i.2 j.2)
  have he : (biEvaluation P Q (m+k)).map (LinearMap.funLeft F F f) = biEvaluation P Q k := by
    rw [biEvaluation,Submodule.map_span,← Set.range_comp]
    have h' : (LinearMap.funLeft F F f ∘ scaledDiagonal P Q (m+k).1 (m+k).2) =
        fun x => c x • scaledDiagonal P Q k.1 k.2 x :=
      funext fun y => funext fun j => (scaledDiagonal_product P Q m k y i j).symm
    rw [h']
    exact biEvaluation_scale hp hq hi hc (Function.ne_iff.mpr ⟨x,hi'⟩)
  rw [← h,biHeight,biHeight,← he]
  exact grassHeight_projection _ _

end
end Bogomolov
