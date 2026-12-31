import Bogomolov.MetricCrofton
import Bogomolov.HilbertRank

/-! Reindexing homogeneous coordinates for the incidence charts.
The metric computation may use any distinguished coordinate. The
Hilbert function, projective topology and geometric degree are
preserved under this change of labels. -/

open Set MvPolynomial Module
namespace Bogomolov
noncomputable section

variable {I J A F : Type*} [Field F] (P : A → I → F) (r : J ≃ I)

def metricReindex (P : A → I → F) (r : J ≃ I) (a : A) := P a ∘ r

theorem metricReindex_rename (f : MvPolynomial I F) (a : A) :
    eval (metricReindex P r a) (rename r.symm f) = eval (P a) f := by
  rw [eval_rename,metricReindex,Function.comp_assoc]
  simp

theorem metricReindex_topology : zariski (metricReindex P r) = zariski P := by
  apply TopologicalSpace.ext
  funext s
  apply propext
  constructor
  · intro hs x hx
    obtain ⟨d,f,hf,he,h⟩ := hs x hx
    exact ⟨d,rename r f,hf.rename_isHomogeneous,by rw [eval_rename]; exact he,
      fun y hy => h y (by rw [eval_rename] at hy; exact hy)⟩
  · intro hs x hx
    obtain ⟨d,f,hf,he,h⟩ := hs x hx
    exact ⟨d,rename r.symm f,hf.rename_isHomogeneous,by rw [metricReindex_rename]; exact he,
      fun y hy => h y (by rw [metricReindex_rename] at hy; exact hy)⟩

theorem metricReindex_closed (hc : projectivelyClosed P) :
    projectivelyClosed (metricReindex P r) := by
  intro z hn he
  have hn' : z ∘ r.symm ≠ 0 := by
    intro h
    apply hn
    funext j
    simpa using congrFun h (r j)
  obtain ⟨x,c,hc',hx⟩ := hc (z ∘ r.symm) hn' (by
    rintro f ⟨⟨d,hd⟩,hf⟩
    rw [← eval_rename]
    exact he _ ⟨⟨d,hd.rename_isHomogeneous⟩,fun a => (metricReindex_rename P r f a).trans (hf a)⟩)
  refine ⟨x,c,hc',funext fun j => ?_⟩
  simpa [metricReindex] using congrFun hx (r j)

theorem metricReindex_nonzero (hn : ∀ x, P x ≠ 0) (x : A) : metricReindex P r x ≠ 0 := by
  intro he
  apply hn x
  funext i
  simpa [metricReindex] using congrFun he (r.symm i)

theorem metricReindex_separates
    (hs : ∀ x y c, c ≠ (0:F) → P x = c • P y → x = y) :
    ∀ x y c, c ≠ (0:F) → metricReindex P r x = c • metricReindex P r y → x = y := by
  intro x y c hc he
  apply hs x y c hc
  funext i
  simpa [metricReindex] using congrFun he (r.symm i)

theorem metricReindex_range (S : Set A) (d : ℕ) :
    LinearMap.range (restrictForms (metricReindex P r) S d) =
      LinearMap.range (restrictForms P S d) := by
  ext f
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨⟨rename r p.val,(show p.val.IsHomogeneous d from p.property).rename_isHomogeneous⟩,?_⟩
    funext x
    rw [restrictForms_apply,restrictForms_apply]
    exact eval_rename _ _ _
  · rintro ⟨p,rfl⟩
    refine ⟨⟨rename r.symm p.val,
      (show p.val.IsHomogeneous d from p.property).rename_isHomogeneous⟩,?_⟩
    funext x
    rw [restrictForms_apply,restrictForms_apply]
    exact metricReindex_rename _ _ _ _

variable [Fintype I] [Fintype J]

theorem metric_hilbert_restriction (S : Set A) (d : ℕ) :
    hilbert (locusIdeal P S) d =
      (finrank F (LinearMap.range (restrictForms P S d)) : ℤ) := by
  have : Module.Finite F (homogeneousSubmodule I F d) :=
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg ..)
  have h := (restrictForms P S d).finrank_range_add_finrank_ker
  rw [hilbert,← restrict_ker,Submodule.finrank_map_subtype_eq]
  omega

theorem metricReindex_hilbert (S : Set A) :
    hilbert (locusIdeal (metricReindex P r) S) = hilbert (locusIdeal P S) := by
  ext d
  rw [metric_hilbert_restriction,metric_hilbert_restriction,metricReindex_range]

theorem metricReindex_dimension (S : Set A) :
    dimension (metricReindex P r) S = dimension P S := by
  rw [dimension,dimension,metricReindex_hilbert]

theorem metricReindex_degree (S : Set A) :
    projectiveDegree (metricReindex P r) S = projectiveDegree P S := by
  rw [projectiveDegree,projectiveDegree,metricReindex_hilbert]

theorem metric_coordinate_order (i : I) :
    ∃ n : ℕ, ∃ e : Fin (n+1) ≃ I, e 0 = i := by
  classical
  have : Nonempty I := ⟨i⟩
  let n := Fintype.card I - 1
  have hn : Fintype.card I = n+1 :=
    (Nat.sub_add_cancel (Fintype.card_pos (α := I))).symm
  let e := (Fintype.equivFinOfCardEq hn).symm
  exact ⟨n,e.trans (Equiv.swap (e 0) i),Equiv.swap_apply_left (e 0) i⟩

end
end Bogomolov
