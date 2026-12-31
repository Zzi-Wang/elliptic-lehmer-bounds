import Bogomolov.GeoTanSiegel

/-! The Hilbert function of a compact holomorphic image has polynomial
growth bounded by the dimension of its analytic parametrization.
A finite collection of Taylor blocks separates all degree-n sections. -/
namespace Bogomolov
open Set Filter Module Topology Metric
noncomputable section
variable {I A E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {P : A → I → ℂ} {f : E → A}

theorem geo_siegel_rank (hf : ∀ x, GeoHolomorphic P f x) (hn : ∀ x, P x ≠ 0)
    {K : Set E} (hk : IsCompact K) (hcov : ∀ x, ∃ y ∈ K, f y = x) :
    ∃ C : ℕ, ∀ n : ℕ, finrank ℂ (evaluationSpace P n) ≤ C * (n+1)^finrank ℂ E := by
  classical
  let b := finBasis ℂ E
  choose U hu hs using fun x => geo_siegel_local b (hf x) hn
  obtain ⟨t,_,ht⟩ := hk.elim_nhds_subcover U fun x _ => hu x
  refine ⟨t.card,fun n => ?_⟩
  choose v hv using fun x => hs x n
  let J := ↥t × (Fin (finrank ℂ E) → Fin (n+1))
  let w := fun i : J => v i.1.val i.2
  have he : evaluationSpace P n ≤ Submodule.span ℂ (range w) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    by_contra hn'
    obtain ⟨l,hl,hsub⟩ := Submodule.exists_le_ker_of_notMem hn'
    let L := l.toContinuousLinearMap
    let s := range (fun y => geoProjectiveSize L (P y))
    let M := sSup s
    have hm (y) : geoProjectiveSize L (P y) ≤ M :=
      le_csSup (show BddAbove s from ⟨‖L‖,by
        rintro _ ⟨z,rfl⟩
        exact geoProjectiveSize_bound L (hn _)⟩) (mem_range_self _)
    have hpos : 0 < M := (div_pos (norm_pos_iff.mpr hl)
      (pow_pos (norm_pos_iff.mpr (hn x)) n)).trans_le (hm x)
    have hle : M ≤ M/2 := by
      refine csSup_le (show s.Nonempty from ⟨_,mem_range_self x⟩) ?_
      rintro _ ⟨y,rfl⟩
      obtain ⟨z,hz,rfl⟩ := hcov y
      obtain ⟨a,ha⟩ := mem_iUnion.mp (ht hz)
      obtain ⟨ha',hza⟩ := mem_iUnion.mp ha
      exact hv a L M hpos.le hm (fun i =>
        hsub (Submodule.subset_span (mem_range_self (f := w) (⟨a,ha'⟩,i)))) _ hza
    linarith
  refine (Submodule.finrank_mono he).trans ((finrank_range_le_card (R := ℂ) w).trans_eq ?_)
  simp [J]

end
end Bogomolov