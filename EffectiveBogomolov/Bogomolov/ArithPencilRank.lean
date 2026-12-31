import Bogomolov.ArithParameterAlgebra

/-! Restriction to a pencil is represented by enlarging the coefficient
field inside the original function field. Every sufficiently high
bihomogeneous rank becomes its first difference in the cut direction. -/
namespace Bogomolov
open Module Filter IntermediateField
open scoped TensorProduct
noncomputable section

theorem arith_map_rank {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) (U : Submodule K M) [Module.Finite K U] :
    finrank K (U.map f) + finrank K ↥(U ⊓ LinearMap.ker f : Submodule K M) = finrank K U := by
  have h := (f.comp U.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq,Submodule.map_comap_eq,Submodule.range_subtype] at h
  exact h

theorem arith_map_rank_eq {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : M →ₗ[K] N) (U : Submodule K M)
    (hi : Function.Injective f) : finrank K (U.map f) = finrank K U := by
  have h := LinearMap.finrank_range_of_inj
    (show Function.Injective (f.comp U.subtype) from hi.comp U.subtype_injective)
  rw [LinearMap.range_comp,Submodule.range_subtype] at h
  exact h

variable {K F L : Type*} [Field K] [Field F] [Field L] [Algebra K L]
    {U V : Submodule K L} {x y : L} {N n : ℕ}

def restrictSeries (F : Type*) [Field F] [Algebra F L] (V : Submodule K L) :=
  scalarSpan F (AlgHom.id K L) V

variable [Algebra K F] [Algebra F L] [IsScalarTower K F L]

theorem restrictSeries_fg (F : Type*) [Field F] [Algebra K F] [Algebra F L]
    [IsScalarTower K F L] (hu : U.FG) : (restrictSeries F U).FG :=
  scalarSpan_fg F _ hu

theorem restrictSeries_mem (F : Type*) [Field F] [Algebra F L] {z : L} (hz : z ∈ U) :
    z ∈ restrictSeries F U := scalarSpan_mem F (AlgHom.id K L) hz

theorem PencilRegular.rank_cut (h : PencilRegular U V x y N) (hu : U.FG) (hv : V.FG)
    (hx : x ∈ V) (hy : y ∈ V) (hx' : x ≠ 0)
    {u : F} (ht : u • x = y) (ht' : Transcendental K u) (hf : PencilFractions K u)
    (m : ℕ) (hn : N ≤ n) :
    biSpaceRank (restrictSeries F U) (restrictSeries F V) (m,n+1) =
      biSpaceRank U V (m,n+1) - biSpaceRank U V (m,n) := by
  let f := pencilInclude K F L
  let e := pencilEval K F L
  have hd := parameterTensor_domain L ht' hf
  have hg := parameterEquation_ne ht' hx' y
  have hi : Function.Injective (LinearMap.mulRight F (pencilEquation u f x y)) :=
    fun _ _ he => mul_right_cancel₀ hg he
  have hl := scalarSpan_fg F f ((hu.pow m).mul (hv.pow (n+1)))
  have : Module.Finite F (scalarSpan F f (biSpace U V (m,n+1))) := Module.Finite.iff_fg.mpr hl
  have he := arith_map_rank e.toLinearMap (scalarSpan F f (biSpace U V (m,n+1)))
  rw [pencil_kernel f e (pencilEval_include K F L) ht hf h hx hy m hn,
    arith_map_rank_eq _ _ hi,scalarSpan_map _ _ _ (pencilEval_include K F L),
    scalarSpan_biSpace] at he
  unfold f at he
  rw [pencilInclude_rank,pencilInclude_rank] at he
  unfold biSpaceRank restrictSeries
  omega


theorem PencilRegular.rank_ratio (h : PencilRegular U V x y N)
    (hu : U.FG) (hv : V.FG) (hx : x ∈ V) (hy : y ∈ V) (hx' : x ≠ 0)
    (ht : Transcendental K (y/x)) (m : ℕ) (hn : N ≤ n) :
    biSpaceRank (restrictSeries K⟮y/x⟯ U) (restrictSeries K⟮y/x⟯ V) (m,n+1) =
      biSpaceRank U V (m,n+1) - biSpaceRank U V (m,n) := by
  have he : pencilGen K (y/x) • x = y := by
    rw [Algebra.smul_def,IntermediateField.algebraMap_apply]
    exact div_mul_cancel₀ _ hx'
  exact h.rank_cut hu hv hx hy hx' he (pencilGen_transcendental ht)
    (pencilGen_fraction _) m hn

theorem biSpaceRank_step_le (hu : U.FG) (hv : V.FG)
    (hx : x ∈ V) (hx' : x ≠ 0) (m n : ℕ) :
    biSpaceRank U V (m,n) ≤ biSpaceRank U V (m,n+1) := by
  have := biSpace_finite hu hv (m,n+1)
  have hi : Function.Injective (LinearMap.mulRight K x) := fun _ _ h => mul_right_cancel₀ hx' h
  have h : (biSpace U V (m,n)).map (LinearMap.mulRight K x) ≤ biSpace U V (m,n+1) := by
    rintro _ ⟨z,hz,rfl⟩
    exact biSpace_mul_right hz hx
  have he := Submodule.finrank_mono h
  rw [arith_map_rank_eq _ _ hi] at he
  exact Int.ofNat_le.mpr he

theorem projective_cut_alternative [Infinite K] (hu : U.FG) (hv : V.FG)
    (hV : V ≠ ⊥) :
    (∀ᶠ k in atTop, fwdDiff gridY (biSpaceRank U V) k = 0) ∨
    ∃ t : L, Transcendental K t ∧ ∀ᶠ k in atTop,
      biSpaceRank (restrictSeries K⟮t⟯ U) (restrictSeries K⟮t⟯ V) (k+gridY) =
        fwdDiff gridY (biSpaceRank U V) k := by
  obtain ⟨x,hx,hx'⟩ := V.ne_bot_iff.mp hV
  obtain ⟨y,hy,N,h⟩ := exists_regular_pencil hu hv hx
  by_cases ht : Transcendental K (y/x)
  · right
    refine ⟨y/x,ht,?_⟩
    filter_upwards [eventually_ge_atTop ((0,N) : Grid)] with k hk
    exact h.rank_ratio hu hv hx hy hx' ht k.1 hk.2
  · left
    filter_upwards [eventually_ge_atTop ((0,N) : Grid)] with k hk
    apply sub_eq_zero.mpr
    have hl := biSpaceRank_step_le hu hv hx hx' k.1 k.2
    exact (hl.eq_or_lt.resolve_right (fun h' =>
      ht (h.transcendental hu hv hx hy hx' hk.2 h'))).symm

end
end Bogomolov
