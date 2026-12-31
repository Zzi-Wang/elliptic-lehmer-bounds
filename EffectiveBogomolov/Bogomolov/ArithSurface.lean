import Bogomolov.ArithGridSection

/-! Algebraic Hodge index on a surface. The two projective series
may have base points and need not be birational individually. -/
namespace Bogomolov
open Filter Module
open scoped TensorProduct
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    {U V : Submodule K L}

theorem grid_section_left (H : Grid → ℤ) (r m n : ℕ) :
    diff r (fun i => H (i,n)) m = mixedDiff H r 0 (m,n) := by
  induction r generalizing m with
  | zero => rfl
  | succ r ih =>
    rw [diff_succ,ih,ih,mixedDiff_succ_left,fwdDiff]
    rfl

theorem biSpaceRank_grid_nonneg (hu : U.FG) (hv : V.FG) {i j n : ℕ}
    (h : GridOrder (biSpaceRank U V) (n+1)) (he : i+j = n) :
    0 ≤ mixedLead (biSpaceRank U V) i j := by
  obtain ⟨_,h₁,h₂⟩ := (((biSpaceRank_properties hu hv).1 i j).and (h.top he)).exists
  exact h₁.trans_eq h₂

theorem surface_rank_growth (hu : U.FG) (hv : V.FG) (h : GridOrder (biSpaceRank U V) 3)
    (hc : 0 < mixedLead (biSpaceRank U V) 0 2) (N : ℕ) :
    ∃ m n : ℕ, N ≤ n ∧ biSpaceRank U V (m,n) < biSpaceRank U V (m,n+1) := by
  let H := biSpaceRank U V
  have h₁ : ∀ᶠ k in atTop, fwdDiff gridY (fwdDiff gridY H) k = mixedLead H 0 2 :=
    h.top (i := 0) (j := 2) rfl
  have h₂ : ∀ᶠ k in atTop, 0 ≤ fwdDiff gridY H k := (biSpaceRank_properties hu hv).1 0 1
  obtain ⟨k,hk,hk',hk''⟩ :=
    (h₁.and (h₂.and (eventually_ge_atTop ((0,N):Grid)))).exists
  have he : 0 < fwdDiff gridY H (k+gridY) := by
    rw [fwdDiff] at hk
    change 0 < mixedLead H 0 2 at hc
    linarith
  exact ⟨k.1,k.2+1,Nat.le_succ_of_le hk''.2,sub_pos.mp he⟩

theorem surface_pencil [Infinite K] (hu : U.FG) (hv : V.FG)
    (h : GridOrder (biSpaceRank U V) 3) (hc : 0 < mixedLead (biSpaceRank U V) 0 2) :
    ∃ x ∈ V, ∃ y ∈ V, ∃ N, x ≠ 0 ∧ PencilRegular U V x y N ∧ Transcendental K (y/x) := by
  have hV : V ≠ ⊥ := by
    rintro rfl
    obtain ⟨m,n,_,hn⟩ := surface_rank_growth hu hv h hc 1
    have hz : biSpace U ⊥ (m,n+1) = ⊥ := by
      change U^m * (0 : Submodule K L)^(n+1) = 0
      rw [pow_succ,mul_zero,mul_zero]
    rw [biSpaceRank,biSpaceRank,hz,finrank_bot,Nat.cast_zero] at hn
    omega
  obtain ⟨x,hx,hx'⟩ := V.ne_bot_iff.mp hV
  obtain ⟨y,hy,N,hN⟩ := exists_regular_pencil hu hv hx
  obtain ⟨m,n,hn,he⟩ := surface_rank_growth hu hv h hc N
  exact ⟨x,hx,y,hy,N,hx',hN,hN.transcendental hu hv hx hy hx' hn he⟩

theorem surface_index_of_pencil {F : Type*} [Field F] [Algebra K F] [Algebra F L]
    [IsScalarTower K F L] (hu : U.FG) (hv : V.FG)
    (h : GridOrder (biSpaceRank U V) 3) (hc : 0 < mixedLead (biSpaceRank U V) 0 2)
    {x y : L} {N : ℕ} (hx : x ∈ V) (hy : y ∈ V) (hx' : x ≠ 0)
    (hp : PencilRegular U V x y N) {u : F} (he : u • x = y)
    (ht : Transcendental K u) (hf : PencilFractions K u) :
    mixedLead (biSpaceRank U V) 2 0 * mixedLead (biSpaceRank U V) 0 2 ≤
      mixedLead (biSpaceRank U V) 1 1 ^ 2 := by
  let H := biSpaceRank U V
  let G := biSpaceRank (restrictSeries F U) (restrictSeries F V)
  let f := pencilInclude K F L
  let e := pencilEval K F L
  let g := pencilEquation u f x y
  let A := scalarSpan F f U
  let B := scalarSpan F f V
  have := parameterTensor_domain L ht hf
  have h₀ : (fun k => G (k+gridY)) =ᶠ[atTop] fwdDiff gridY H := by
    filter_upwards [eventually_ge_atTop ((0,N):Grid)] with k hk
    exact hp.rank_cut hu hv hx hy hx' he ht hf k.1 hk.2
  obtain ⟨d,M,hM⟩ := h.section_affine h₀
  obtain ⟨q,hq⟩ := eventually_atTop.mp (h.top (i := 2) (j := 0) rfl)
  let s := max q.2 (max N M)
  have hs : q.2 ≤ s := le_max_left _ _
  have hs' : N ≤ s := (le_max_left N M).trans (le_max_right _ _)
  have hs'' : M ≤ s := (le_max_right N M).trans (le_max_right _ _)
  have ha : ∀ᶠ m in atTop, diff 2 (fun i => H (i,s)) m = mixedLead H 2 0 := by
    filter_upwards [eventually_ge_atTop q.1] with m hm
    rw [grid_section_left]
    exact hq _ ⟨hm,hs⟩
  have hb := biSpaceRank_grid_nonneg hu hv h (i := 1) (j := 1) rfl
  have hg : g ≠ 0 := parameterEquation_ne ht hx' y
  have hg' : g ∈ B :=
    Submodule.sub_mem _ (Submodule.smul_mem _ u (scalarSpan_mem _ _ hx))
      (scalarSpan_mem _ _ hy)
  have heg : e g = 0 := pencilEquation_zero f e (pencilEval_include K F L) he
  have hne : B.map e.toLinearMap ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨x,⟨f x,scalarSpan_mem _ _ hx,pencilEval_include K F L x⟩,hx'⟩
  have hlin (i) (hi : s ≤ i) (j) (hj : s ≤ j) :
      biSpaceRank (A.map e.toLinearMap) (B.map e.toLinearMap) (i,j) =
        mixedLead H 1 1 * i + mixedLead H 0 2*j + d := by
    unfold A B
    rw [scalarSpan_map _ _ _ (pencilEval_include K F L),
      scalarSpan_map _ _ _ (pencilEval_include K F L)]
    exact hM i (hs''.trans hi) j (hs''.trans hj)
  have hker (i) (_ : s ≤ i) (j) (hj : s ≤ j) :
      biSpace A B (i,j+1) ⊓ LinearMap.ker e.toLinearMap =
        (biSpace A B (i,j)).map (LinearMap.mulRight F g) := by
    unfold A B
    rw [← scalarSpan_biSpace,← scalarSpan_biSpace]
    exact pencil_kernel f e (pencilEval_include K F L) he hf hp hx hy i (hs'.trans hj)
  apply arith_surface_coeff (d := mixedLead H 0 2 * (s+2:ℤ)) ha
  filter_upwards with m
  have hi := arith_slice_surface (scalarSpan_fg F f hu) (scalarSpan_fg F f hv)
    hg hg' heg hne hb hc hlin hker m
  rw [biSpaceRank,← scalarSpan_biSpace,pencilInclude_rank] at hi
  exact hi


theorem biSpace_surface_index [Infinite K] (hu : U.FG) (hv : V.FG)
    (h : GridOrder (biSpaceRank U V) 3) :
    mixedLead (biSpaceRank U V) 2 0 * mixedLead (biSpaceRank U V) 0 2 ≤
      mixedLead (biSpaceRank U V) 1 1 ^ 2 := by
  by_cases hc : 0 < mixedLead (biSpaceRank U V) 0 2
  · obtain ⟨x,hx,y,hy,N,hx',hp,ht⟩ := surface_pencil hu hv h hc
    have he : pencilGen K (y/x) • x = y := by
      rw [Algebra.smul_def,IntermediateField.algebraMap_apply]
      exact div_mul_cancel₀ _ hx'
    exact surface_index_of_pencil hu hv h hc hx hy hx' hp he
      (pencilGen_transcendental ht) (pencilGen_fraction _)
  · have ha := biSpaceRank_grid_nonneg hu hv h (i := 2) (j := 0) rfl
    exact (mul_nonpos_of_nonneg_of_nonpos ha (not_lt.mp hc)).trans (sq_nonneg _)

end
end Bogomolov
