import Bogomolov.ColonDivision

/-! A dimension inequality for successive negative twists over a
simple transcendental pencil. -/
namespace Bogomolov
open Module IntermediateField
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    {U V W B : Submodule K L} {x y : L} {N : ℕ}

theorem biSpace_nonzero (hu : U ≠ ⊥) (hv : V ≠ ⊥) (k : Grid) : biSpace U V k ≠ ⊥ := by
  obtain ⟨a,ha,ha'⟩ := U.ne_bot_iff.mp hu
  obtain ⟨b,hb,hb'⟩ := V.ne_bot_iff.mp hv
  exact (biSpace U V k).ne_bot_iff.mpr ⟨_,
    Submodule.mul_mem_mul (U.pow_mem_pow ha k.1) (V.pow_mem_pow hb k.2),
    mul_ne_zero (pow_ne_zero _ ha') (pow_ne_zero _ hb')⟩

theorem seriesColon_iff_mul {C : Submodule K L} :
    C ≤ seriesColon W B ↔ C * B ≤ W :=
  ⟨fun h => Submodule.mul_le.mpr (fun _ ha _ hb => seriesColon_mul (h ha) hb),
    fun h _ ha _ hb => h (Submodule.mul_mem_mul ha hb)⟩

variable {F : Type*} [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L]

omit [IsScalarTower K F L] [Algebra K F] in
theorem restrictSeries_ne_bot (F : Type*) [Field F] [Algebra F L] (h : U ≠ ⊥) :
    restrictSeries F U ≠ ⊥ := by
  obtain ⟨a,ha,hne⟩ := U.ne_bot_iff.mp h
  exact (restrictSeries F U).ne_bot_iff.mpr ⟨a,restrictSeries_mem F ha,hne⟩

omit [IsScalarTower K F L] [Algebra K F] in
theorem restrictSeries_colon (F : Type*) [Field F] [Algebra F L] (W B : Submodule K L) :
    restrictSeries F (seriesColon W B) ≤ seriesColon (restrictSeries F W) (restrictSeries F B) := by
  rw [seriesColon_iff_mul,restrictSeries,restrictSeries,← scalarSpan_mul]
  apply (scalarSpan_le _ _).mpr
  exact fun _ ha => restrictSeries_mem F (seriesColon_iff_mul.mp le_rfl ha)

theorem PencilRegular.colon_rank (h : PencilRegular U V x y N) (hu : U.FG) (hv : V.FG)
    (hx : x ∈ V) (hy : y ∈ V) (hx' : x ≠ 0)
    {u : F} (ht : u • x = y) (hf : PencilFractions K u)
    (m s : ℕ) (hs : N ≤ s) (hB : B ≠ ⊥) :
    finrank K (seriesColon (biSpace U V (m,s+1)) B) ≤
      finrank K (seriesColon (biSpace U V (m,s+1)) (B*V)) +
      finrank F (seriesColon (restrictSeries F (biSpace U V (m,s+1))) (restrictSeries F B)) := by
  let f := pencilInclude K F L
  let e := pencilEval K F L
  let W := biSpace U V (m,s+1)
  have hB' : B*V ≠ ⊥ := by
    obtain ⟨a,ha,ha'⟩ := B.ne_bot_iff.mp hB
    exact (B*V).ne_bot_iff.mpr ⟨_,Submodule.mul_mem_mul ha hx,mul_ne_zero ha' hx'⟩
  have hW : Module.Finite K W := biSpace_finite hu hv _
  have hW' : Module.Finite F (restrictSeries F W) :=
    Module.Finite.iff_fg.mpr (restrictSeries_fg F (Module.Finite.iff_fg.mp hW))
  have := seriesColon_finite (W := restrictSeries F W) (restrictSeries_ne_bot F hB)
  have h₁ := seriesColon_finite (W := W) hB
  have h₂ := seriesColon_finite (W := W) hB'
  have : Module.Finite F (scalarSpan F f (seriesColon W B)) :=
    Module.Finite.iff_fg.mpr (scalarSpan_fg _ _ (Module.Finite.iff_fg.mp h₁))
  have : Module.Finite F (scalarSpan F f (seriesColon W (B*V))) :=
    Module.Finite.iff_fg.mpr (scalarSpan_fg _ _ (Module.Finite.iff_fg.mp h₂))
  have he := arith_map_rank e.toLinearMap (scalarSpan F f (seriesColon W B))
  have hker := colon_kernel f e (pencilEval_include K F L) ht hf h hx hy hx' m B hs
  have hle := (Submodule.finrank_mono hker).trans (Submodule.finrank_map_le _ _)
  rw [scalarSpan_map F f e (pencilEval_include K F L)] at he
  have him := Submodule.finrank_mono (restrictSeries_colon F W B)
  change finrank F (restrictSeries F (seriesColon W B)) + _ = _ at he
  unfold f at hle he
  rw [pencilInclude_rank] at he hle
  change _ ≤ _ + finrank F (seriesColon (restrictSeries F W) (restrictSeries F B))
  exact he.symm.trans_le ((Nat.add_comm _ _).trans_le (Nat.add_le_add hle him))

end
end Bogomolov

