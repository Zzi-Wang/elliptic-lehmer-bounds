import Bogomolov.ArithPencilParameter
import Bogomolov.ArithPencilFractions

/-! Scalar extension for multiplicative spaces of sections. -/
namespace Bogomolov
open Set Module
noncomputable section
variable {K L D : Type*} [Field K] [CommRing L] [Algebra K L]
    [CommRing D] [Algebra K D] (F : Type*) [Field F] [Algebra K F] [Algebra F D]
    [IsScalarTower K F D] (f : L →ₐ[K] D)

def scalarSpan (U : Submodule K L) := Submodule.span F (f '' (U : Set L))

omit [Algebra K F] [IsScalarTower K F D] in
theorem scalarSpan_mem {U : Submodule K L} {x : L} (hx : x ∈ U) :
    f x ∈ scalarSpan F f U := Submodule.subset_span ⟨x,hx,rfl⟩

omit [Algebra K F] [IsScalarTower K F D] in
theorem scalarSpan_le {U : Submodule K L} {W : Submodule F D} :
    scalarSpan F f U ≤ W ↔ ∀ x ∈ U, f x ∈ W := by
  rw [scalarSpan,Submodule.span_le]
  exact Set.image_subset_iff

omit [Algebra K F] [IsScalarTower K F D] in
theorem scalarSpan_mul (U V : Submodule K L) :
    scalarSpan F f (U*V) = scalarSpan F f U * scalarSpan F f V := by
  refine le_antisymm ((scalarSpan_le _ _).mpr ?_) ?_
  · intro x hx
    refine Submodule.mul_induction_on (C := fun x => f x ∈ scalarSpan F f U * scalarSpan F f V)
      hx ?_ ?_
    · intro a ha b hb
      rw [map_mul]
      exact Submodule.mul_mem_mul (scalarSpan_mem _ _ ha) (scalarSpan_mem _ _ hb)
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
  · rw [scalarSpan,scalarSpan,Submodule.span_mul_span,Submodule.span_le]
    rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    change f x * f y ∈ scalarSpan F f (U*V)
    rw [← map_mul]
    exact scalarSpan_mem _ _ (Submodule.mul_mem_mul hx hy)

theorem scalarSpan_one : scalarSpan F f (1 : Submodule K L) = 1 := by
  apply le_antisymm
  · apply (scalarSpan_le _ _).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Submodule.mem_one.mp hx
    rw [f.commutes,IsScalarTower.algebraMap_apply K F D]
    exact Submodule.algebraMap_mem _
  · apply Submodule.one_le.mpr
    rw [← map_one f]
    exact scalarSpan_mem _ _ (Submodule.one_le.mp le_rfl)

theorem scalarSpan_pow (U : Submodule K L) (n : ℕ) :
    scalarSpan F f (U^n) = (scalarSpan F f U)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,scalarSpan_one]
  | succ n ih => rw [pow_succ,pow_succ,scalarSpan_mul,ih]

theorem scalarSpan_biSpace (U V : Submodule K L) (k : Grid) :
    scalarSpan F f (biSpace U V k) = biSpace (scalarSpan F f U) (scalarSpan F f V) k := by
  rw [biSpace,scalarSpan_mul,scalarSpan_pow,scalarSpan_pow]
  rfl

theorem scalarSpan_span (s : Set L) :
    scalarSpan F f (Submodule.span K s) = Submodule.span F (f '' s) := by
  apply le_antisymm
  · apply (scalarSpan_le _ _).mpr
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x h => exact Submodule.subset_span ⟨x,h,rfl⟩
    | zero => rw [map_zero];exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ => rw [map_add];exact Submodule.add_mem _ h₁ h₂
    | smul c _ _ h =>
      rw [map_smul,← IsScalarTower.algebraMap_smul F c]
      exact Submodule.smul_mem _ _ h
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

theorem scalarSpan_fg {U : Submodule K L} (hu : U.FG) : (scalarSpan F f U).FG := by
  obtain ⟨s,rfl⟩ := hu
  rw [scalarSpan_span]
  exact Submodule.fg_span ((s.finite_toSet).image _)


omit [Algebra K F] [IsScalarTower K F D] in
theorem scalarSpan_map [Algebra F L] (e : D →ₐ[F] L) (he : ∀ x, e (f x) = x)
    (U : Submodule K L) :
    (scalarSpan F f U).map e.toLinearMap =
      scalarSpan F (AlgHom.id K L) U := by
  rw [scalarSpan,Submodule.map_span,Set.image_image,scalarSpan]
  simp only [AlgHom.toLinearMap_apply,he,Set.image_id']
  exact congrArg (Submodule.span F) (Set.image_id (s := (U : Set L))).symm

end
end Bogomolov
