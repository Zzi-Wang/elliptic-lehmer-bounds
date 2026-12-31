import Bogomolov.ArchPeriods
import Bogomolov.ModelField

/-! Finite generation of the endomorphism ring as an abelian group,
obtained by restriction to the period lattice. -/
namespace Bogomolov
open Module Set
noncomputable section
variable {R E ι : Type*} [Ring R] [AddCommGroup E] [Module ℝ E] [Fintype ι]

theorem finite_of_lattice_action (ρ : R →+* Module.End ℝ E) (hρ : Function.Injective ρ)
    (b : Basis ι ℝ E) (h : ∀ u i, ρ u (b i) ∈ Submodule.span ℤ (range b)) :
    Module.Finite ℤ R := by
  let M := Submodule.span ℤ (range b)
  have : Module.Finite ℤ M := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range b))
  let g : R →+ (ι → M) :=
    { toFun := fun u i => ⟨ρ u (b i),h u i⟩
      map_zero' := funext fun i => Subtype.ext (by simp)
      map_add' := fun u v => funext fun i => Subtype.ext (by simp) }
  apply Module.Finite.of_injective g.toIntLinearMap
  intro x y hxy
  apply hρ
  apply b.ext
  intro i
  exact congrArg Subtype.val (congrFun (show g x = g y from hxy) i)

variable {A I F : Type*} [AddCommGroup A] [Fintype I] [DecidableEq I]
    [Field F] [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {P : A → I → F} (H : PolarizedModel P)

theorem GeoExtension.realEnd_injective {Y : Type*} {l : Ultrafilter Y} {σ : F →+* ℂ}
    (B : GeoExtension σ l) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : geoLie (B.polarized H).toKummerPresentation ≃ₗ[ℝ] V) :
    Function.Injective (B.realEnd H e) := by
  intro x y he
  apply B.archEnd_injective H
  apply LinearMap.ext
  intro z
  have hf := LinearMap.congr_fun he (e z)
  rw [B.realEnd_apply,B.realEnd_apply,e.symm_apply_apply] at hf
  exact e.injective hf

theorem GeoExtension.finite_end {Y : Type*} {l : Ultrafilter Y} {σ : F →+* ℂ}
    (B : GeoExtension σ l) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (e : geoLie (B.polarized H).toKummerPresentation ≃ₗ[ℝ] V) :
    Module.Finite ℤ (geoEndRing H) := by
  obtain ⟨b,hb⟩ := geoPeriods_basis (B.polarized H) e
  apply finite_of_lattice_action _ (B.realEnd_injective H e) b
  intro u i
  have hi : b i ∈ geoPeriods (B.polarized H) e := by
    rw [hb]
    exact Submodule.subset_span (Set.mem_range_self i)
  have hp := geoConj_analytic_periods (B.polarized H) e
    (B.endomorphism H.toKummerPresentation (geoAlgEnd H u)) hi
  rw [hb] at hp
  exact hp

theorem endRing_finite : Module.Finite ℤ (geoEndRing H) := by
  let B := geoExtension (IsAlgClosed.lift : F →ₐ[ℚ] ℂ).toRingHom
  exact B.finite_end H (LinearEquiv.refl ℝ (geoLie (B.polarized H).toKummerPresentation))

theorem endRing_generators :
    ∃ s : Finset (geoEndRing H), Submodule.span ℤ (s : Set (geoEndRing H)) = ⊤ := by
  have := endRing_finite H
  exact (Module.Finite.fg_top (R := ℤ) (M := geoEndRing H))

end
end Bogomolov

