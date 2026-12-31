import Bogomolov.GeoTanPlane
import Mathlib.Topology.Algebra.Projectivization
import Mathlib.Topology.Algebra.MvPolynomial

/-! The ordinary complex topology of the embedded points. The given
choice of homogeneous representatives need not be continuous. -/
namespace Bogomolov
open Set Projectivization MvPolynomial
noncomputable section
variable {I A : Type*} {f : MvPolynomial I ℂ} {n : ℕ}

theorem geo_projective_nonzero (hf : f.IsHomogeneous n) {x : I → ℂ} (hx : x ≠ 0) :
    eval (Projectivization.mk ℂ x hx).rep f ≠ 0 ↔ eval x f ≠ 0 := by
  obtain ⟨a,ha⟩ := exists_smul_eq_mk_rep ℂ x hx
  rw [← ha,Units.smul_def,hf.eval_smul,mul_ne_zero_iff]
  exact and_iff_right (pow_ne_zero n a.ne_zero)

theorem geo_projective_open (hf : f.IsHomogeneous n) :
    IsOpen {p : Projectivization ℂ (I → ℂ) | eval p.rep f ≠ 0} := by
  rw [← isQuotientMap_mk'.isCoinducing.isOpen_preimage]
  have he : (mk' ℂ) ⁻¹' {p : Projectivization ℂ (I → ℂ) | eval p.rep f ≠ 0} =
      {p : {x : I → ℂ // x ≠ 0} | eval p.val f ≠ 0} :=
    Set.ext fun p => geo_projective_nonzero hf p.prop
  rw [he]
  exact isOpen_ne_fun (f.continuous_eval.comp continuous_subtypeVal) continuous_const

variable [AddCommGroup A] {P : A → I → ℂ} (H : KummerPresentation P)

def geoClass (x : A) := Projectivization.mk ℂ (P x) (H.nonzero x)

@[instance_reducible] def geoTopology : TopologicalSpace A :=
  TopologicalSpace.induced (geoClass H) inferInstance

theorem geoClass_injective (D : PolarizedModel P) :
    Function.Injective (geoClass D.toKummerPresentation) := by
  intro x y h
  obtain ⟨a,ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp h
  exact D.separates _ _ _ a.ne_zero ha.symm

theorem geo_basic_open (hf : f.IsHomogeneous n) :
    @IsOpen A (geoTopology H) {x | eval (P x) f ≠ 0} := by
  let _ := geoTopology H
  have he : {x | eval (P x) f ≠ 0} =
      geoClass H ⁻¹' {p | eval p.rep f ≠ 0} :=
    Set.ext fun x => (geo_projective_nonzero hf (H.nonzero x)).symm
  rw [he]
  exact (geo_projective_open hf).preimage (show Continuous (geoClass H) from continuous_induced_dom)

theorem geo_open {U : Set A} (hu : @IsOpen A (zariski P) U) :
    @IsOpen A (geoTopology H) U := by
  let _ := geoTopology H
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨_,f,hf,hne,h⟩ := hu _ hx
  exact ⟨_,fun _ ha => h _ ha,geo_basic_open H hf,hne⟩

theorem geo_closed {S : Set A} (hs : @IsClosed A (zariski P) S) :
    @IsClosed A (geoTopology H) S := by
  let _ := geoTopology H
  exact isOpen_compl_iff.mp (geo_open H hs.isOpen_compl)

end
end Bogomolov
