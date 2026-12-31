import Bogomolov.ProjTopology

/-! Closed points of ordinary projective space over an algebraically closed
field. Coordinates are obtained from the homogeneous prime via the
Nullstellensatz. No hypothesis on a parametrization of the closed points
of projective space is used. -/
namespace Bogomolov
open MvPolynomial Set TopologicalSpace
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {I F : Type*} [Field F] {x : PolyProj I F} {v : I → F}

theorem Reads.proPoint_eq (h : Reads x v) (hv : v ≠ 0) : proPoint v hv = x := by
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.ext
  ext f
  rw [mem_iff_homogeneousComponent_mem (proPoint v hv).asHomogeneousIdeal.is_homogeneous',
    mem_iff_homogeneousComponent_mem x.asHomogeneousIdeal.is_homogeneous']
  exact forall_congr' fun n => (proPoint_reads v hv _ (homogeneousComponent_isHomogeneous ..)).trans
    (h _ (homogeneousComponent_isHomogeneous ..)).symm

theorem Reads.smul {c : F} (hc : c ≠ 0) (h : Reads x v) : Reads x (c • v) := by
  intro d f hf
  rw [h _ hf,hf.eval_smul,mul_eq_zero,or_iff_right (pow_ne_zero _ hc)]

theorem Reads.eq_of_smul {y : PolyProj I F} {w : I → F}
    (h : Reads x v) (h' : Reads y w) (hv : v ≠ 0)
    {c : F} (hc : c ≠ 0) (hw : v = c • w) : x = y := by
  subst v
  exact (Reads.proPoint_eq h hv).symm.trans (Reads.proPoint_eq (Reads.smul hc h') hv)

variable [Finite I] [IsAlgClosed F]

theorem exists_cone_point (x : PolyProj I F) :
    ∃ v : I → F, v ≠ 0 ∧ v ∈ zeroLocus F x.asHomogeneousIdeal.toIdeal := by
  by_contra! h
  apply x.not_irrelevant_le
  change (HomogeneousIdeal.irrelevant (homogeneousSubmodule I F)).toIdeal ≤
    x.asHomogeneousIdeal.toIdeal
  rw [HomogeneousIdeal.irrelevant_eq_span,Ideal.span_le,← x.isPrime.radical,
    ← vanishingIdeal_zeroLocus_eq_radical (K := F)]
  apply iUnion_subset
  intro i
  apply iUnion_subset
  intro hi f hf
  have hh : f.IsHomogeneous i := (mem_homogeneousSubmodule _ _).mp hf
  apply mem_vanishingIdeal_iff.mpr
  intro v hv
  have hz : v = 0 := by_contra fun hne => h v hne hv
  have he := hh.eval_smul (0 : F) v
  rw [zero_smul,zero_pow hi.ne',zero_mul] at he
  rw [hz,aeval_eq_eval,he]

theorem exists_reads_closed (x : PolyProj I F) (hx : IsClosed ({x} : Set (PolyProj I F))) :
    ∃ v : I → F, v ≠ 0 ∧ Reads x v := by
  obtain ⟨v,hv,hz⟩ := exists_cone_point x
  have h : x ≤ proPoint v hv := by
    intro f hf
    apply (mem_iff_homogeneousComponent_mem (proPoint v hv).asHomogeneousIdeal.is_homogeneous'
      f).mpr
    intro n
    apply (proPoint_reads v hv _ (homogeneousComponent_isHomogeneous ..)).mpr
    rw [← aeval_eq_eval]
    exact mem_zeroLocus_iff.mp hz _
      (homogeneousComponent_mem_of_mem x.asHomogeneousIdeal.is_homogeneous' hf n)
  rw [ProjectiveSpectrum.le_iff_mem_closure,hx.closure_eq,mem_singleton_iff] at h
  exact ⟨v,hv,h ▸ proPoint_reads v hv⟩

end
end Bogomolov

