import Bogomolov.PrimeLocus
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
import Mathlib.Topology.JacobsonSpace

/-! Passage from a closed embedding in Proj to point coordinates. -/
namespace Bogomolov
open MvPolynomial Set TopologicalSpace
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

variable {A I F : Type*} [Field F]

abbrev PolyProj (I F : Type*) [Field F] :=
  ProjectiveSpectrum (homogeneousSubmodule I F)

def Reads (x : PolyProj I F) (v : I → F) : Prop :=
  ∀ {d : ℕ} (f : MvPolynomial I F), f.IsHomogeneous d →
    (f ∈ x.asHomogeneousIdeal ↔ eval v f = 0)

def proPoint (v : I → F) (hv : v ≠ 0) : PolyProj I F where
  asHomogeneousIdeal :=
    ⟨locusIdeal (fun _ : Unit => v) {()},locus_homogeneous _ _⟩
  isPrime := locus_prime (P := fun _ : Unit => v)
    (@isIrreducible_singleton _ (zariski (fun _ : Unit => v)) ())
  not_irrelevant_le := by
    intro h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    have hX : X i ∈ locusIdeal (fun _ : Unit => v) {()} :=
      h (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos
        ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X F i)))
    have hx := locus_eval _ hX (Set.mem_singleton ())
    rw [eval_X] at hx
    exact hi hx

theorem proPoint_reads (v : I → F) (hv : v ≠ 0) : Reads (proPoint v hv) v :=
  fun _ hf => ⟨fun h => locus_eval (fun _ : Unit => v)
    (S := {()}) h (Set.mem_singleton ()),fun h =>
      Ideal.subset_span ⟨⟨_,hf⟩,fun _ => h⟩⟩

theorem Reads.smul_of_le {x y : PolyProj I F} {v w : I → F} (hx : Reads x v)
    (hy : Reads y w) (hv : v ≠ 0) (hw : w ≠ 0) (hxy : x ≤ y) :
    ∃ c : F, c ≠ 0 ∧ v = c • w := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  have h (j : I) : v j * w i = v i * w j := by
    have hf := (isHomogeneous_C_mul_X (v j) i).sub (isHomogeneous_C_mul_X (v i) j)
    have hp := (hy _ hf).mp (hxy ((hx _ hf).mpr (by simp [mul_comm])))
    simpa [sub_eq_zero] using hp
  have he : v = (v i / w i) • w := by
    funext j
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hi,h]
  exact ⟨_,fun hc => hv (he.trans (by rw [hc,zero_smul])),he⟩

variable {P : A → I → F} {e : A → PolyProj I F}

theorem proj_topology (he : ∀ x, Reads (e x) (P x)) :
    zariski P = TopologicalSpace.induced e inferInstance := by
  apply TopologicalSpace.ext
  funext U
  apply propext
  constructor
  · intro hu
    let _ := TopologicalSpace.induced e inferInstance
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨n,f,hf,hn,h⟩ := hu x hx
    have hb : {y | eval (P y) f ≠ 0} = e ⁻¹' (ProjectiveSpectrum.basicOpen (homogeneousSubmodule I F) f :
        Set (PolyProj I F)) := by
      ext y
      exact not_congr (he y _ hf).symm
    refine ⟨{y | eval (P y) f ≠ 0}, fun y hy => h y hy, ?_, hn⟩
    rw [hb]
    exact isOpen_induced_iff.mpr
      ⟨_,(ProjectiveSpectrum.basicOpen (homogeneousSubmodule I F) f).isOpen,rfl⟩
  · intro hu
    obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hu
    intro x hx
    obtain ⟨_,⟨f,rfl⟩,hf,hs⟩ :=
      (ProjectiveSpectrum.isTopologicalBasis_basic_opens _).mem_nhds_iff.mp
        (hV.mem_nhds (show e x ∈ V from hx))
    have hn : f ∉ (e x).asHomogeneousIdeal.toIdeal := hf
    rw [mem_iff_homogeneousComponent_mem (e x).asHomogeneousIdeal.is_homogeneous'] at hn
    obtain ⟨n,hn⟩ := not_forall.mp hn
    have hh : (homogeneousComponent n f).IsHomogeneous n := homogeneousComponent_isHomogeneous ..
    refine ⟨n,_,hh,fun h => hn ((he _ _ hh).mpr h), fun y hy => hs ?_⟩
    intro h
    exact hy ((he y _ hh).mp (homogeneousComponent_mem_of_mem
      (e y).asHomogeneousIdeal.is_homogeneous' h n))

theorem proPoint_mem (he : ∀ x, Reads (e x) (P x)) (z : I → F) (hz : z ≠ 0)
    (hf : ∀ f ∈ equations P, eval z f = 0) : proPoint z hz ∈ closure (range e) := by
  rw [← ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    ProjectiveSpectrum.mem_zeroLocus]
  intro f h
  apply (mem_iff_homogeneousComponent_mem (proPoint z hz).asHomogeneousIdeal.is_homogeneous'
    f).mpr
  intro n
  have hh : (homogeneousComponent n f).IsHomogeneous n := homogeneousComponent_isHomogeneous ..
  refine (proPoint_reads z hz _ hh).mpr (hf _ ⟨⟨_,hh⟩,fun x => ?_⟩)
  apply (he x _ hh).mp
  exact homogeneousComponent_mem_of_mem (e x).asHomogeneousIdeal.is_homogeneous'
    ((ProjectiveSpectrum.mem_vanishingIdeal _ _).mp h _ (mem_range_self x)) n

theorem projectivelyClosed_of_embedding {B : Type*} [TopologicalSpace B] [JacobsonSpace B]
    (p : A → B) (hp : range p = closedPoints B)
    {j : B → PolyProj I F} (hj : Topology.IsClosedEmbedding j)
    (he : ∀ x, Reads (j (p x)) (P x)) (hn : ∀ x, P x ≠ 0) : projectivelyClosed P := by
  intro z hz hf
  have hm := proPoint_mem (e := j ∘ p) he z hz hf
  have hu : proPoint z hz ∈ range j :=
    closure_minimal (range_comp_subset_range _ _) hj.isClosed_range hm
  obtain ⟨y,hy⟩ := hu
  obtain ⟨b,hb,hb'⟩ := nonempty_inter_closedPoints
    (Set.nonempty_of_mem (subset_closure (mem_singleton y))) isClosed_closure.isLocallyClosed
  rw [← hp] at hb'
  obtain ⟨x,rfl⟩ := hb'
  refine ⟨x,Reads.smul_of_le (proPoint_reads z hz) (he x) hz (hn x) ?_⟩
  rw [ProjectiveSpectrum.le_iff_mem_closure,← hy]
  have hm' := image_closure_subset_closure_image hj.continuous
    (show j (p x) ∈ j '' closure {y} from mem_image_of_mem j hb)
  rwa [image_singleton] at hm'

end
end Bogomolov

