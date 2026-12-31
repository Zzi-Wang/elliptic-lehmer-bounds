import Bogomolov.Waves
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Uniform real Fourier approximation on a torus. A basis for the period
lattice may have no relation to the orthonormal coordinates of the heat flow. -/
namespace Bogomolov
open Module Set Real
open scoped RealInnerProductSpace
noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] {Γ : AddSubgroup E}

theorem descend_periodic {f : E → ℝ} (hf : Continuous f)
    (hp : ∀ y ∈ Γ, ∀ x, f (y+x) = f x) :
    ∃ g : C(E ⧸ Γ, ℝ), ∀ x : E, g x = f x := by
  have hrel : ∀ x y, (QuotientAddGroup.leftRel Γ) x y → f x = f y := by
    intro x y h
    have h' := hp _ (QuotientAddGroup.leftRel_apply.mp h) x
    rw [show -x+y+x = y by abel] at h'
    exact h'.symm
  let g : E ⧸ Γ → ℝ := Quotient.lift f hrel
  exact ⟨⟨g,(QuotientAddGroup.isQuotientMap_mk Γ).continuous_iff.mpr hf⟩,fun _ => rfl⟩

variable [InnerProductSpace ℝ E]

def waveAlgebra (Γ : AddSubgroup E) : Subalgebra ℝ C(E ⧸ Γ, ℝ) where
  carrier := {g | Trig Γ (fun x : E => g x)}
  mul_mem' hf hg := Trig.mul hf hg
  add_mem' hf hg := Trig.add hf hg
  one_mem' := Trig.const Γ 1
  zero_mem' := Trig.const Γ 0
  algebraMap_mem' c := Trig.const Γ c

variable [FiniteDimensional ℝ E] (B : Basis ι ℝ E)

def angular (i : ι) : E :=
  (InnerProductSpace.toDual ℝ E).symm
    ((2*π : ℝ) • LinearMap.toContinuousLinearMap (B.coord i))

theorem angular_eval (i : ι) (x : E) : ⟪angular B i,x⟫ = (2*π) * B.repr x i := by
  rw [angular,InnerProductSpace.toDual_symm_apply]
  rfl

theorem angular_frequency (hΓ : Γ = (Submodule.span ℤ (range B)).toAddSubgroup)
    (i : ι) : Frequency Γ (angular B i) := by
  intro x hx
  rw [hΓ,Submodule.mem_toAddSubgroup,B.mem_span_iff_repr_mem ℤ] at hx
  obtain ⟨n,hn⟩ := hx i
  exact ⟨n,by rw [angular_eval,← hn,algebraMap_int_eq,mul_comm];rfl⟩

theorem wave_separates (hΓ : Γ = (Submodule.span ℤ (range B)).toAddSubgroup) :
    (waveAlgebra Γ).SeparatesPoints := by
  intro x y hxy
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective y
  have h : x-y ∉ Submodule.span ℤ (range B) := by
    rw [← Submodule.mem_toAddSubgroup,← hΓ,← QuotientAddGroup.eq_iff_sub_mem]
    exact hxy
  rw [B.mem_span_iff_repr_mem ℤ] at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  let k := angular B i
  have hv := Trig.mode (angular_frequency B hΓ i) (-⟪k,y⟫)
  obtain ⟨g,hg⟩ := descend_periodic (Γ := Γ) hv.smooth.continuous
    (fun _ ha => hv.periodic ha)
  have hmem : g ∈ waveAlgebra Γ := by
    change Trig Γ (fun z : E => g z)
    simp_rw [hg]
    exact hv
  refine ⟨_,⟨g,hmem,rfl⟩,?_⟩
  change g x ≠ g y
  rw [hg,hg]
  change cos (⟪k,x⟫ + -⟪k,y⟫) ≠ cos (⟪k,y⟫ + -⟪k,y⟫)
  rw [add_neg_cancel,cos_zero,← sub_eq_add_neg,← inner_sub_right,ne_eq,Real.cos_eq_one_iff]
  rintro ⟨n,hn⟩
  have he : ⟪k,x-y⟫ = (2*π) * B.repr (x-y) i := angular_eval B i _
  rw [he,mul_comm] at hn
  refine hi ⟨n,?_⟩
  rw [algebraMap_int_eq]
  exact mul_left_cancel₀ (by positivity : 2*π ≠ 0) hn

variable [Fintype ι]

theorem torus_compact (hΓ : Γ = (Submodule.span ℤ (range B)).toAddSubgroup) :
    CompactSpace (E ⧸ Γ) := by
  let p : E → E ⧸ Γ := QuotientAddGroup.mk
  have h : p '' closure (ZSpan.fundamentalDomain B) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨ZSpan.fract B x,subset_closure (ZSpan.fract_mem_fundamentalDomain B x),?_⟩
    apply Eq.symm
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    rw [ZSpan.fract_apply,sub_sub_cancel,hΓ,Submodule.mem_toAddSubgroup]
    exact (ZSpan.floor B x).prop
  exact isCompact_univ_iff.mp (h ▸ (ZSpan.fundamentalDomain_isBounded B).isCompact_closure.image
    (show Continuous p from QuotientAddGroup.continuous_mk))

theorem periodic_approx (hΓ : Γ = (Submodule.span ℤ (range B)).toAddSubgroup)
    {f : E → ℝ} (hf : Continuous f) (hp : ∀ y ∈ Γ, ∀ x, f (y+x) = f x)
    {ε : ℝ} (he : 0 < ε) :
    ∃ g : E → ℝ, Trig Γ g ∧ ∀ x, |g x - f x| < ε := by
  have := torus_compact B hΓ
  obtain ⟨f',hf'⟩ := descend_periodic hf hp
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (waveAlgebra Γ) (wave_separates B hΓ) f' f'.continuous ε he
  refine ⟨fun x : E => g.val x,g.prop,fun x => ?_⟩
  rw [← hf',← Real.norm_eq_abs]
  exact hg x

end
end Bogomolov
