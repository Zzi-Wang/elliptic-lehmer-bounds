import Bogomolov.MetricEndRational
import Bogomolov.ArithRegularSeries

/-! Homogeneous fractions of degree zero in a graded linear series.
For finitely many such fractions we obtain simultaneous numerators
and a denominator in a single homogeneous component. -/

open Set Filter Module
namespace Bogomolov
noncomputable section

variable {R F G I : Type*} [CommRing R] [Field F] [Field G] [Algebra F R]
    (V : Submodule F R) (φ : R →+* G)

def MetricFraction (x : G) : Prop :=
  ∃ (d : ℕ) (a b : R), a ∈ V^d ∧ b ∈ V^d ∧ φ b ≠ 0 ∧ φ a = x * φ b

theorem metricFraction_zero : MetricFraction V φ 0 :=
  ⟨0,0,1,Submodule.zero_mem _,by rw [pow_zero]; exact Submodule.one_le.mp le_rfl,
    by rw [map_one]; exact one_ne_zero,by rw [map_zero,zero_mul]⟩

variable {V φ} {x y : G}

theorem MetricFraction.add (hx : MetricFraction V φ x) (hy : MetricFraction V φ y) :
    MetricFraction V φ (x + y) := by
  obtain ⟨n,a,b,ha,hb,hb',hx⟩ := hx
  obtain ⟨m,c,d,hc,hd,hd',hy⟩ := hy
  refine ⟨n+m,a*d+b*c,b*d,?_,?_,by rw [map_mul]; exact mul_ne_zero hb' hd',?_⟩
  · rw [pow_add]
    exact Submodule.add_mem _ (Submodule.mul_mem_mul ha hd) (Submodule.mul_mem_mul hb hc)
  · rw [pow_add]
    exact Submodule.mul_mem_mul hb hd
  · rw [map_add,map_mul,map_mul,map_mul,hx,hy]
    ring

theorem MetricFraction.inv (hx : MetricFraction V φ x) : MetricFraction V φ x⁻¹ := by
  by_cases h : x = 0
  · rw [h,inv_zero]
    exact metricFraction_zero V φ
  obtain ⟨n,a,b,ha,hb,hb',hx⟩ := hx
  exact ⟨n,b,a,hb,ha,hx.trans_ne (mul_ne_zero h hb'),by rw [hx,inv_mul_cancel_left₀ h]⟩

theorem MetricFraction.mul (hx : MetricFraction V φ x) (hy : MetricFraction V φ y) :
    MetricFraction V φ (x * y) := by
  obtain ⟨n,a,b,ha,hb,hb',hx⟩ := hx
  obtain ⟨m,c,d,hc,hd,hd',hy⟩ := hy
  refine ⟨n+m,a*c,b*d,?_,?_,by rw [map_mul]; exact mul_ne_zero hb' hd',?_⟩
  · rw [pow_add]
    exact Submodule.mul_mem_mul ha hc
  · rw [pow_add]
    exact Submodule.mul_mem_mul hb hd
  · rw [map_mul,map_mul,hx,hy,mul_mul_mul_comm]

theorem metricFraction_adjoin [Algebra F G] (hφ : ∀ a, φ (algebraMap F R a) = algebraMap F G a)
    {z : I → G} (hz : ∀ i, MetricFraction V φ (z i))
    (hx : x ∈ IntermediateField.adjoin F (range z)) : MetricFraction V φ x := by
  induction hx using IntermediateField.adjoin_induction with
  | mem a ha => obtain ⟨i,rfl⟩ := ha; exact hz i
  | algebraMap a =>
    exact ⟨0,algebraMap F R a,1,by rw [pow_zero]; exact Submodule.algebraMap_mem _,
      by rw [pow_zero]; exact Submodule.one_le.mp le_rfl,
      by rw [map_one]; exact one_ne_zero,by rw [map_one,mul_one,hφ]⟩
  | add _ _ _ _ ha hb => exact ha.add hb
  | inv _ _ ha => exact ha.inv
  | mul _ _ _ _ ha hb => exact ha.mul hb

theorem metricFraction_common {z : I → G} (hz : ∀ i, MetricFraction V φ (z i)) (s : Finset I) :
    ∃ (d : ℕ) (b : R), b ∈ V^d ∧ φ b ≠ 0 ∧
      ∀ i ∈ s, ∃ a ∈ V^d, φ a = z i * φ b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0,1,by rw [pow_zero]; exact Submodule.one_le.mp le_rfl,by rw [map_one]; exact one_ne_zero,
      fun i hi => (Finset.notMem_empty i hi).elim⟩
  | @insert j s _ ih =>
    obtain ⟨n,b,hb,hb',hs⟩ := ih
    obtain ⟨m,c,d,hc,hd,hd',he⟩ := hz j
    refine ⟨n+m,b*d,by rw [pow_add]; exact Submodule.mul_mem_mul hb hd,
      by rw [map_mul]; exact mul_ne_zero hb' hd',fun i hi => ?_⟩
    rw [pow_add,map_mul]
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact ⟨b*c,Submodule.mul_mem_mul hb hc,by rw [map_mul,he,mul_left_comm]⟩
    · obtain ⟨a,ha,he'⟩ := hs i hi
      exact ⟨a*d,Submodule.mul_mem_mul ha hd,by rw [map_mul,he',mul_assoc]⟩

end
end Bogomolov
