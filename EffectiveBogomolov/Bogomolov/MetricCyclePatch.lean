import Bogomolov.MetricCycleArea

/-! Incidence data for a closed integral proper subvariety. The degree
of the chosen embedding and its area are controlled by the same power
of the total degree of the translated system. -/

open Set Filter Topology MeasureTheory Module MvPolynomial
open scoped ComplexInnerProductSpace ENNReal
namespace Bogomolov
noncomputable section

structure MetricCyclePatch {A I : Type*} (P : A → I → ℂ) (S : Set A) (mass ε : ℝ) where
  N : ℕ
  q : ℕ
  R : A → Fin (N+1) → ℂ
  s : ℕ → Set (Fin (dimension P S) → ℂ)
  u : ℕ → (Fin (dimension P S) → ℂ) → A
  φ : ℕ → (Fin (dimension P S) → ℂ) → Fin N → ℂ
  T : Set A
  positive : 0 < q
  closed : projectivelyClosed R
  nonzero : ∀ x, R x ≠ 0
  separates : ∀ x y c, c ≠ (0:ℂ) → R x = c • R y → x = y
  topology : zariski R = zariski P
  dim : dimension R S = dimension P S
  degree : projectiveDegree R S = (q:ℤ)^dimension P S * projectiveDegree P S
  measurable : ∀ k, MeasurableSet (s k)
  smooth : ∀ k x, x ∈ s k → ContDiffAt ℂ 1 (φ k) x
  injective : ∀ k, InjOn (u k) (s k)
  disjoint : Pairwise (Function.onFun Disjoint (fun k => u k '' s k))
  coordinates : ∀ k x, x ∈ s k → ∃ c : ℂ, c ≠ 0 ∧ R (u k x) = c • Fin.cons 1 (φ k x)
  exceptional : @IsClosed _ (zariski R) T
  strict : T ⊂ S
  cover : (⋃ k, u k '' s k) = S \ T
  area : (1 - ε) * (q:ℝ)^dimension P S * mass ≤ (fsArea φ s).toReal ∧
    (fsArea φ s).toReal ≤ (1 + ε) * (q:ℝ)^dimension P S * mass

variable {I A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {m g : ℕ} (H : PolarizedModel P) (Q : QuarticLift I ℂ m)
    (e : polarizationSpace H ≃ₗ[ℂ] GeoParam g) {S : Set A}

theorem metric_cycle_patch (hQ : Q.represents P)
    (he : ∀ u v, inner ℂ (e u) (e v) = metricHermitian H Q u v)
    (hs : IntegralProper P S) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    Nonempty (MetricCyclePatch P S (geoMass H (e.restrictScalars ℝ) S) ε) := by
  obtain ⟨n,hn,s,h⟩ := metricChartIneq_exists H Q e hQ he (dimension P S) hε
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let p := shiftSystem H s
  let q := shiftDegree (Fin n)
  have hp := shiftSystem_degree H s
  obtain ⟨N,o,T,hr,ht,hne,hu⟩ :=
    metricCycleChart_open H hs p hp (shiftSystem_ne H s)
  obtain ⟨K⟩ := geoCell_dissection H (e.restrictScalars ℝ) hs hr ht
  let R₀ := metricGraph P (shiftTensor H s)
  have hR : (fun a => formsEval p (P a)) = R₀ := funext (shiftSystem_value H s)
  obtain ⟨hc,hz,h₀,hsep,hd,hdeg⟩ := shiftSystem_geometric H s hs.closed hs.integral.1
  have heq : zariski (metricReindex R₀ o) = zariski P :=
    (metricReindex_topology R₀ o).trans hz
  have hT : T ⊆ S := fun _ ha => (hr ha).1
  have hstrict : S \ T ⊂ S := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨sdiff_subset,fun hs' => (hs' (hT hx)).2 hx⟩
  refine ⟨⟨N,q,metricReindex R₀ o,metricPiece K,metricCyclePoint K,metricCycleChart K p o,
    S \ T,by unfold q shiftDegree; positivity,
    metricReindex_closed R₀ o hc,metricReindex_nonzero R₀ o h₀,
    metricReindex_separates R₀ o hsep,heq,
    (metricReindex_dimension R₀ o S).trans hd,(metricReindex_degree R₀ o S).trans hdeg,
    metricPiece_measurable K,metricCycleChart_smooth K p o hp hu,
    metricCyclePoint_injective K,metricCyclePoint_disjoint K,?_,?_,hstrict,?_,
    metricCycleChart_area K hs hr ht hne p o hu hε hε' h⟩⟩
  · rw [← hR]
    exact metricCycleChart_coords K p o hu
  · rw [heq]
    exact ht
  · rw [metricCyclePoint_cover,sdiff_sdiff_cancel_left hT]

omit [Fintype I] [DecidableEq I] [AddCommGroup A] in
theorem MetricCyclePatch.compare {ε mass : ℝ}
    (D : MetricCyclePatch P S mass ε)
    (h : (fsArea D.φ D.s).toReal = (projectiveDegree D.R S:ℝ)) :
    (1 - ε) * mass ≤ (projectiveDegree P S:ℝ) ∧
    (projectiveDegree P S:ℝ) ≤ (1 + ε) * mass := by
  rw [D.degree,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at h
  have hu := D.area
  rw [h,mul_comm (1 - ε),mul_comm (1 + ε),mul_assoc,mul_assoc ((D.q:ℝ) ^ dimension P S)] at hu
  have hq := pow_pos (Nat.cast_pos.mpr D.positive : 0 < (D.q:ℝ)) (dimension P S)
  exact ⟨le_of_mul_le_mul_left hu.1 hq,le_of_mul_le_mul_left hu.2 hq⟩

theorem metric_cycle_limit {a b : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → (1 - ε) * a ≤ b ∧ b ≤ (1 + ε) * a) : a = b := by
  have he : ∀ᶠ x in 𝓝[>] (0:ℝ), (1 - x) * a ≤ b ∧ b ≤ (1 + x) * a := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with x hx hx'
    exact h x hx hx'
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h₁ : Tendsto (fun x => (1 - x)*a) (𝓝[>] (0:ℝ)) (𝓝 a) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub ht).mul_const a
  have h₂ : Tendsto (fun x => (1 + x)*a) (𝓝[>] (0:ℝ)) (𝓝 a) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add ht).mul_const a
  exact le_antisymm (le_of_tendsto h₁ (he.mono fun _ hx => hx.1))
    (ge_of_tendsto h₂ (he.mono fun _ hx => hx.2))

end
end Bogomolov
