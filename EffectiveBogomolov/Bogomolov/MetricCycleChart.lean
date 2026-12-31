import Bogomolov.MetricLocalCompression

/-! Borel pieces in the standard product coordinates of the incidence
integral. Each parametrization is injective in the group and points in
distinct pieces remain distinct after passing to the quotient. -/

open Set MeasureTheory Module MvPolynomial
open scoped ComplexInnerProductSpace ENNReal
namespace Bogomolov
noncomputable section

variable {I J A : Type*} [Fintype I] [DecidableEq I] [AddCommGroup A]
    {P : A → I → ℂ} {m d g : ℕ} {H : PolarizedModel P}
    {e : polarizationSpace H ≃ₗ[ℂ] GeoParam g} {S T : Set A}
    (K : GeoDissection H (e.restrictScalars ℝ) S
      (geoCell H (e.restrictScalars ℝ) ∩ geoPeriodicLift H (e.restrictScalars ℝ) T))

def metricPiece (n : ℕ) := metricParamLift (dimension P S) ⁻¹' K.piece n

def metricCyclePoint (n : ℕ) (z : Fin (dimension P S) → ℂ) :=
  geoUniform H (e.restrictScalars ℝ)
    ((K.chart n).param (metricParamLift (dimension P S) z))

theorem metricPiece_measurable (n : ℕ) : MeasurableSet (metricPiece K n) :=
  (K.measurable n).preimage (metricParamLift _).continuous.measurable

theorem metricPiece_image (n : ℕ) :
    metricPiece K n = metricEuclideanProjection (Fin (dimension P S)) '' K.piece n := by
  ext z
  exact ⟨fun hz => ⟨_,hz,rfl⟩,by rintro ⟨_,hx,rfl⟩; exact hx⟩

theorem metricCyclePoint_mem (n : ℕ) {z} (hz : z ∈ metricPiece K n) :
    metricCyclePoint K n z ∈ T := (K.mapsTo n hz).2

theorem metricCyclePoint_unique {i j : ℕ} {x y}
    (hx : x ∈ metricPiece K i) (hy : y ∈ metricPiece K j)
    (h : metricCyclePoint K i x = metricCyclePoint K j y) :
    i = j ∧ x = y := by
  have hT := metricCyclePoint_mem K j hy
  let L := metricParamLift (dimension P S)
  have he := (K.period_unique hT).unique (y₁ := (i,L x)) (y₂ := (j,L y))
    ⟨hx,h⟩ ⟨hy,rfl⟩
  exact ⟨congrArg Prod.fst he,L.injective (congrArg Prod.snd he)⟩

theorem metricCyclePoint_injective (n : ℕ) : InjOn (metricCyclePoint K n) (metricPiece K n) :=
  fun _ hx _ hy h => (metricCyclePoint_unique K hx hy h).2

theorem metricCyclePoint_disjoint :
    Pairwise (Function.onFun Disjoint (fun k => metricCyclePoint K k '' metricPiece K k)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro a ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  exact hij (metricCyclePoint_unique K hx hy he.symm).1

theorem metricCyclePoint_cover : (⋃ n, metricCyclePoint K n '' metricPiece K n) = T := by
  apply Set.Subset.antisymm
  · refine iUnion_subset fun i => ?_
    rintro a ⟨x,hx,rfl⟩
    exact metricCyclePoint_mem K i hx
  · intro a ha
    obtain ⟨⟨n,z⟩,⟨hz,he⟩,_⟩ := K.period_unique ha
    exact mem_iUnion.mpr ⟨n,metricEuclideanProjection (Fin (dimension P S)) z,hz,he⟩

variable (p : J → MvPolynomial I ℂ) {N : ℕ} (o : Fin (N+1) ≃ J)
    (hp : ∀ j, (p j).IsHomogeneous d) (hu : ∀ x ∈ T, eval (P x) (p (o 0)) ≠ 0)

def metricCycleChart (n : ℕ) :=
  metricParamChart H p e ((_root_.finSuccEquiv N).symm.trans o) (K.chart n).param

include hu in
theorem metricCycleChart_coords (n : ℕ) (x) (hx : x ∈ metricPiece K n) :
    ∃ c : ℂ, c ≠ 0 ∧
      metricReindex (fun a => formsEval p (P a)) o (metricCyclePoint K n x) =
        c • Fin.cons 1 (metricCycleChart K p o n x) := by
  let y := metricCyclePoint K n x
  have hy := hu y (metricCyclePoint_mem K n hx)
  refine ⟨eval (P y) (p (o 0)),hy,?_⟩
  let r := (_root_.finSuccEquiv N).symm.trans o
  have hr₀ : r none = o 0 := by simp [r]
  have hr₁ (k : Fin N) : r (some k) = o k.succ := by simp [r]
  funext j
  cases j using Fin.cases with
  | zero => simp [y,metricReindex,formsEval]
  | succ i =>
    change eval (P y) (p (o i.succ)) = eval (P y) (p (o 0)) *
      Fin.cons (α := fun _ : Fin (N+1) => ℂ) (1:ℂ) (metricCycleChart K p o n x) i.succ
    rw [Fin.cons_succ]
    change _ = _ * (eval (P y) (p (r (some i))) / eval (P y) (p (r none)))
    rw [hr₀,hr₁,mul_div_cancel₀ _ hy]

include hp hu in
theorem metricCycleChart_smooth (n : ℕ) (x) (hx : x ∈ metricPiece K n) :
    ContDiffAt ℂ 1 (metricCycleChart K p o n) x := by
  let r := (_root_.finSuccEquiv N).symm.trans o
  have hr₀ : r none = o 0 := by simp [r]
  exact (metricParamChart_analytic H p e r (K.chart n).param hp
    (z := x) (by rw [hr₀]; exact hu _ (metricCyclePoint_mem K n hx))
    ((K.chart n).holomorphic (K.withinChart n hx))).contDiffAt

omit [DecidableEq I] in
theorem metricCycleChart_open [Fintype J] (D : PolarizedModel P) (hs : IntegralProper P S)
    (p : J → MvPolynomial I ℂ)
    (hp : ∀ j, (p j).IsHomogeneous d) (hn : ∀ a, formsEval p (P a) ≠ 0) :
    ∃ (N : ℕ) (o : Fin (N+1) ≃ J) (T : Set A), T ⊆ geoRegular P S ∧
      @IsClosed _ (zariski P) (S \ T) ∧ T.Nonempty ∧ ∀ x ∈ T, eval (P x) (p (o 0)) ≠ 0 := by
  let _ := zariski P
  obtain ⟨x,hx,hx'⟩ := Set.exists_of_ssubset (geoBad_strict D.closed D.nonzero hs.closed hs.integral)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (hn x)
  obtain ⟨N,o,ho⟩ := metric_coordinate_order j
  let U := (geoBad P S)ᶜ ∩ {a | eval (P a) (p j) ≠ 0}
  have hu : IsOpen U := (geoBad_closed P S).isOpen_compl.inter (basic_open P (hp j))
  refine ⟨N,o,S ∩ U,fun a ha => geoRegularOpen_subset P S ⟨ha.1,ha.2.1⟩,
    ?_,⟨x,hx,hx',hj⟩,fun a ha => ?_⟩
  · rw [show S \ (S ∩ U) = S \ U by ext; simp]
    exact hs.closed.sdiff hu
  · rw [ho]
    exact ha.2.2

end
end Bogomolov
