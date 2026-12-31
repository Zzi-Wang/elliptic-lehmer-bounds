import Bogomolov.MetricExtGeometry

/-! Polarization of the change in a triple intersection. Integrating the
product of the two curvature pencils along the segment of metrics gives
coefficients 1, 1/2 and 1/3. The formulas below are explicitly symmetric
and use the actual vertical local integrals in all three cases. -/

open NumberField MeasureTheory Matrix Real
namespace Bogomolov
noncomputable section

variable {E X K ι κ : Type*} [Field K] [NumberField K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [Fintype ι] [Fintype κ]
    (M : InfinitePlace K → TorusSample E X ι κ)
    (J : InfinitePlace K → E ≃ₗᵢ[ℝ] E) (q : ι → ℝ) (D r : ℝ)

abbrev SquareTest := {F : InfinitePlace K → E → ℝ // ∀ v, Trig (M v).periods (F v)}

abbrev SquareSlot := MetricSlot ι ⊕ SquareTest M

abbrev SquareSpan := MetricSpan (MetricSlot ι) (SquareTest M)

def metricTestClass (F : InfinitePlace K → E → ℝ) : SquareSpan M := by
  classical
  exact if h : ∀ v, Trig (M v).periods (F v) then metricVert (⟨F,h⟩ : SquareTest M) else 0

theorem metricTestClass_of_trig {F : InfinitePlace K → E → ℝ}
    (h : ∀ v, Trig (M v).periods (F v)) :
    metricTestClass M F = metricVert (⟨F,h⟩ : SquareTest M) := by
  unfold metricTestClass
  rw [dite_eq_left h]

def testCurvature (f : SquareTest M) (v : InfinitePlace K) : SquareCurvature X κ :=
  (M v).verticalDdc ((M v).frameRotation (J v)) (f.val v) (f.val v)

variable [DecidableEq κ]

def firstVariation (f : SquareTest M) (a b : MetricSlot ι) :=
  archVertical M D r f.val (fun v => (M v).slotMatrix q a) (fun v => (M v).slotMatrix q b)

def secondVariation (f g : SquareTest M) (a : MetricSlot ι) :=
  (archVertical M D r f.val (testCurvature M J g) (fun v => (M v).slotMatrix q a) +
   archVertical M D r g.val (testCurvature M J f) (fun v => (M v).slotMatrix q a)) / 2

def thirdVariation (f g h : SquareTest M) :=
  (archVertical M D r f.val (testCurvature M J g) (testCurvature M J h) +
   archVertical M D r g.val (testCurvature M J h) (testCurvature M J f) +
   archVertical M D r h.val (testCurvature M J f) (testCurvature M J g)) / 3

theorem firstVariation_symm (f : SquareTest M) (a b : MetricSlot ι) :
    firstVariation M q D r f a b = firstVariation M q D r f b a :=
  archVertical_symm M D r _ _ _

theorem secondVariation_symm (f g : SquareTest M) (a : MetricSlot ι) :
    secondVariation M J q D r f g a = secondVariation M J q D r g f a := by
  unfold secondVariation
  rw [add_comm]

theorem thirdVariation_symm (f g h : SquareTest M) :
    thirdVariation M J D r f g h = thirdVariation M J D r g f h := by
  unfold thirdVariation
  rw [archVertical_symm M D r f.val,archVertical_symm M D r g.val,archVertical_symm M D r h.val]
  ring

theorem thirdVariation_swap (f g h : SquareTest M) :
    thirdVariation M J D r f g h = thirdVariation M J D r f h g := by
  unfold thirdVariation
  rw [archVertical_symm M D r f.val,archVertical_symm M D r g.val,archVertical_symm M D r h.val]
  ring

theorem firstVariation_diagonal (f : SquareTest M)
    (hn : (Fintype.card κ:ℝ) = 2*r) (hr : 0 < r) (j : ι) :
    firstVariation M q D r f .standard (.axis j) =
      D^2/(2*r) * ∑ v, archWeight v * diagonalIntegral (M v) (band q j) (f.val v) :=
  archVertical_diagonal M D r _ _ hn hr

theorem firstVariation_block (f : SquareTest M) (i j : ι) :
    firstVariation M q D r f (.off i) (.off j) =
      -(D^2/r^2) * ∑ v, archWeight v * blockIntegral (M v) (band q i) (band q j) (f.val v) :=
  archVertical_block M D r _ _ _

theorem secondVariation_energy (f : SquareTest M)
    (hp : ∀ v, (M v).complexPlanes (J v)) (j : ι) :
    -secondVariation M J q D r f f (.axis j) =
      D^2/(4*π*r^2) * ∑ v, archWeight v * verticalIntegral (M v) (band q j) (f.val v) := by
  unfold secondVariation
  rw [add_self_div_two]
  exact archVertical_ddc M J f.val hp f.property _ D r

def squareGeoValue : SquareSlot M → SquareSlot M → ℝ
  | .inl a, .inl b => squareGeometric M q D r a b
  | _, _ => 0

variable {L : Type*} [AddCommGroup L] [Module ℝ L]
    (H : TripleForm L) (l : MetricSlot ι → L)

def squareArithValue : SquareSlot M → SquareSlot M → SquareSlot M → ℝ
  | .inl a, .inl b, .inl c => H.ar (l a) (l b) (l c)
  | .inr f, .inl a, .inl b
  | .inl a, .inr f, .inl b
  | .inl a, .inl b, .inr f => firstVariation M q D r f a b
  | .inr f, .inr g, .inl a
  | .inr f, .inl a, .inr g
  | .inl a, .inr f, .inr g => secondVariation M J q D r f g a
  | .inr f, .inr g, .inr h => thirdVariation M J D r f g h

theorem squareArithValue_symm (x y z : SquareSlot M) :
    squareArithValue M J q D r H l x y z = squareArithValue M J q D r H l y x z := by
  cases x <;> cases y <;> cases z <;> simp only [squareArithValue]
  · exact H.sym _ _ _
  · exact firstVariation_symm _ _ _ _ _ _ _
  · exact secondVariation_symm _ _ _ _ _ _ _ _
  · exact thirdVariation_symm _ _ _ _ _ _ _

theorem squareArithValue_swap (x y z : SquareSlot M) :
    squareArithValue M J q D r H l x y z = squareArithValue M J q D r H l x z y := by
  cases x <;> cases y <;> cases z <;> simp only [squareArithValue]
  · exact H.swap _ _ _
  · exact secondVariation_symm _ _ _ _ _ _ _ _
  · exact firstVariation_symm _ _ _ _ _ _ _
  · exact thirdVariation_swap _ _ _ _ _ _ _

def squareMetricExtension : TripleForm (SquareSpan M) :=
  metricTripleExtension H l (squareGeoValue M q D r) (squareArithValue M J q D r H l)
    (fun _ _ _ => rfl) (squareArithValue_symm M J q D r H l)
    (squareArithValue_swap M J q D r H l)


theorem squareMetricExtension_geo (a b : MetricSlot ι) :
    (squareMetricExtension M J q D r H l).geo (metricHoriz a) (metricHoriz b) =
      squareGeometric M q D r a b :=
  metricBilinear_generator (squareGeoValue M q D r) (.inl a) (.inl b)

theorem squareMetricExtension_horizontal (a b c : MetricSlot ι) :
    (squareMetricExtension M J q D r H l).ar (metricHoriz a) (metricHoriz b) (metricHoriz c) =
      H.ar (l a) (l b) (l c) :=
  metricTrilinear_generator (squareArithValue M J q D r H l) (.inl a) (.inl b) (.inl c)

theorem squareMetricExtension_trivial (f : InfinitePlace K → E → ℝ) (a : SquareSpan M) :
    (squareMetricExtension M J q D r H l).geo (metricTestClass M f) a = 0 := by
  unfold metricTestClass
  split
  · exact metricBilinear_vertical_zero (squareGeoValue M q D r)
      (fun _ _ => rfl) _ a
  · rw [map_zero]; rfl

theorem squareMetricExtension_first (f : SquareTest M) (a b : MetricSlot ι) :
    (squareMetricExtension M J q D r H l).ar (metricVert f) (metricHoriz a) (metricHoriz b) =
      firstVariation M q D r f a b :=
  metricTrilinear_generator (squareArithValue M J q D r H l) (.inr f) (.inl a) (.inl b)

theorem squareMetricExtension_second (f g : SquareTest M) (a : MetricSlot ι) :
    (squareMetricExtension M J q D r H l).ar (metricVert f) (metricVert g) (metricHoriz a) =
      secondVariation M J q D r f g a :=
  metricTrilinear_generator (squareArithValue M J q D r H l) (.inr f) (.inr g) (.inl a)

theorem squareMetricExtension_nef {a : MetricSlot ι} (h : H.nef (l a)) :
    (squareMetricExtension M J q D r H l).nef (metricHoriz a) :=
  ⟨metricErase_horiz a,by rw [metricForget_horiz]; exact h⟩

theorem squareMetricExtension_plus {a b : MetricSlot ι} (h : H.nef (l a + l b)) :
    (squareMetricExtension M J q D r H l).nef (metricHoriz a + metricHoriz b) := by
  refine ⟨by rw [map_add,metricErase_horiz,metricErase_horiz],?_⟩
  rw [map_add,metricForget_horiz,metricForget_horiz]
  exact h

theorem squareMetricExtension_minus {a b : MetricSlot ι} (h : H.nef (l a - l b)) :
    (squareMetricExtension M J q D r H l).nef (metricHoriz a - metricHoriz b) := by
  refine ⟨by rw [map_sub,metricErase_horiz,metricErase_horiz],?_⟩
  rw [map_sub,metricForget_horiz,metricForget_horiz]
  exact h

end
end Bogomolov
