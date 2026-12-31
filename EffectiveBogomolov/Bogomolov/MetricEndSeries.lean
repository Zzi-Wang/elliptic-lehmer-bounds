import Bogomolov.MetricEndGerm
import Bogomolov.ArithOffDiagonal

/-! Descending proportionality from a generic point. A nonzero common
scale defines a rational presentation and the group law translates
its nonvanishing locus to every point. -/

open Set Filter Module MvPolynomial
namespace Bogomolov
noncomputable section

variable {I J A F : Type*} [Field F] [Fintype I] [Fintype J]
    {P : A → I → F} {Q : A → J → F}

theorem metricGeneric_biseries (hp : ∀ x, P x ≠ 0) (hq : ∀ x, Q x ≠ 0)
    (hi : @IsIrreducible A (zariski (diagonalSeries P Q)) univ) :
    ∃ l : Ultrafilter A, ∀ (k : Grid) (s : A → F), s ∈ biSeries P Q k →
      Germ.coeRingHom (l : Filter A) s = 0 → s = 0 := by
  let _ := zariski (diagonalSeries P Q)
  obtain ⟨l,h⟩ := metricGeneric_filter hi
  refine ⟨l,fun k s hs he => ?_⟩
  by_contra hn
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  have hz : ∀ᶠ a in (l : Filter A), s a ≠ 0 := h _ (biSeries_open hp hq hs) ⟨x,hx⟩
  obtain ⟨a,ha,ha'⟩ := (hz.and ((geo_germ_zero s).mp he)).exists
  exact ha ha'

variable [AddCommGroup A] [CharZero F] [IsAlgClosed F]
    (H : KummerPresentation P) (u : GeoAlgebraicEnd P)

include H in
theorem metricEnd_rational :
    ∃ d c, RationalSeries P (P ∘ u.toAddMonoidHom) d c := by
  let Q := P ∘ u.toAddMonoidHom
  have hQ (x) : Q x ≠ 0 := H.nonzero _
  obtain ⟨l,hl⟩ := metricGeneric_biseries H.nonzero hQ u.diagonal_irreducible
  obtain ⟨d,f,c,hc,hf⟩ := metricEndInput_numerators H u l
  let φ := Germ.coeRingHom (R := F) (l : Filter A)
  let y : I → A → F := fun i a => Q a i
  have he (i) : φ (f i) = c * φ (y i) := (hf i).2
  have hv (i j) : f i * y j ∈ biSeries P Q (d,1) := by
    change _ ∈ (linearSeries P)^d * (linearSeries Q)^1
    rw [pow_one]
    exact Submodule.mul_mem_mul (hf i).1 (coordinate_section _ _)
  have hcross (i j) : f i * y j = f j * y i := by
    apply sub_eq_zero.mp
    apply hl (d,1) _ (Submodule.sub_mem _ (hv i j) (hv j i))
    change φ _ = 0
    rw [map_sub,map_mul,map_mul,he,he,mul_right_comm,sub_self]
  choose j hj using fun a => Function.ne_iff.mp (hQ a)
  let b := fun a => f (j a) a / Q a (j a)
  have hb (i) : b * y i = f i := by
    funext a
    change f (j a) a / Q a (j a) * Q a i = f i a
    rw [div_mul_eq_mul_div,div_eq_iff (hj a)]
    exact congrFun (hcross (j a) i) a
  refine ⟨d,b,?_,fun i => by change b * y i ∈ _; rw [hb]; exact (hf i).1⟩
  intro h
  have hny : metricEndInput Q l ≠ 0 := (metricEndInput_solution H u l).2.1.1
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hny
  apply mul_ne_zero hc (show φ (y i) ≠ 0 from hi)
  rw [← he,← hb,h,zero_mul,map_zero]

variable {Y Z : Type*} {R : A → Z → F} {d e : ℕ}

def metricSeriesAt (R : A → Z → F) (Q : A → J → F) (d : ℕ) (x : A) : Prop :=
  ∃ c : A → F, c x ≠ 0 ∧ ∀ i, c * (fun a => Q a i) ∈ (linearSeries R)^d

omit [Fintype I] [Fintype J] [AddCommGroup A] [CharZero F] [IsAlgClosed F] in
theorem metricSeriesAt.trans {x : A} (hr : metricSeriesAt R Q d x) (hq : metricSeriesAt Q P e x) :
    metricSeriesAt R P (d*e) x := by
  obtain ⟨a,ha,ha'⟩ := hr
  obtain ⟨b,hb,hb'⟩ := hq
  have h : RationalSeries R Q d a := ⟨Function.ne_iff.mpr ⟨x,ha⟩,ha'⟩
  refine ⟨a^e*b,?_,fun i => ?_⟩
  · rw [Pi.mul_apply,Pi.pow_apply]
    exact mul_ne_zero (pow_ne_zero e ha) hb
  · rw [mul_assoc]
    exact h.power (hb' i)

omit [Fintype J] [AddCommGroup A] [CharZero F] [IsAlgClosed F] in
theorem metricSeriesAt.pull (p : Y → A) {x : Y} (h : metricSeriesAt R Q d (p x)) :
    metricSeriesAt (R ∘ p) (Q ∘ p) d x := by
  obtain ⟨a,ha,ha'⟩ := h
  refine ⟨a ∘ p,ha,fun i => ?_⟩
  rw [series_pull,← Submodule.map_pow]
  exact ⟨_,ha' i,rfl⟩

omit [CharZero F] [IsAlgClosed F] in
include H in
theorem metric_translation_regular (b : A) : RegularSeries P (fun x => P (x+b)) 2 := by
  let p := fun x : A => (x,b)
  have h : RegularSeries P (segreSquare P ∘ p) 1 := by
    intro x
    refine ⟨1,one_ne_zero,fun i => ?_⟩
    rw [one_mul,pow_one]
    have hu : (fun a => (segreSquare P ∘ p) a i) =
        P b i.2 • (fun a => P a i.1) := by
      funext a
      exact mul_comm _ _
    rw [hu]
    exact Submodule.smul_mem _ _ (coordinate_section P i.1)
  exact h.trans (H.regular_sum.pull p)

include H in
theorem metricEnd_regular : ∃ d, RegularSeries P (P ∘ u.toAddMonoidHom) d := by
  obtain ⟨d,c,hc,h⟩ := metricEnd_rational H u
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hc
  let v := u.toAddMonoidHom
  have h₀ : metricSeriesAt P (P ∘ v) d a := ⟨c,ha,h⟩
  refine ⟨2*d*2,fun x => ?_⟩
  let b := a-x
  let p := fun t => t+b
  have h₁ : metricSeriesAt P (P ∘ p) 2 x := metric_translation_regular H b x
  have h₂ := metricSeriesAt.pull p (x := x)
    (show metricSeriesAt P (P ∘ v) d (p x) by simpa [p,b] using h₀)
  have h₃ := (metric_translation_regular H (-(v b))).pull (v ∘ p)
  have ht := (h₁.trans h₂).trans (show metricSeriesAt _ _ 2 x from h₃ x)
  have he : (fun t => P (t + -(v b))) ∘ (v ∘ p) = P ∘ v := by
    funext t
    simp [p]
  rw [he] at ht
  exact ht

end
end Bogomolov
