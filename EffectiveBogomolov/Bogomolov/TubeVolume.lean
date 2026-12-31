import Bogomolov.PeriodCell
import Bogomolov.Tube

/-! Section 5. The tube estimate on a flat torus using the whole periodic
measure on the cover. The lower density estimate is isolated below. -/
open MeasureTheory Metric Set Module
open scoped ENNReal
namespace Bogomolov
noncomputable section

def planeBall (d : ℕ) (t : ℝ) : ℝ := t^(2*d) * (Real.pi^d / d.factorial)

theorem planeBall_pos {t : ℝ} (ht : 0 < t) (d : ℕ) : 0 < planeBall d t := by
  unfold planeBall
  positivity

theorem planeBall_ratio {g d a : ℕ} (hg : 0 < g) (hd : g = d+a)
    {t : ℝ} (ht : 0 < t) :
    planeBall g ((g+1 : ℝ)*t) / planeBall d (g*t) =
      (1+1/(g:ℝ))^(2*g) * (Real.pi*g^2*t^2)^a *
        (d.factorial : ℝ) / g.factorial := by
  have he : ((g:ℝ)+1)*t = (1+1/(g:ℝ))*(g*t) := by field_simp
  have hp : (g:ℝ)*t ≠ 0 := by positivity
  unfold planeBall
  rw [he,mul_pow,show 2*g = 2*d+2*a by omega,pow_add (g*t),
    show Real.pi ^ g = Real.pi ^ d * Real.pi ^ a by rw [← pow_add,hd],
    pow_mul (g*t) 2 a,mul_pow (g:ℝ) t 2,mul_pow (Real.pi*g^2) (t^2) a,
    mul_pow Real.pi ((g:ℝ)^2) a,mul_pow ((g:ℝ)^2) (t^2) a]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {Γ : AddSubgroup E} [Countable Γ] {D : Set E}
  {σ : Measure E} [SFinite σ] [VAddInvariantMeasure Γ E σ]

theorem tube_mass (hD : IsAddFundamentalDomain Γ D volume)
    (hσ : IsAddFundamentalDomain Γ D σ) (hfin : σ D ≠ ∞)
    {g d : ℕ} (dim : finrank ℝ E = 2*g) (hg : 0 < g)
    {t : ℝ} (ht : 0 < t) {Z : Set E} (hZ : IsClosed Z)
    (density : ∀ z ∈ Z, ENNReal.ofReal (planeBall d (g*t)) ≤ σ (ball z (g*t))) :
    planeBall d (g*t) * (volume.restrict D).real (cthickening t Z) ≤
      planeBall g ((g+1:ℝ)*t) * σ.real D := by
  let B := planeBall d (g*t)
  let R := ((g:ℝ)+1)*t
  have hB : 0 < B := planeBall_pos (by positivity) _
  have hR : 0 < R := by unfold R; positivity
  have hn : ∀ x ∈ cthickening t Z, ENNReal.ofReal B ≤ σ (ball x R) := by
    intro x hx
    rw [hZ.cthickening_eq_biUnion_closedBall ht.le] at hx
    obtain ⟨z,hz,hx'⟩ := mem_iUnion₂.mp hx
    apply (density z hz).trans
    apply measure_mono
    intro y hy
    rw [mem_ball] at hy ⊢
    have hzx : dist z x ≤ t := by rw [dist_comm]; exact hx'
    exact lt_of_le_of_lt (dist_triangle y z x) (by unfold R; linarith)
  have hbound :
      ENNReal.ofReal B * (volume.restrict D) (cthickening t Z) ≤
        ENNReal.ofReal R ^ (2*g) * ENNReal.ofReal (Real.pi^g / g.factorial) * σ D := by
    rw [← periodic_ball_mean hD hσ dim R,
      ← lintegral_indicator_const isClosed_cthickening.measurableSet]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ cthickening t Z
    · simpa [hx] using hn x hx
    · simp [hx]
  have h := ENNReal.toReal_mono (by finiteness) hbound
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hB.le,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hR.le,
    ENNReal.toReal_ofReal (by positivity)] at h
  exact h

theorem periodic_tube_volume (hD : IsAddFundamentalDomain Γ D volume)
    (hσ : IsAddFundamentalDomain Γ D σ) (hfin : σ D ≠ ∞)
    {g d a : ℕ} (dim : finrank ℝ E = 2*g) (hg : 0 < g) (hd : g = d+a)
    {t : ℝ} (ht : 0 < t) {Z : Set E} (hZ : IsClosed Z)
    (density : ∀ z ∈ Z, ENNReal.ofReal (planeBall d (g*t)) ≤ σ (ball z (g*t)))
    (hvol : 0 < volume.real D) :
    (volume.restrict D).real (cthickening t Z) / volume.real D ≤
      Real.exp 2 * (Real.pi*g^2*t^2)^a *
        (d.factorial * σ.real D / (g.factorial * volume.real D)) := by
  have h := tube_mass hD hσ hfin dim hg ht hZ density
  have hp := planeBall_pos (by positivity : 0 < (g:ℝ)*t) d
  calc
    _ ≤ (planeBall g ((g+1:ℝ)*t) * σ.real D / planeBall d (g*t)) / volume.real D :=
      div_le_div_of_nonneg_right ((le_div_iff₀ hp).mpr (by rw [mul_comm];exact h)) hvol.le
    _ = (planeBall g ((g+1:ℝ)*t) / planeBall d (g*t)) *
        σ.real D / volume.real D := by ring
    _ = (1+1/(g:ℝ))^(2*g) * (Real.pi*g^2*t^2)^a *
        (d.factorial * σ.real D / (g.factorial * volume.real D)) := by
      rw [planeBall_ratio hg hd ht]
      ring
    _ ≤ _ := by gcongr; exact expansion hg

end
end Bogomolov
