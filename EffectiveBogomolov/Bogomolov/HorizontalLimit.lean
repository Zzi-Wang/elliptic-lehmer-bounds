import Bogomolov.RawHorizontal
import Mathlib.Analysis.SpecificLimits.Basic

/-! The two section costs are divided by the scale of the doubling
graph. Fixed chart errors disappear before the spectral limit. -/
namespace Bogomolov
open Filter Topology
noncomputable section

theorem graphScale_tendsto : Tendsto graphScale atTop atTop := by
  apply tendsto_atTop_mono (f := fun k : ℕ => (4:ℝ)^k) _
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  intro k
  unfold graphScale
  push_cast
  linarith

def horizontalProfile (r : ℕ) (D E H K C : ℝ) :=
  E^2 * (sectionCost (r-1) H r E D K + 2*C)

def horizontalLeading (r : ℕ) (D E h t : ℝ) :=
  horizontalProfile r D E (h*t) t 0

theorem horizontalProfile_continuous (r : ℕ) (D : ℝ) :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ => horizontalProfile r D p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold horizontalProfile sectionCost
  split <;> fun_prop (disch := positivity)

theorem horizontalProfile_scale (r : ℕ) {D L : ℝ} (hD : 0 < D) (hL : 0 < L)
    (E H K C : ℝ) :
    horizontalProfile r (L^r*D) (L^r*E) H K C / L^(2*r+1) =
      horizontalProfile r D E (H/L) (K/L) (C/L) := by
  unfold horizontalProfile sectionCost
  rw [pow_succ L (2*r),mul_comm 2 r,pow_mul]
  split <;> field_simp

def weightLoss (W : SquareWeights) (B : ℝ) :=
  (3*(W.a:ℝ)+2*W.b+W.total)*B

theorem rawHorizontal_scale (W : SquareWeights) (r k : ℕ) {D : ℝ} (hD : 0 < D)
    (E x y t B C c c' : ℝ) :
    rawHorizontal W r k D E x y t B C c c' / graphScale k^(2*r+1) =
      horizontalProfile r D E (W.height x y*t + weightLoss W B / graphScale k)
        (t + B/graphScale k + c/graphScale k)
        ((W.a*C+W.b*C)/graphScale k + c'/graphScale k) := by
  have hk := graphScale_pos k
  refine (horizontalProfile_scale r hD hk E (orbitUpper W.a W.b W.total k x y t B)
    (graphScale k*t+B+c) (W.a*C+W.b*C+c')).trans ?_
  congr 1
  · unfold orbitUpper SquareWeights.height weightLoss
    change (graphScale k * _ * t + _) / _ = _
    field_simp
  · field_simp
  · exact add_div _ _ _

theorem rawHorizontal_limit (W : SquareWeights) (r : ℕ) {D : ℝ} (hD : 0 < D)
    (E x y t B C : ℝ) {c c' : ℕ → ℝ}
    (hc : Tendsto (fun k => c k / graphScale k) atTop (𝓝 0))
    (hc' : Tendsto (fun k => c' k / graphScale k) atTop (𝓝 0)) :
    Tendsto (fun k => rawHorizontal W r k D E x y t B C (c k) (c' k) / graphScale k^(2*r+1))
      atTop (𝓝 (horizontalLeading r D E (W.height x y) t)) := by
  have hz (a : ℝ) : Tendsto (fun k => a/graphScale k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop graphScale_tendsto
  have h₁ := (hz (weightLoss W B)).const_add (W.height x y * t)
  have h₂ := ((hz B).const_add t).add hc
  have h₃ := (hz (W.a*C+W.b*C)).add hc'
  simp only [add_zero] at h₁ h₂ h₃
  have ht := (tendsto_const_nhds (x := E)).prodMk_nhds (h₁.prodMk_nhds (h₂.prodMk_nhds h₃))
  have ht' := ((horizontalProfile_continuous r D).tendsto _).comp ht
  exact ht'.congr' (Eventually.of_forall fun k => (rawHorizontal_scale W r k hD E x y t B C
    (c k) (c' k)).symm)

theorem horizontalLeading_formula (r : ℕ) (D E h t : ℝ) :
    horizontalLeading r D E h t =
      (if r-1=0 then 4*h else 12*(h+r*E/D)) * E^2 * t := by
  unfold horizontalLeading horizontalProfile sectionCost
  split <;> ring

end
end Bogomolov

