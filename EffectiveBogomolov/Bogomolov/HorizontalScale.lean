import Bogomolov.HorizontalBands

/-! Homogeneity in the three horizontal classes and passage to their
joint spectral limit. The two multiplicities can have different
denominators. -/
namespace Bogomolov
open Filter Topology
noncomputable section

def horizontalScale (W : SquareWeights) (x y : ℝ) :=
  (W.a*x)^2 * (W.b*y)

def horizontalQuotient (r : ℕ) (D t X Y α γ z : ℝ) :=
  horizontalLeading r D (3*α*X+2*γ*Y+z*D) (3*α+2*γ+z) t / (α^2*γ)

theorem horizontalLeading_scale (r : ℕ) (D t E h c : ℝ) :
    horizontalLeading r D (c*E) (c*h) t = c^3 * horizontalLeading r D E h t := by
  rw [horizontalLeading_formula,horizontalLeading_formula]
  split <;> ring

theorem horizontalQuotient_eq (W : SquareWeights) (r : ℕ) (D t X Y : ℝ)
    {x y s : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : 0 < s) :
    horizontalLeading r D (W.mass D X Y) (W.height x y) t / horizontalScale W x y =
      horizontalQuotient r D t (X/x) (Y/y) (W.a*x/s) (W.b*y/s) (W.total/s) := by
  let A := W.a*x/s
  let B := W.b*y/s
  let z := W.total/s
  have hm : W.mass D X Y = s * (3*A*(X/x)+2*B*(Y/y)+z*D) := by
    unfold SquareWeights.mass A B z
    field_simp
  have hh : W.height x y = s * (3*A+2*B+z) := by
    unfold SquareWeights.height horizontalWeight A B z
    field_simp
  have hd : horizontalScale W x y = s^3 * (A^2 * B) := by
    unfold horizontalScale A B
    field_simp
  rw [hm,hh,hd,horizontalLeading_scale,mul_div_mul_left _ _ (pow_ne_zero 3 hs.ne')]
  rfl

theorem horizontalQuotient_tendsto (r : ℕ) (D t : ℝ)
    {X Y a b z : ℕ → ℝ} {X₀ Y₀ a₀ b₀ z₀ : ℝ}
    (hx : Tendsto X atTop (𝓝 X₀)) (hy : Tendsto Y atTop (𝓝 Y₀))
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hz : Tendsto z atTop (𝓝 z₀)) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) :
    Tendsto (fun k => horizontalQuotient r D t (X k) (Y k) (a k) (b k) (z k))
      atTop (𝓝 (horizontalQuotient r D t X₀ Y₀ a₀ b₀ z₀)) := by
  have hm := ((((ha.const_mul 3).mul hx).add ((hb.const_mul 2).mul hy)).add (hz.mul_const D))
  have hh := ((ha.const_mul 3).add (hb.const_mul 2)).add hz
  have h := hm.prodMk_nhds ((hh.mul_const t).prodMk_nhds
    ((tendsto_const_nhds (x := t)).prodMk_nhds (tendsto_const_nhds (x := (0:ℝ)))))
  have ht := ((horizontalProfile_continuous r D).tendsto _).comp h
  exact ht.div ((ha.pow 2).mul hb) (by positivity)

end
end Bogomolov

