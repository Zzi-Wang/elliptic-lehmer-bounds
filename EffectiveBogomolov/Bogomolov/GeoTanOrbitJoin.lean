import Bogomolov.GeoTanOrbitPower

/-! Normalization of an iterated orbit flag. The factor r! is
the product of the trace factors in consecutive dimensions. -/
namespace Bogomolov
open Set NumberField MeasureTheory Filter MvPolynomial
noncomputable section
variable {I A F ι : Type*} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    [Fintype I] [DecidableEq I] [AddCommGroup A] {P : A → I → F} {K : IntermediateField ℚ F}
    {n : ℕ} (D : ProjectiveMetricModel P K n) (H : PolarizedModel P)
    (h : ActionField H K)

theorem geo_normalized_join {X Y Z D d m ε : ℝ} {r : ℕ}
    (hd : 0 < d) (hm : 0 < m)
    (h₁ : |Y/d-((r:ℝ)+1)*X| ≤ (ε/2/r.factorial)*D)
    (h₂ : |Z/m-r.factorial*Y| ≤ ε/2*(d*D)) :
    |Z/(m*d) - (r+1).factorial*X| ≤ ε*D := by
  have hr : 0 < (r.factorial:ℝ) := by positivity
  have h₃ := (div_le_div_of_nonneg_right h₂ hd.le).trans_eq
    (by field_simp : ε/2*(d*D)/d = ε/2*D)
  have h₄ := (mul_le_mul_of_nonneg_left h₁ hr.le).trans_eq
    (by field_simp : (r.factorial:ℝ)*(ε/2/r.factorial*D) = ε/2*D)
  have h₅ : Z/(m*d) - (r+1).factorial*X =
      (Z/m-r.factorial*Y)/d + r.factorial*(Y/d-((r:ℝ)+1)*X) := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  rw [h₅]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_mul,abs_of_pos hr,abs_of_pos hd]
  linarith only [h₃,h₄]

variable {S T U : Set A} {r k m d : ℕ} {ε : ℝ}
    {G : InfinitePlace K → ι → GeoTestSpace (archEuclidean P)}

theorem geo_orbit_join (hM : OrbitCutMass D H h)
    (hs : IntegralProper P S) (hS : dimension P S = 1+(r+1))
    (hdeg : (projectiveDegree P T:ℝ) = (d*graphScale k)*projectiveDegree P S)
    (hd : 0 < d) (hm : 0 < m) (hε : 0 < ε)
    (hstep : ∀ a : ArithAbove K, ∀ i : ι,
      GeoCutApprox (archFiberModel H a.place) (D.archAxes H a.place)
        (h.placeLocus a.place a.over S) (h.placeLocus a.place a.over T) 1
        (G a.place i) (d*graphScale k) (ε/2/r.factorial))
    (htail : GeoOrbitApprox D H h T U G k m r (ε/2)) :
    GeoOrbitApprox D H h S U G k (m*d) (r+1) ε := by
  intro a i
  have h₁ := hstep a i
  have h₂ := htail a i
  rw [hdeg] at h₂
  have hV := h.placeLocus_proper a.place a.over hs
  rw [GeoCutApprox,geoMixedMoment_one _ _ hV,hM.volume a hs] at h₁
  have hdim := h.placeLocus_dimension a.place a.over S
  rw [hdim,hS,show (((1+(r+1):ℕ):ℝ)-1) = (r:ℝ)+1 by push_cast; ring] at h₁
  have hD : 0 ≤ (projectiveDegree P S:ℝ) :=
    (Int.cast_pos (R := ℝ) |>.mpr (projectiveDegree_pos P H.nonzero hs.integral.1)).le
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left
    (div_le_self hD (by exact_mod_cast Nat.factorial_pos _)) (by positivity))
  have hscale := graphScale_pos k
  rw [Nat.cast_mul,pow_succ,show (m:ℝ)*d*(graphScale k^r*graphScale k) =
    (m*graphScale k^r)*(d*graphScale k) by ring]
  exact geo_normalized_join (by positivity) (by positivity) h₃ h₂

end
end Bogomolov