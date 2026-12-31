import Bogomolov.ArithMeanTrace
import Bogomolov.ArithOrbitFlag
import Bogomolov.GeoTanRationalMean

/-! On a complete intersection curve, the mean tangent projection
is the original mean divided by the dimension. Only the trace-to-degree
identification is needed from the cycle theory. -/
namespace Bogomolov
open Set Module NumberField LinearMap
noncomputable section

theorem arith_ratio_trace {a b d e r x y : ℝ}
    (hd : 0 < d) (he : 0 < e) (ha : d*(x/2) = r*a) (hb : e*(y/2) = b)
    (h : b/e = a/d) : x = r*y := by
  rw [← hb,mul_div_cancel_left₀ _ he.ne'] at h
  have h₁ := (eq_div_iff hd.ne').mp h
  apply mul_left_cancel₀ hd.ne'
  linarith [congrArg (r * ·) h₁]

variable {A I F : Type*} [Field F] [Fintype I] [DecidableEq I] [AddCommGroup A]
    [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {P : A → I → F} {S T : Set A} {k r m d : ℕ} {K : IntermediateField ℚ F}
    (D : ProjectiveMetricModel P K d) (H : PolarizedModel P)
    (hs : IntegralProper P S) (ht : IntegralProper P T) (v : InfinitePlace K)

theorem ProjectiveFlag.mean_scale (h : ProjectiveFlag (orbitPair P k) S T r m)
    (hd : dimension P S = 1+r)
    (hS : ∀ u : geoEndRing H, let U := D.realRepresentation H v u
      (projectiveDegree P S:ℝ) *
        (trace ℝ (archEuclidean P) (D.sampleMean H hs v * (adjoint U * U))/2) =
        (dimension P S:ℝ)*firstDegree (P ∘ u.val) P S)
    (hT : ∀ u : geoEndRing H, let U := D.realRepresentation H v u
      (projectiveDegree P T:ℝ) *
        (trace ℝ (archEuclidean P) (D.sampleMean H ht v * (adjoint U * U))/2) =
        (dimension P T:ℝ)*firstDegree (P ∘ u.val) P T) :
    D.sampleMean H hs v = (dimension P S:ℝ) • D.sampleMean H ht v := by
  apply arith_weighted_trace_unique (D.realRepresentation H v)
    (D.sample H hs v).mean_symmetric (D.sample H ht v).mean_symmetric
    (D.sample_rational H hs v) (D.sample_rational H ht v)
  intro u
  have h₀ := h.orbit_ratio H hd (geoAlgEnd H u)
  rw [geoAlgEnd_eq] at h₀
  have h₁ := hT u
  rw [(h.orbit_degree H hd).1,Nat.cast_one,one_mul] at h₁
  exact arith_ratio_trace (Int.cast_pos.mpr (projectiveDegree_pos P H.nonzero hs.integral.1))
    (Int.cast_pos.mpr (projectiveDegree_pos P H.nonzero ht.integral.1)) (hS u) h₁ h₀

end
end Bogomolov
