import Bogomolov.MetricPowerGraph

/-! Recovering a mixed index from an arbitrary sequence of positive
integral graph powers. The ray formula uses only the two-variable
Hilbert function. -/

open Set Filter Topology
namespace Bogomolov
noncomputable section

theorem metric_mixed_derivative (r : ℕ) (d : ℕ → ℝ) :
    HasDerivAt (mixedPolynomial r d) ((r:ℝ) * d 1) 0 := by
  have h (i : ℕ) : HasDerivAt (fun t : ℝ => (r.choose i:ℝ) * t^i * d i)
      (if i = 1 then (r:ℝ)*d 1 else 0) 0 := by
    rcases i with _ | _ | i
    · simpa using hasDerivAt_const (0:ℝ) (d 0)
    · simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (r:ℝ)).mul_const (d 1))
    · simpa using ((((hasDerivAt_id' (0:ℝ)).pow (i+2)).const_mul (r.choose (i+2):ℝ)).mul_const
        (d (i+2)))
  have h' := HasDerivAt.fun_sum (u := Finset.range (r+1)) (fun i _ => h i)
  refine h'.congr_deriv ?_
  by_cases hr : r = 0
  · simp [hr]
  · simp [show 1 < r+1 by omega]

theorem metric_sparse_derivative {f : ℝ → ℝ} {b : ℝ} (hf : HasDerivAt f b 0)
    {g : ℝ → ℝ} {c : ℝ} (hg : HasDerivAt g c 0)
    (h : ∀ n : ℕ, 0 < n → f (1/n) = g (1/n)) : b = c := by
  have ht : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝[>] 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  have hs := (tendsto_nhdsWithin_iff.mp ht).1
  have h₀ : f 0 = g 0 := tendsto_nhds_unique_of_eventuallyEq (hf.continuousAt.tendsto.comp hs)
    (hg.continuousAt.tendsto.comp hs) ((eventually_gt_atTop 0).mono h)
  refine tendsto_nhds_unique_of_eventuallyEq (hf.tendsto_slope_zero_right.comp ht)
    (hg.tendsto_slope_zero_right.comp ht) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,zero_add,h₀,h n hn]

variable {I A F : Type*} [Field F] [IsAlgClosed F] [CharZero F]
    [Fintype I] [AddCommGroup A] {P : A → I → F}
    (H : PolarizedModel P) (u : GeoAlgebraicEnd P) {S : Set A}
    (hi : @IsIrreducible A (zariski P) S)

def metricEndPolynomial (u : GeoAlgebraicEnd P) (S : Set A) :=
  mixedPolynomial (dimension P S)
    (fun i => projectiveMixed (arith_slice (P ∘ u.toAddMonoidHom) S) (arith_slice P S) i)

include H hi in
theorem metricEnd_polynomial {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (projectiveDegree (metricEndPower u a b) S : ℝ) =
      (b:ℝ)^dimension P S * metricEndPolynomial u S ((a:ℝ)/b) := by
  obtain ⟨d,h⟩ := metricEnd_regular H.toKummerPresentation u
  let U := arith_slice (P ∘ u.toAddMonoidHom) S
  let V := arith_slice P S
  have hU : ∀ x, U x ≠ 0 := fun _ => H.nonzero _
  have hV : ∀ x, V x ≠ 0 := fun _ => H.nonzero _
  have hr : RegularSeries V U d := h.pull (Subtype.val : S → A)
  have hi' := geo_restrict_irreducible hi
  have h₀ := (hr.diagonal (RegularSeries.refl V)).irreducible hi'
  have hd := (hr.diagonal_dimension hV hU hi').trans (slice_dimension P S)
  have he := scaledDiagonal_formula hU hV h₀ ha hb
  dsimp only at he
  rw [hd] at he
  rw [← slice_degree]
  exact he

include H hi in
theorem metricEnd_firstDegree {f : ℝ → ℝ} {c : ℝ} (hf : HasDerivAt f c 0)
    (he : ∀ n : ℕ, 0 < n → (projectiveDegree (metricEndPower u 1 n) S : ℝ) =
      (projectiveDegree P S : ℝ) * ((n:ℝ)^dimension P S * f (1/n))) :
    (projectiveDegree P S:ℝ) * c =
      (dimension P S:ℝ) * firstDegree (P ∘ u.toAddMonoidHom) P S := by
  have hd : HasDerivAt (metricEndPolynomial u S)
      ((dimension P S:ℝ) * firstDegree (P ∘ u.toAddMonoidHom) P S) 0 :=
    metric_mixed_derivative _ _
  refine metric_sparse_derivative (hf.const_mul _) hd ?_
  intro n hn
  have h := (he n hn).symm.trans (metricEnd_polynomial H u hi Nat.one_pos hn)
  rw [Nat.cast_one,mul_left_comm] at h
  exact mul_left_cancel₀ (by positivity : (n:ℝ)^dimension P S ≠ 0) h

end
end Bogomolov
