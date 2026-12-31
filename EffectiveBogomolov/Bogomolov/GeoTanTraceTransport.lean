import Bogomolov.GeoTanTracePair

/-! Transporting a locally realizable self-adjoint operator across
embeddings. The two common quadratic trace forms determine the
operator. The argument compares the squared Hilbert–Schmidt
errors at any two places and forces both to be zero. -/
namespace Bogomolov
open Module LinearMap
noncomputable section
variable {E V R : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Ring R]
    (F : V → R →+* Module.End ℝ E) (Q : V → Module.End ℝ E)

def GeoAmbientTrace : Prop := ∀ v w u, geoSquareTrace (F v u) = geoSquareTrace (F w u)

def GeoWeightedTrace : Prop := ∀ v w u,
  trace ℝ E (Q v * (adjoint (F v u) * F v u)) =
  trace ℝ E (Q w * (adjoint (F w u) * F w u))

theorem geo_trace_scale_difference {S : Module.End ℝ E} (hs : S.IsSymmetric)
    (T : Module.End ℝ E) (c : ℝ) :
    geoSquareTrace (T-c • S) =
      geoSquareTrace T - 2*c * trace ℝ E (S*T) + c^2 * trace ℝ E (S*S) := by
  have h : (c • S).IsSymmetric := by
    intro x y
    change inner ℝ (c • S x) y = inner ℝ x (c • S y)
    rw [real_inner_smul_left,real_inner_smul_right,hs x y]
  rw [geo_trace_difference h,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,
    map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  ring

variable {F Q}
theorem GeoAmbientTrace.linear (h : GeoAmbientTrace F) (v w : V) (u : R) :
    trace ℝ E (F v u) = trace ℝ E (F w u) := by
  have he := h v w (u+1)
  rw [map_add,map_add,map_one,map_one,geo_trace_identity,geo_trace_identity,h v w u] at he
  linarith

theorem GeoWeightedTrace.linear (h : GeoWeightedTrace F Q)
    (hs : ∀ v, (Q v).IsSymmetric) (v w : V) (u : R) :
    trace ℝ E (Q v * F v u) = trace ℝ E (Q w * F w u) := by
  have h0 := h v w 1
  simp only [map_one,adjoint_one,mul_one] at h0
  have he := h v w (u+1)
  rw [map_add (F v),map_add (F w),map_one (F v),map_one (F w),geo_trace_polarize (hs v),
    geo_trace_polarize (hs w),h v w u,h0] at he
  linarith

theorem geo_transport_error (h : GeoAmbientTrace F) (h' : GeoWeightedTrace F Q)
    (hs : ∀ v, (Q v).IsSymmetric) {v : V} {u : R} {c : ℝ} (hu : F v u = c • Q v) (w : V) :
    geoSquareTrace (F w u - c • Q w) =
      c^2 * (trace ℝ E (Q w * Q w) - trace ℝ E (Q v * Q v)) := by
  have h₀ : geoSquareTrace (F v u - c • Q v) = 0 := by
    rw [hu,sub_self,geoSquareTrace,mul_zero,map_zero]
  rw [geo_trace_scale_difference (hs v)] at h₀
  rw [geo_trace_scale_difference (hs w),h w v u,h'.linear hs w v u]
  linear_combination h₀

theorem geo_transport_mono (h : GeoAmbientTrace F) (h' : GeoWeightedTrace F Q)
    (hs : ∀ v, (Q v).IsSymmetric) {v : V} {u : R} {c : ℝ} (hc : c ≠ 0)
    (hu : F v u = c • Q v) (w : V) :
    trace ℝ E (Q v * Q v) ≤ trace ℝ E (Q w * Q w) := by
  have he := geo_transport_error h h' hs hu w
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (he ▸ geoSquareTrace_nonneg _) (sq_pos_of_ne_zero hc))

theorem geo_simultaneous_transport (h : GeoAmbientTrace F) (h' : GeoWeightedTrace F Q)
    (hs : ∀ v, (Q v).IsSymmetric)
    (hr : ∀ v, ∃ (n : ℕ) (u : R), 0 < n ∧ F v u = (n:ℝ) • Q v)
    {v : V} {u : R} {c : ℝ} (hu : F v u = c • Q v) (w : V) : F w u = c • Q w := by
  have hm (a b : V) : trace ℝ E (Q a * Q a) ≤ trace ℝ E (Q b * Q b) := by
    obtain ⟨n,t,hn,ht⟩ := hr a
    exact geo_transport_mono h h' hs (Nat.cast_ne_zero.mpr hn.ne') ht b
  have he := geo_transport_error h h' hs hu w
  rw [le_antisymm (hm w v) (hm v w),sub_self,mul_zero] at he
  exact sub_eq_zero.mp (geoSquareTrace_zero he)

end
end Bogomolov