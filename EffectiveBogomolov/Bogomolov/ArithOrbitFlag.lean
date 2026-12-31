import Bogomolov.OrbitFamily
import Bogomolov.ArithSparseFlag

/-! The same power of the graph scale occurs in every first mixed
degree on a complete intersection curve, including the ordinary degree. -/
namespace Bogomolov
open Set
noncomputable section

variable {A I F : Type*} [Field F] [Fintype I] [AddCommGroup A] [IsAlgClosed F]
    {P : A → I → F} {S T : Set A} {k r m : ℕ} (H : PolarizedModel P)

include H

theorem ProjectiveFlag.orbit_integral (h : ProjectiveFlag (orbitPair P k) S T r m) :
    @IsIrreducible A (zariski P) T := by
  have ht := h.integral
  rwa [H.orbitPair_topology] at ht

theorem ProjectiveFlag.orbit_start (h : ProjectiveFlag (orbitPair P k) S T r m) :
    @IsIrreducible A (zariski P) S := by
  have hs := h.start_integral
  rwa [H.orbitPair_topology] at hs

theorem ProjectiveFlag.orbit_degree (h : ProjectiveFlag (orbitPair P k) S T r m)
    (hd : dimension P S = 1+r) :
    dimension P T = 1 ∧ projectiveDegree P T =
      m * ((1+4^k:ℕ):ℤ)^r * projectiveDegree P S := by
  obtain ⟨hs,hs'⟩ := H.orbitPair_degree h.start_integral.1 k
  obtain ⟨ht,ht'⟩ := H.orbitPair_degree h.integral.1 k
  obtain ⟨he,hD⟩ := h.degree (orbitPair_nonzero H.nonzero k) (hs.trans hd)
  have hf := ht.symm.trans he
  refine ⟨hf,?_⟩
  rw [ht',hs',hf,hd,pow_one,pow_add,pow_one] at hD
  apply mul_left_cancel₀ (show ((1+4^k:ℕ):ℤ) ≠ 0 by positivity)
  exact hD.trans (by ring)

variable [CharZero F]

theorem ProjectiveFlag.orbit_first (h : ProjectiveFlag (orbitPair P k) S T r m)
    (hd : dimension P S = 1+r) (u : GeoAlgebraicEnd P) :
    firstDegree (P ∘ u.toAddMonoidHom) P T =
      m * ((1+4^k:ℕ):ℤ)^r * firstDegree (P ∘ u.toAddMonoidHom) P S := by
  obtain ⟨e,he⟩ := metricEnd_regular H.toKummerPresentation u
  obtain ⟨d,h'⟩ := H.orbitPair_endo (u := u.toAddMonoidHom) he k
  have ht := (h.orbit_degree H hd).1
  have hp := orbitPair_nonzero H.nonzero k
  have hp' : ∀ x, (orbitPair P k ∘ u.toAddMonoidHom) x ≠ 0 := fun _ => hp _
  have h₂ : RegularSeries (orbitPair P k) (orbitPair P k ∘ u.toAddMonoidHom) d := h'
  have h₁ := h.first_degree h₂ hp' hp (H.orbitPair_closed k)
    (r := 0) ((H.orbitPair_degree h.start_integral.1 k).1.trans hd)
  rw [orbitPair_firstDegree H u (h.orbit_integral H) (by omega),
    orbitPair_firstDegree H u (h.orbit_start H) (by omega),ht,hd,pow_one,pow_add,pow_one] at h₁
  apply mul_left_cancel₀ (show ((1+4^k:ℕ):ℤ) ≠ 0 by positivity)
  exact h₁.trans (by ring)

theorem ProjectiveFlag.orbit_ratio (h : ProjectiveFlag (orbitPair P k) S T r m)
    (hd : dimension P S = 1+r) (u : GeoAlgebraicEnd P) :
    (firstDegree (P ∘ u.toAddMonoidHom) P T:ℝ) / projectiveDegree P T =
      (firstDegree (P ∘ u.toAddMonoidHom) P S:ℝ) / projectiveDegree P S := by
  rw [h.orbit_first H hd u,(h.orbit_degree H hd).2]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  have hm := h.pos
  field_simp

end
end Bogomolov
