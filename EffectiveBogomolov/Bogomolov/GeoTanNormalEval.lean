import Bogomolov.GeoTanNormalTuple

/-! Clearing denominators in an affine projective chart. -/
namespace Bogomolov
open Set MvPolynomial
noncomputable section
variable {I F A L : Type*} [Field F] [CommRing A] [Algebra F A] [Field L] [Algebra F L]
    {φ : A →ₐ[F] L} {v : I → A} {i : I}

theorem geo_normalized_eval (h : φ (v i) ≠ 0)
    {p : MvPolynomial I F} {d : ℕ} (hp : p.IsHomogeneous d) :
    φ (v i) ^ d * (GeoRatioRing F (φ ∘ v) i).val
      (aeval (geoRatioCoord F (φ ∘ v) i) p) = φ (aeval v p) := by
  rw [comp_aeval_apply,comp_aeval_apply]
  change φ (v i) ^ d * aeval ((φ (v i))⁻¹ • (φ ∘ v)) p = aeval (φ ∘ v) p
  have he := (hp.map (algebraMap F L)).eval_smul (φ (v i))⁻¹ (φ ∘ v)
  rw [eval_map,eval_map] at he
  change aeval ((φ (v i))⁻¹ • (φ ∘ v)) p = _ * aeval (φ ∘ v) p at he
  rw [he,← mul_assoc,← mul_pow,mul_inv_cancel₀ h,one_pow,one_mul]

theorem geo_normalized_clear (h : φ (v i) ≠ 0)
    (b : GeoRatioRing F (φ ∘ v) i) :
    ∃ (m : ℕ) (a : A), φ (v i)^m * (GeoRatioRing F (φ ∘ v) i).val b = φ a := by
  obtain ⟨q,hq⟩ := b.prop
  change ∃ (m : ℕ) (a : A), φ (v i)^m * b.val = φ a
  change aeval (R := F) (geoRatio (φ ∘ v) i) q = b.val at hq
  rw [← hq]
  clear hq b
  induction q using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,algebraMap F A c,?_⟩
    rw [pow_zero,one_mul,aeval_C,φ.commutes]
  | add p q hp hq =>
    obtain ⟨m,a,ha⟩ := hp
    obtain ⟨n,b,hb⟩ := hq
    refine ⟨m+n,v i ^ n * a + v i ^ m * b,?_⟩
    rw [map_add,map_add,map_mul,map_mul,map_pow,map_pow,← ha,← hb,pow_add]
    ring
  | mul_X q j hq =>
    obtain ⟨m,a,ha⟩ := hq
    refine ⟨m+1,a * v j,?_⟩
    rw [pow_succ,map_mul,aeval_X,map_mul,← ha]
    simp only [geoRatio,Function.comp_apply]
    field_simp

theorem geo_normalized_dvd (hφ : Function.Injective φ) (h : φ (v i) ≠ 0)
    {f p : MvPolynomial I F} {d e : ℕ} (hf : f.IsHomogeneous d) (hp : p.IsHomogeneous e)
    (hd : aeval (geoRatioCoord F (φ ∘ v) i) f ∣ aeval (geoRatioCoord F (φ ∘ v) i) p) :
    ∃ k : ℕ, aeval v f ∣ v i ^ k * aeval v p := by
  obtain ⟨b,hb⟩ := hd
  obtain ⟨m,a,ha⟩ := geo_normalized_clear h b
  refine ⟨d+m,v i ^ e * a,hφ ?_⟩
  rw [map_mul,map_pow,map_mul,map_mul,map_pow,← geo_normalized_eval h hp,
    ← geo_normalized_eval h hf,← ha,hb,map_mul,pow_add]
  ring

end
end Bogomolov