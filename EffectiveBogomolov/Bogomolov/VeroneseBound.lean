import Bogomolov.Biforms
import Bogomolov.ArithSegreDegree
import Bogomolov.Statement

/-! All normalizations in the obstruction estimate are unchanged if the
chosen integral multiple is increased by Veronese re-embedding. Only
the higher embedding needs the addition formulas. -/
namespace Bogomolov
open Set Filter Topology
noncomputable section
variable {A I F : Type*} [Field F] [Fintype I]
    {P : A → I → F} {d : ℕ} (hd : 0 < d) (hp : ∀ x, P x ≠ 0)

include hd hp

theorem veronese_degree (m : ℕ) {S : Set A} (hS : S.Nonempty) :
    geomDegree (veronese d ∘ P) (d*m) S = geomDegree P m S := by
  obtain ⟨he,hf⟩ := projective_veronese hp hS hd
  change geomDegree (fun x => veronese d (P x)) (d*m) S = _
  unfold geomDegree
  rw [he,hf,Nat.cast_mul,mul_pow,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    mul_div_mul_left _ _ (pow_ne_zero _ (by positivity : (d:ℝ) ≠ 0))]

omit [Fintype I] in
theorem integral_veronese (S : Set A) :
    IntegralProper (veronese d ∘ P) S ↔ IntegralProper P S := by
  constructor
  · rintro ⟨h,k,p⟩
    rw [topology_veronese hd hp] at h k
    exact ⟨h,k,p⟩
  · rintro ⟨h,k,p⟩
    rw [← topology_veronese hd hp] at h k
    exact ⟨h,k,p⟩

theorem veronese_relative [Nonempty A] (m : ℕ) {S : Set A} (hS : S.Nonempty) :
    relativeDegree (veronese d ∘ P) (d*m) S = relativeDegree P m S := by
  have dims (T : Set A) (hT : T.Nonempty) : dimension (veronese d ∘ P) T = dimension P T :=
    (projective_veronese hp hT hd).1
  unfold relativeDegree ambientDim
  rw [veronese_degree hd hp m univ_nonempty,veronese_degree hd hp m hS,
    dims _ hS,dims _ univ_nonempty]

theorem veronese_delta [Nonempty A] (m : ℕ) (S : Set A) :
    delta (veronese d ∘ P) (d*m) S = delta P m S := by
  unfold delta iInf
  congr 1
  ext t
  constructor
  · rintro ⟨Z,rfl⟩
    exact ⟨⟨Z.val,Z.prop.1,(integral_veronese hd hp _).mp Z.prop.2⟩,
      (veronese_relative hd hp m Z.prop.2.integral.1).symm⟩
  · rintro ⟨Z,rfl⟩
    exact ⟨⟨Z.val,Z.prop.1,(integral_veronese hd hp _).mpr Z.prop.2⟩,
      veronese_relative hd hp m Z.prop.2.integral.1⟩

variable [AddCommGroup A] [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    (H : KummerPresentation (veronese d ∘ P))

include H

theorem veronese_canonical (m : ℕ) :
    canonical (veronese d ∘ P) (d*m) = canonical P m := by
  funext x
  have h := H.limit d x
  have ht : Tendsto (iterateHeight (fun y => absHeight (P y)) x) atTop
      (𝓝 (canonical (veronese d ∘ P) d x)) := by
    refine h.congr' (Eventually.of_forall fun n => ?_)
    change (1/4:ℝ)^n * absHeight (fun p : Fin d → I => ∏ i, P ((2^n:ℕ) • x) (p i)) / d = _
    rw [absHeight_tensor _ (hp _)]
    unfold iterateHeight
    field_simp
  change _ = limUnder atTop (iterateHeight (fun y => absHeight (P y)) x) / m
  rw [ht.limUnder_eq]
  unfold canonical
  rw [Nat.cast_mul,div_mul_eq_div_div]

theorem veronese_minimum (m : ℕ) (S : Set A) :
    minimumHeight (veronese d ∘ P) (d*m) S = minimumHeight P m S := by
  unfold minimumHeight subZariski
  rw [topology_veronese hd hp,veronese_canonical hd hp H]

theorem veronese_bound (m : ℕ) (S : Set A) :
    ObstructionBound (veronese d ∘ P) (d*m) S ↔ ObstructionBound P m S := by
  have he : ambientDim (veronese d ∘ P) = ambientDim P :=
    (projective_veronese hp univ_nonempty hd).1
  unfold ObstructionBound
  rw [he,veronese_delta hd hp, veronese_minimum hd hp H]

end
end Bogomolov

