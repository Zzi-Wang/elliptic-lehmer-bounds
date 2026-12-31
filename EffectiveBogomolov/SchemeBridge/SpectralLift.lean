import SchemeBridge.PointBands

/-! Simultaneous integral endomorphism approximations of the spectral
projectors, with normalized point-height bounds. -/
open Bogomolov NumberField Set Module
noncomputable section
namespace SchemeBridge
variable {A I F : Type*} [AddCommGroup A] [Fintype I] [DecidableEq I] [Field F]
    [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F] {P : A → I → F}
    {K : IntermediateField ℚ F} {m : ℕ}
    (D : ProjectiveMetricModel P K m) (H : PolarizedModel P)
    {S : Set A} (hs : IntegralProper P S)

open Filter Topology
variable (w : InfinitePlace K)

structure SpectralLift (i : Fin (2*ambientDim P)) where
  scale : ℕ → ℕ
  positive : ∀ k, 0 < scale k
  op : ℕ → geoEndRing H
  value : ℕ → ℝ → ℝ
  interior : ∀ k j, value k (meanSpectrum D H hs w j) ∈ Set.Ioo (0:ℝ) 1
  tendsto : ∀ j, Tendsto (fun k => value k (meanSpectrum D H hs w j)) atTop
    (𝓝 (if meanSpectrum D H hs w j = meanSpectrum D H hs w i then (1:ℝ) else 0))
  action : ∀ k v j, D.realRepresentation H v (op k) ((D.sample H hs v).b j) =
    ((scale k:ℝ)*value k (meanSpectrum D H hs w j)) • (D.sample H hs v).b j

theorem spectral_lift_exists (i : Fin (2*ambientDim P)) :
    Nonempty (SpectralLift D H hs w i) := by
  obtain ⟨n,u,hn,hu⟩ := common_algebraic_mean D H hs w
  let q := meanSpectrum D H hs w
  obtain ⟨N,c,a,_,_,hi,hc⟩ := rational_spectral_approx q i
  choose d Z hd hZ using fun k => lift_spectral_actions q (fun v => (D.sample H hs v).b)
    (common_frame D H hs w) hn hu (a k)
  exact ⟨⟨d,hd,Z,fun k t => (polyOf (castVector (a k))).eval t,hi,hc,hZ⟩⟩

def spectralLift (i : Fin (2*ambientDim P)) := Classical.choice (spectral_lift_exists D H hs w i)

variable {D H hs w} {i : Fin (2*ambientDim P)} (R : SpectralLift D H hs w i)

theorem SpectralLift.dominated (k : ℕ) (x : A) :
    canonical P 1 ((R.op k).val x) ≤ (R.scale k : ℝ)^2 * canonical P 1 x := by
  apply spectral_height_bound D H hs w w (R.op k) (R.value k) (R.scale k) _ (R.action k w)
  exact fun j => pow_le_one₀ (R.interior k j).1.le (R.interior k j).2.le

theorem SpectralLift.point_limit (x : A) :
    ∃ a : ℝ, a ∈ Icc (0:ℝ) (canonical P 1 x) ∧
      Tendsto (fun k => canonical P 1 ((R.op k).val x) / (R.scale k:ℝ)^2) atTop (𝓝 a) := by
  obtain ⟨L,hL,h₀,hb⟩ := point_functional_bands D H hs w w x
  have ht := spectral_gram_limit (D.sample H hs w).b L
    (T := fun k => D.realRepresentation H w (R.op k)) (fun k => R.scale k)
    (fun k j => R.value k (meanSpectrum D H hs w j))
    (fun k => Nat.cast_ne_zero.mpr (R.positive k).ne') (fun k => R.action k w) R.tendsto
  simp only [hL] at ht
  refine ⟨_,⟨hb i,le_of_tendsto ht ?_⟩,ht⟩
  filter_upwards with k
  exact (div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr (R.positive k)))).mpr
    ((R.dominated k x).trans_eq (mul_comm _ _))

end SchemeBridge
end

