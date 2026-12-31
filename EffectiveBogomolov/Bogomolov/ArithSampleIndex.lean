import Bogomolov.ArithCurveFamily
import Bogomolov.MetricProduct

/-! Arithmetic index on a curve mapping to two polarized groups. The
mixed term comes from their actual product presentation. -/
namespace Bogomolov
open Set Filter Topology
noncomputable section

variable {X A B I J F : Type*} [Field F]
    [AddCommGroup A] [AddCommGroup B] {P : A → I → F} {Q : B → J → F}
    {u : X → A} {v : X → B}

def curveSwap (I J : Type*) : ((I × I) × (J × J)) ≃ ((I × J) × (I × J)) :=
  ⟨metricSwap,metricUnswap,fun _ => rfl,fun _ => rfl⟩

theorem sampleGraph_swap (P : A → I → F) (Q : B → J → F)
    (u : X → A) (v : X → B) (k : ℕ) (x : X) (i : (I × I) × (J × J)) :
    diagonalSeries (sampleGraph P u k) (sampleGraph Q v k) x i =
      sampleGraph (segreProduct P Q) (fun y => (u y,v y)) k x (curveSwap I J i) :=
  (congrFun (segreProduct_swap P Q (u x,v x)
    ((2^k:ℕ) • u x,(2^k:ℕ) • v x)) i).symm

variable [Fintype I] [Fintype J] [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F]

def sampleMixed (P : A → I → F) (Q : B → J → F) (u : X → A) (v : X → B) :=
  (sampleVolume (segreProduct P Q) (fun x => (u x,v x)) -
    sampleVolume P u - sampleVolume Q v) / 2

theorem sample_stage_index (H : KummerPresentation P) (G : KummerPresentation Q)
    (hu : CurveSeries (P ∘ u)) (hv : CurveSeries (Q ∘ v))
    (hw : CurveSeries (diagonalSeries (P ∘ u) (Q ∘ v))) (k : ℕ) :
    2 * ((projectiveDegree (P ∘ u) univ:ℝ) + projectiveDegree (Q ∘ v) univ) *
      (curveSlope (sampleGraph P u k) + curveSlope (sampleGraph Q v k)) ≤
    2 * (projectiveDegree (diagonalSeries (P ∘ u) (Q ∘ v)) univ:ℝ) *
      curveSlope (sampleGraph (segreProduct P Q) (fun x => (u x,v x)) k) := by
  let w := fun x => (u x,v x)
  let R := segreProduct P Q
  let J₀ := H.productModel G
  have hw' : CurveSeries (R ∘ w) := hw
  obtain ⟨hs,hD⟩ := J₀.sample_series hw' k
  have hne := J₀.sample_nonzero w k
  have he := sampleGraph_swap P Q u v k
  have hc := (hs.reindex (curveSwap I J) he hne).1
  have h := curveVolume_mixed (H.sample_nonzero u k) (G.sample_nonzero v k)
    hc.integral (H.sample_series hu k).1.dim (G.sample_series hv k).1.dim hc.dim
  rw [(H.sample_series hu k).2,(G.sample_series hv k).2,
    hs.volume_reindex (curveSwap I J) he hne,curveVolume,hD] at h
  have hp : 0 < ((1+4^k:ℕ):ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hp
  push_cast at h ⊢
  change (1+(4:ℝ)^k) * _ ≤ (1+(4:ℝ)^k) *
    (2 * (projectiveDegree (R ∘ w) univ:ℝ) * curveSlope (sampleGraph R w k))
  linarith

theorem sample_mixed_lower (H : KummerPresentation P) (G : KummerPresentation Q)
    (hu : CurveSeries (P ∘ u)) (hv : CurveSeries (Q ∘ v))
    (hw : CurveSeries (diagonalSeries (P ∘ u) (Q ∘ v))) :
    2 * ((projectiveDegree (P ∘ u) univ:ℝ) + projectiveDegree (Q ∘ v) univ) *
      (sampleSlope P u + sampleSlope Q v) ≤
      sampleVolume (segreProduct P Q) (fun x => (u x,v x)) := by
  let R := segreProduct P Q
  let w := fun x => (u x,v x)
  have hw' : CurveSeries (R ∘ w) := hw
  have h₁ := ((H.sample_limit hu).add (G.sample_limit hv)).const_mul
    (2 * ((projectiveDegree (P ∘ u) univ:ℝ) + projectiveDegree (Q ∘ v) univ))
  have h₂ := ((H.productModel G).sample_limit hw').const_mul (2 * (projectiveDegree (R ∘ w) univ:ℝ))
  apply le_of_tendsto_of_tendsto h₁ h₂
  filter_upwards with k
  rw [← mul_add,mul_left_comm,mul_left_comm (2 * (projectiveDegree (R ∘ w) univ:ℝ))]
  exact mul_le_mul_of_nonneg_left (sample_stage_index H G hu hv hw k) (by positivity)


theorem sample_volume_index (H : KummerPresentation P) (G : KummerPresentation Q)
    (hu : CurveSeries (P ∘ u)) (hv : CurveSeries (Q ∘ v))
    (hw : CurveSeries (diagonalSeries (P ∘ u) (Q ∘ v))) :
    (projectiveDegree (Q ∘ v) univ:ℝ)^2 * sampleVolume P u +
      (projectiveDegree (P ∘ u) univ:ℝ)^2 * sampleVolume Q v ≤
      2 * (projectiveDegree (P ∘ u) univ:ℝ) * projectiveDegree (Q ∘ v) univ *
        sampleMixed P Q u v := by
  have h := sample_mixed_lower H G hu hv hw
  have h₁ := projectiveDegree_pos (P ∘ u) (fun _ => H.nonzero _) hu.integral.1
  have h₂ := projectiveDegree_pos (Q ∘ v) (fun _ => G.nonzero _) hv.integral.1
  have h₃ := mul_le_mul_of_nonneg_left h
    (show 0 ≤ (projectiveDegree (P ∘ u) univ:ℝ) * projectiveDegree (Q ∘ v) univ by positivity)
  unfold sampleMixed sampleVolume
  unfold sampleVolume at h₃
  linarith

theorem sample_volume_primitive (H : KummerPresentation P) (G : KummerPresentation Q)
    (hu : CurveSeries (P ∘ u)) (hv : CurveSeries (Q ∘ v))
    (hw : CurveSeries (diagonalSeries (P ∘ u) (Q ∘ v)))
    {a b : ℝ} (hab : a * (projectiveDegree (P ∘ u) univ:ℝ) +
      b * projectiveDegree (Q ∘ v) univ = 0) :
    a^2 * sampleVolume P u + 2*a*b * sampleMixed P Q u v + b^2 * sampleVolume Q v ≤ 0 := by
  have h := sample_volume_index H G hu hv hw
  have hj : 0 < (projectiveDegree (P ∘ u) univ:ℝ) := by
    exact_mod_cast projectiveDegree_pos (P ∘ u) (fun _ => H.nonzero _) hu.integral.1
  apply le_of_mul_le_mul_left _ (pow_pos hj 2)
  rw [mul_zero]
  have h₁ := mul_le_mul_of_nonneg_left h (sq_nonneg b)
  have h₂ := congrArg (fun x : ℝ => x ^ 2 * sampleVolume P u)
    (add_eq_zero_iff_eq_neg.mp hab)
  have h₃ := congrArg (fun x : ℝ => x * 2*b*projectiveDegree (P ∘ u) univ*
    sampleMixed P Q u v) hab
  linarith

theorem sampleMixed_nonneg (H : KummerPresentation P) (G : KummerPresentation Q)
    (hu : CurveSeries (P ∘ u)) (hv : CurveSeries (Q ∘ v))
    (hw : CurveSeries (diagonalSeries (P ∘ u) (Q ∘ v))) :
    0 ≤ sampleMixed P Q u v := by
  have h := sample_mixed_lower H G hu hv hw
  have h₁ : 0 < (projectiveDegree (P ∘ u) univ:ℝ) := by
    exact_mod_cast projectiveDegree_pos (P ∘ u) (fun _ => H.nonzero _) hu.integral.1
  have h₂ : 0 < (projectiveDegree (Q ∘ v) univ:ℝ) := by
    exact_mod_cast projectiveDegree_pos (Q ∘ v) (fun _ => G.nonzero _) hv.integral.1
  unfold sampleMixed sampleVolume
  unfold sampleVolume at h
  linarith [mul_nonneg h₁.le (G.sample_nonneg hv),mul_nonneg h₂.le (H.sample_nonneg hu)]

end
end Bogomolov
