import Bogomolov.CanonicalComparison
import Bogomolov.MetricFamilyArch
import Bogomolov.ArchPeriods
import Bogomolov.Plucker

/-! Point-height comparisons for families of endomorphisms. -/
open Filter Set Module NumberField
open scoped Topology
namespace Bogomolov
noncomputable section

variable {A I J F ι κ : Type*} [AddCommGroup A] [Field F] [IsAlgClosed F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] [Fintype I] [Fintype J] {P : A → I → F} {Q : A → J → F}

theorem canonical_compare_degree (H : PolarizedModel P) (G : PolarizedModel Q)
    {d e : ℕ} (hPQ : RegularSeries P Q d) (hQP : RegularSeries Q P e)
    (hr : 0 < ambientDim P) (hm : projectiveMixed P Q 1 ≤ projectiveDegree Q univ)
    (hd : projectiveDegree Q univ ≤ projectiveDegree P univ) (x : A) :
    canonical Q 1 x ≤ canonical P 1 x := by
  have hi := ((RegularSeries.refl P).diagonal hPQ).irreducible H.integral
  obtain ⟨c,hc⟩ := hQP.rational
  have hz := projectiveMixed_right H.nonzero G.nonzero hi hc
  exact canonical_le_of_mixed_degree H G.toKummerPresentation hPQ hr
    (hm.trans_eq hz.symm) ((projectiveDegree_pos _ G.nonzero G.integral.1).trans_eq hz.symm)
    (hz.trans_le hd) x

variable [Fintype ι] [DecidableEq ι]

theorem canonical_metric_family (H : KummerPresentation P) (u : ι → AddMonoid.End A) (x : A) :
    canonical (metricFamily P u) 1 x = ∑ i, canonical P 1 (u i x) := by
  have ht := tendsto_finsetSum Finset.univ fun i _ => H.limit 1 (u i x)
  have he : Tendsto (iterateHeight (fun y => absHeight (metricFamily P u y)) x)
      atTop (𝓝 (∑ i, canonical P 1 (u i x))) := by
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    have hh := absHeight_outer (fun i => P (u i ((2^n:ℕ) • x))) (fun _ => H.nonzero _)
    change _ = (1/4:ℝ)^n * absHeight (fun w : ι → I => ∏ i, P (u i ((2^n:ℕ) • x)) (w i))
    rw [hh,Finset.mul_sum]
    simp only [Nat.cast_one,div_one,map_nsmul]
  rw [canonical,Nat.cast_one,div_one,tate,he.limUnder_eq]

variable [DecidableEq I] [Fintype κ] [DecidableEq κ] (H : PolarizedModel P)
    (u : ι → geoEndRing H) (w : κ → geoEndRing H)
    (hu : ∃ i, u i = 1) (hw : ∃ j, w j = 1)

include hu hw in
theorem family_height_le (hg : 0 < ambientDim P)
    (hm : projectiveMixed (metricFamily P (fun i => (u i).val))
      (metricFamily P (fun j => (w j).val)) 1 ≤
        projectiveDegree (metricFamily P (fun j => (w j).val)) univ)
    (hd : projectiveDegree (metricFamily P (fun j => (w j).val)) univ ≤
      projectiveDegree (metricFamily P (fun i => (u i).val)) univ) (x : A) :
    ∑ j, canonical P 1 ((w j).val x) ≤ ∑ i, canonical P 1 ((u i).val x) := by
  obtain ⟨d,h⟩ := metricFamily_regular_pair H u w hu
  obtain ⟨e,h'⟩ := metricFamily_regular_pair H w u hw
  rw [← canonical_metric_family H.toKummerPresentation (fun i => (u i).val),
    ← canonical_metric_family H.toKummerPresentation (fun j => (w j).val)]
  exact canonical_compare_degree (metricFamilyModel H u hu) (metricFamilyModel H w hw)
    h h' (hg.trans_eq (metricFamily_model_dim H u hu).symm) hm hd x

end
end Bogomolov

