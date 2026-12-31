import Bogomolov.GeoTanJacobian
import Bogomolov.GeoTanRegular

/-! The adjugate vector fields are tangent to the entire affine cone.
This is an ideal identity proved on a generic family of actual points.
It ensures that a local analytic solution of the selected equations
continues to satisfy every equation of the variety. -/
namespace Bogomolov
open Set Filter Module MvPolynomial
noncomputable section
variable {I F A : Type*} [Field F] [Fintype I] [DecidableEq I]
    {U : Ideal (MvPolynomial I F)} {p : I → F} {i : I} (N : GeoNormal U p i)

def GeoNormal.Stable : Prop :=
  ∀ v ∈ geoAffineTangent U p, ∀ f ∈ U, N.liftDeriv v f ∈ U

theorem GeoNormal.stable_of_rank [CharZero F] (hu : U.IsPrime)
    (hp : ∀ f ∈ U, eval p f = 0)
    {n : ℕ} {j : Fin n → I} (hj : IsTranscendenceBasis F (geoCoord U ∘ j))
    (hr : finrank F (geoAffineTangent U p) = n)
    {Y : Type*} {Q : Y → I → F} (hQ : ∀ y f, f ∈ U → eval (Q y) f = 0)
    (hd : ∀ f ∉ U, ∃ y, eval (Q y) f ≠ 0) : N.Stable := by
  obtain ⟨l,hl⟩ := geo_generic_filter hu hd
  have hr' := geo_generic_rank hu hQ hl hj
  have hn : N.jac ∉ U := by
    intro hm
    exact one_ne_zero (N.jac_initial.symm.trans (hp _ hm))
  intro v hv f hf
  by_contra hc
  obtain ⟨y,hy,he,hy'⟩ := ((hl _ hn).and (hr'.and (hl _ hc))).exists
  rw [Fintype.card_fin] at he
  obtain ⟨w,hw,hv'⟩ := (show v ∈ (geoAffineTangent U (Q y)).map (geoDPoly N.G (Q y)) by
    rw [N.tangent_range hy (he.trans hr.symm)]
    exact hv)
  exact hy' (by rw [N.liftDeriv_eval v _ _ hv',geoAffineTangent_iff.mp hw f hf,mul_zero])

variable [CharZero F] [IsAlgClosed F] {P : A → I → F} {S : Set A}

theorem geo_stable (hc : projectivelyClosed P) (hn : ∀ x, P x ≠ 0)
    (hs : @IsIrreducible _ (zariski P) S) (hS : @IsClosed _ (zariski P) S)
    {x : A} (hx : x ∈ geoRegular P S) (N : GeoNormal (locusIdeal P S) (P x) i) :
    N.Stable := by
  let _ := zariski P
  obtain ⟨j,hj⟩ := geo_cone_basis hc hn hs hS
  have hd : S ⊆ closure (range (Subtype.val : S → A)) := by
    rw [Subtype.range_coe]
    exact subset_closure
  exact N.stable_of_rank (locus_prime hs) (fun _ hf => locus_eval P hf hx.1)
    hj hx.2 (Q := fun y : S × F => y.2 • P y.1)
    (fun y => geo_scaled_point y.1.prop y.2) (geo_cone_dense hd)

end
end Bogomolov
