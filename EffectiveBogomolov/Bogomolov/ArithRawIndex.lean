import Bogomolov.ArithMetricGap
import Bogomolov.ArithLocalGaugeTest
import Bogomolov.HorizontalLimit

/-! The signed index estimate on the actual final cut, prior to any
limit. The local tests are stated with explicit determinant and
sup-norm bounds for all adjacent systems. -/
namespace Bogomolov
open Set Filter NumberField
open scoped Pointwise
noncomputable section
universe u v w

def SectionFamily.LineTests {Y F : Type*} [Field F] (A B : SectionFamily Y F)
    (S : Set Y) (N : ℕ) (target δ W : ℝ) : Prop :=
  ∀ i, i+2 ≤ 2*N →
    let P := A.line B N (i+2)
    let Q := A.line B N i
    ∃ L M : ℝ, target ≤ L+M ∧ |L| ≤ P.degree S*W ∧ |M| ≤ Q.degree S*W ∧
      ∃ T : LocalGaugeTest.{u,v,w} S P Q, T.estimates L M δ

variable {A I F : Type*} [Field F] [AddCommGroup A] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F] [Fintype I] [DecidableEq I]
    {P : A → I → F} {K : IntermediateField ℚ F} {d : ℕ}
    {S T : Set A} {U : Set (A × A)}
    (D : ProjectiveMetricModel P K d) (H : PolarizedModel P)
    (hs : IntegralProper P S) (v : InfinitePlace K)
    (u w : geoEndRing H) (W : SquareWeights)
    {k r m m' N : ℕ} {σ : Bool} {c c' target δ a x y Z : ℝ}

theorem square_cut_regular (σ : Bool) (k : ℕ) :
    let L := squareBase H w W σ k
    let X := squareLeft H u W σ k
    let Y := squareRight H u W k
    X.RegularOn L ∧ Y.RegularOn L ∧ X.Recovers L ∧ Y.Recovers L := by
  have hp := orbitPair_nonzero H.nonzero k
  have h₀ := H.orbitPair_signedRegular k
  obtain ⟨e,he⟩ := signedBase_inverse (N := H.orbitEnd k w.val) σ W.b W.l hp W.hl
  obtain ⟨f,hf⟩ := signedBase_regular σ W.b W.l (endFamily_regular H w k) h₀
  have ha := endFamily_regular H u k
  exact ⟨(signedFamily_regular hp σ W.a W.p ha h₀).compose he,
    (splitFamily_regular hp W.a W.q ha).compose he,
    (signedFamily_recovers (M := H.orbitEnd k u.val) hp σ W.a W.p W.hp).compose hf,
    (splitFamily_recovers (M := H.orbitEnd k u.val) hp W.a W.q W.hq).compose hf⟩

theorem square_cut_dimension (hf : ProjectiveFlag (orbitPair P k) S T r m)
    (hl : ProjectiveFlag (squareBase H w W σ k) (T ×ˢ T) U 1 m')
    (hd : dimension P S = 1+r) :
    dimension (squareBase H w W σ k) U = 1 := by
  have ht := (hf.degree (orbitPair_nonzero H.nonzero k)
    ((H.orbitPair_degree hf.start_integral.1 k).1.trans hd)).1
  have hL := signed_surface_dim (orbitPair_nonzero H.nonzero k) (endFamily_regular H w k)
    (H.orbitPair_signedRegular k) W.hl hf.integral ht hl.start_integral
  exact (hl.degree (squareBase_nonzero H w W σ k) (r := 1) hL).1

def arithRawIndex (r k m m' N : ℕ) (D ρ mass gap δ V t : ℝ) :=
  let Z := arithSurfaceScale r k m m' D
  (1+2*ρ)*V + 2*N*(Z*mass)*δ + 2*(Z*gap)*t

theorem ProjectiveMetricModel.raw_square_index
    (hf : ProjectiveFlag (orbitPair P k) S T r m)
    (hl : ProjectiveFlag (squareBase H w W σ k) (T ×ˢ T) U 1 m')
    (hd : dimension P S = 1+r) (h : D.surfaceDegrees H hs v u w W σ k T)
    (hx : 0 < x) (hy : 0 < y) (hn : 0 < N) (hδ : 0 ≤ δ)
    (hV : squareVolume H u W σ k U ≤ Z)
    (ht : (squareLeft H u W σ k).LineTests (squareRight H u W k) U N target δ a) :
    target ≤ arithRawIndex (1+r) k m m' N (projectiveDegree P S)
      (D.relativeGap H hs v u w W) (D.sumMass H hs v u w W)
      (D.degreeError H hs v u w W x y * W.productScale x y) δ Z a := by
  obtain ⟨ha,hb,hA,hB⟩ := square_cut_regular H u w W σ k
  obtain ⟨h₀,h₁⟩ := D.square_relative H hs v u w W hf hl hd h
  have h₂ := SectionFamily.relative_gauge_index ha hb hA hB (squareBase_nonzero H w W σ k)
    hl.integral (square_cut_dimension H w W hf hl hd) hn hδ h₀ h₁.le hV ht
  rw [D.square_mass H hs v u w W hf hl hd h,
    D.square_error H hs v u w W hf hl hd h hx hy] at h₂
  exact h₂

end
end Bogomolov
