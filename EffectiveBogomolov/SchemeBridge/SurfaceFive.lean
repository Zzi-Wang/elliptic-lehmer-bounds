import SchemeBridge.SurfaceDegree
import SchemeBridge.ArithWeighted

/-! The five surface degrees occurring in the relative arithmetic
index estimate, including both mixed terms. -/

open Bogomolov Set Module NumberField
open scoped Pointwise
noncomputable section
namespace SchemeBridge

variable {A I F : Type*} [AddCommGroup A] [Fintype I] [DecidableEq I] [Field F]
    [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F] {P : A → I → F}
    {K : IntermediateField ℚ F} {m : ℕ}
    (D : ProjectiveMetricModel P K m) (H : PolarizedModel P)
    {S T : Set A} (ht : IntegralProper P T)

theorem surface_five (hd : dimension P T = 1)
    (w : InfinitePlace K) (u v : geoEndRing H) (W : SquareWeights) (σ : Bool) (k : ℕ) :
    SurfaceGramDegrees (squareLeft H u W σ k) (squareRight H u W k)
      (squareCutFamily H v W σ k) (T ×ˢ T) W σ (graphScale k * projectiveDegree P T)
      (D.sampleMean H ht w) (polarizationGram (D.realRepresentation H w u))
      (polarizationGram (D.realRepresentation H w v)) := by
  let B := geoExtension (archFiberEmbedding w)
  let e := D.archAxes H w
  obtain ⟨ha,hb⟩ := surfaceEnd_rows B H e u k σ W.a W.p W.q W.hp W.hq
  obtain ⟨hc,_⟩ := surfaceEnd_rows B H e v k σ W.b W.l W.l W.hl W.hl
  have h₁ := surface_degree B H e _ (D.arch_doubling H w) (D.archAxes_inner H w)
    (D.archAxes_hermitian H w) ht hd ha
  have h₂ := surface_degree B H e _ (D.arch_doubling H w) (D.archAxes_inner H w)
    (D.archAxes_hermitian H w) ht hd hb
  have h₃ := surface_degree B H e _ (D.arch_doubling H w) (D.archAxes_inner H w)
    (D.archAxes_hermitian H w) ht hd hc
  have h₄ := surface_degree B H e _ (D.arch_doubling H w) (D.archAxes_inner H w)
    (D.archAxes_hermitian H w) ht hd (ha.add hc)
  have h₅ := surface_degree B H e _ (D.arch_doubling H w) (D.archAxes_inner H w)
    (D.archAxes_hermitian H w) ht hd (hb.add hc)
  rw [zero_add] at h₅
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

include ht in
theorem surface_degrees (hs : IntegralProper P S)
    {r k l : ℕ} (hr : dimension P S = 1+r)
    (hf : ProjectiveFlag (orbitPair P k) S T r l) (hd : dimension P T = 1)
    (w : InfinitePlace K) (u v : geoEndRing H) (W : SquareWeights) (σ : Bool) :
    D.surfaceDegrees H hs w u v W σ k T :=
  arith_surface_transfer (D := D) (H := H) (hs := hs) ht hr hf w u v W σ
    (surface_five D H ht hd w u v W σ k)

end SchemeBridge
end
