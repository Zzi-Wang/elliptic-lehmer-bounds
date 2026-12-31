import Bogomolov.ProductJacobian

/-! Smooth patches in the product of Euclidean spaces. -/

open Set Filter Topology Matrix MeasureTheory Module
open scoped RealInnerProductSpace ENNReal
namespace Bogomolov
noncomputable section

variable {W E F κ : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F]

variable {f g : W → E} {s t : Set W}

def pairSet {X : Type*} (u v : Set X) : Set (planePair X) := WithLp.ofLp ⁻¹' (u ×ˢ v)

omit [NormedAddCommGroup W] [InnerProductSpace ℝ W] in
theorem pairSet_image : pairUp f g '' pairSet s t = pairSet (f '' s) (g '' t) := by
  ext z
  constructor
  · rintro ⟨w,⟨hx,hy⟩,rfl⟩
    exact ⟨⟨_,hx,rfl⟩,⟨_,hy,rfl⟩⟩
  · rintro ⟨⟨x,hx,hx'⟩,⟨y,hy,hy'⟩⟩
    refine ⟨WithLp.toLp 2 (x,y),⟨hx,hy⟩,?_⟩
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ E E).injective (Prod.ext hx' hy')

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem pairSet_injective (hf : InjOn f s) (hg : InjOn g t) :
    InjOn (pairUp f g) (pairSet s t) := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ h
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ W W).injective
    (Prod.ext (hf hx hy (congrArg (fun z => z.ofLp.1) h))
      (hg hx' hy' (congrArg (fun z => z.ofLp.2) h)))

variable {z : planePair W}
    (hf : ContDiffAt ℝ 1 f z.ofLp.1) (hg : ContDiffAt ℝ 1 g z.ofLp.2)

include hf hg in
theorem pairSet_smooth : ContDiffAt ℝ 1 (pairUp f g) z := by
  let a := WithLp.prodContinuousLinearEquiv 2 ℝ W W
  let b := (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm
  have h : ContDiffAt ℝ 1 (Prod.map f g) (a z) := hf.prodMap' hg
  exact b.contDiff.contDiffAt.comp z (h.comp z a.contDiff.contDiffAt)

include hf hg in
theorem pairSet_deriv :
    fderiv ℝ (pairUp f g) z = pairLinear (fderiv ℝ f z.ofLp.1) (fderiv ℝ g z.ofLp.2) := by
  let a := WithLp.prodContinuousLinearEquiv 2 ℝ W W
  let b := (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm
  have h := (hf.differentiableAt one_ne_zero).hasFDerivAt.prodMap (p := z.ofLp)
    (hg.differentiableAt one_ne_zero).hasFDerivAt
  exact (b.hasFDerivAt.comp z (h.comp z a.hasFDerivAt)).fderiv

theorem pairSet_measurable {X : Type*} [MeasurableSpace X] {u v : Set X}
    (hu : MeasurableSet u) (hv : MeasurableSet v) : MeasurableSet (pairSet u v) :=
  (hu.prod hv).preimage (MeasurableEquiv.toLp 2 (X × X)).symm.measurable

theorem pairSet_dim [FiniteDimensional ℝ W] {n : ℕ} (hn : finrank ℝ W = n) :
    finrank ℝ (planePair W) = 2*n := by
  rw [(WithLp.linearEquiv 2 ℝ (W × W)).finrank_eq,Module.finrank_prod,hn,two_mul]

end
end Bogomolov
