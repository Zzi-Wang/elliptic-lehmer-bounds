import Bogomolov.SurfaceLinear

/-! Concrete joint presentations with both signs and arbitrary
numbers of split factors. -/
open Set Module MeasureTheory LinearMap
open scoped RealInnerProductSpace Pointwise
namespace Bogomolov
noncomputable section

variable {I A B F E : Type*} [Field F] [Fintype I] [DecidableEq I]
    [AddCommGroup A] [AddCommGroup B] {P : A → I → F} {R : B → I → ℂ}
    (H : PolarizedModel P) (G : PolarizedModel R)
    (f : A →+ B)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : geoLie G.toKummerPresentation ≃ₗ[ℝ] E)

variable {u : A →+ A} {v : B →+ B} {U : Module.End ℝ E}
    (hf : ∀ x, v (f x) = f (u x))
    (hv : ∃ m, RegularSeries R (R ∘ v) m)
    (hU : ∀ x, geoUniform G e (U x) = v (geoUniform G e x))

include hf in
theorem jointMap_natural (k : ℕ) (σ : Bool) (a d r : ℕ)
    (j : MetricJointIndex a d r) (x : A × A) :
    metricJointMap k v σ a d r j (f x.1,f x.2) =
      f (metricJointMap k u σ a d r j x) := by
  rcases j with ⟨j,_|_⟩
  · exact metricSlotMap_natural f hf σ a d r j x
  · change (2^k:ℕ) • metricSlotMap v σ _ _ _ j (f x.1,f x.2) =
      f ((2^k:ℕ) • metricSlotMap u σ _ _ _ j x)
    rw [metricSlotMap_natural f hf,map_nsmul]

include hU in
omit [FiniteDimensional ℝ E] in
theorem jointMap_uniform (k : ℕ) (σ : Bool) (a d r : ℕ)
    (j : MetricJointIndex a d r) (x : planePair E) :
    geoUniform G e (metricJointLin k U σ a d r j x) =
      metricJointMap k v σ a d r j (geoUniform G.squareModel (squareAxes G e) x) := by
  have h : metricJointLin k U σ a d r j x =
      metricJointMap k U.toAddMonoidHom σ a d r j x.ofLp := by
    rcases j with ⟨j,_|_⟩
    · exact metricSlotLin_apply U σ a d r j x
    · exact congrArg ((2^k:ℕ) • ·) (metricSlotLin_apply U σ a d r j x)
  rw [h,squareUniform]
  exact (jointMap_natural (geoUniform G e) (u := U.toAddMonoidHom)
    (v := v) (fun y => (hU y).symm) k σ a d r j x.ofLp).symm

include hf hv hU in
theorem jointMap_rows (k : ℕ) (σ : Bool) (a d r : ℕ) (hr : 0 < r) :
    SurfaceRows H G f e k
      (a • (H.orbitEnd k u).signed σ + d • (H.orbitEnd k u).split +
        r • (H.orbitFamily k).split)
      (arithPadded (adjoint U * U) (a+d) r) (arithSigned σ (adjoint U * U) a) := by
  obtain ⟨m,h⟩ := hv
  let i : Fin r := ⟨0,hr⟩
  exact ⟨MetricJointIndex a d r,inferInstance,inferInstance,
    metricJointMap k u σ a d r,metricJointMap k v σ a d r,metricJointLin k U σ a d r,
    metricJointMap_sections H _ _ _ _ _ _,jointMap_natural f hf k σ a d r,
    metricJointMap_regular G.toKummerPresentation h _ _ _ _ _,
    ⟨(.inr (.inr (i,true)),false),(.inr (.inr (i,false)),false),by simp,rfl,rfl⟩,
    jointMap_uniform G e hU _ _ _ _ _,jointLin_gram k U σ a d r⟩


include hf hv hU in
theorem jointMap_signed (k : ℕ) (σ : Bool) (a r : ℕ) (hr : 0 < r) :
    SurfaceRows H G f e k (signedFamily (H.orbitFamily k) (H.orbitEnd k u) σ a r)
      (arithPadded (adjoint U * U) a r) (arithSigned σ (adjoint U * U) a) := by
  simpa only [zero_smul,add_zero,signedFamily] using jointMap_rows H G f e hf hv hU k σ a 0 r hr

include hf hv hU in
theorem jointMap_split (k : ℕ) (a r : ℕ) (hr : 0 < r) :
    SurfaceRows H G f e k (splitFamily (H.orbitFamily k) (H.orbitEnd k u) a r)
      (arithPadded (adjoint U * U) a r) 0 := by
  simpa only [arithSigned,ite_true,Nat.cast_zero,zero_smul,zero_add,splitFamily] using
    jointMap_rows H G f e hf hv hU k true 0 a r hr

end
end Bogomolov
