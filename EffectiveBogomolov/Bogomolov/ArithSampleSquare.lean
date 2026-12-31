import Bogomolov.ArithSampleIndex

/-! The symmetric pairing of two presentations, on their real coefficient
plane. The product formula gives a trilinear form on split classes. -/
namespace Bogomolov
open Set
noncomputable section

def planeIntersection (p q x y z : ℝ) : SectionPairing (ℝ × ℝ) where
  degree := {
    toFun := fun a => a.1*p + a.2*q
    map_add' := fun _ _ => by simp only [Prod.fst_add,Prod.snd_add];ring
    map_smul' := fun _ _ => by
      simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]
      ring }
  ar := LinearMap.mk₂ ℝ
    (fun a b : ℝ × ℝ => a.1*b.1*x + (a.1*b.2+a.2*b.1)*y + a.2*b.2*z)
    (fun _ _ _ => by simp only [Prod.fst_add,Prod.snd_add];ring)
    (fun _ _ _ => by simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring)
    (fun _ _ _ => by simp only [Prod.fst_add,Prod.snd_add];ring)
    (fun _ _ _ => by simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring)
  sym := fun _ _ => by rw [LinearMap.mk₂_apply,LinearMap.mk₂_apply];ring

theorem planeIntersection_square (p q x y z : ℝ) (a : ℝ × ℝ) :
    (planeIntersection p q x y z).ar a a = a.1^2*x + 2*a.1*a.2*y + a.2^2*z := by
  simp only [planeIntersection,LinearMap.mk₂_apply]
  ring

theorem planeIntersection_basis (p q x y z : ℝ) :
    let D := planeIntersection p q x y z
    D.degree (1,0) = p ∧ D.degree (0,1) = q ∧ D.ar (1,0) (1,0) = x ∧
      D.ar (1,0) (0,1) = y ∧ D.ar (0,1) (0,1) = z := by
  simp [planeIntersection]

variable {X A B I J F : Type*} [Field F] [Fintype I] [Fintype J]
    [AddCommGroup A] [AddCommGroup B] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    {P : A → I → F} {Q : B → J → F} {u : X → A} {v : X → B}

def samplePairing (P : A → I → F) (Q : B → J → F) (u : X → A) (v : X → B) :=
  planeIntersection (projectiveDegree (P ∘ u) univ) (projectiveDegree (Q ∘ v) univ)
    (sampleVolume P u) (sampleMixed P Q u v) (sampleVolume Q v)

theorem samplePairing_sum :
    (samplePairing P Q u v).ar (1,1) (1,1) =
      sampleVolume (segreProduct P Q) (fun x => (u x,v x)) := by
  rw [samplePairing,planeIntersection_square]
  unfold sampleMixed
  ring

variable [IsAlgClosed F]

theorem samplePairing_index (H : KummerPresentation P) (G : KummerPresentation Q)
    (hu : CurveSeries (P ∘ u)) (hv : CurveSeries (Q ∘ v))
    (hw : CurveSeries (diagonalSeries (P ∘ u) (Q ∘ v))) :
    (samplePairing P Q u v).Index := by
  intro a ha
  rw [samplePairing,planeIntersection_square]
  exact sample_volume_primitive H G hu hv hw ha

theorem samplePairing_positive (H : KummerPresentation P) (G : KummerPresentation Q)
    (hu : CurveSeries (P ∘ u)) (hv : CurveSeries (Q ∘ v))
    (hw : CurveSeries (diagonalSeries (P ∘ u) (Q ∘ v)))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (samplePairing P Q u v).positive (a,b) := by
  have h₁ := projectiveDegree_pos (P ∘ u) (fun _ => H.nonzero _) hu.integral.1
  have h₂ := projectiveDegree_pos (Q ∘ v) (fun _ => G.nonzero _) hv.integral.1
  have hx : 0 ≤ sampleVolume P u := by
    rw [sampleVolume]
    exact mul_nonneg (by positivity) (H.sample_nonneg hu)
  have hz : 0 ≤ sampleVolume Q v := by
    rw [sampleVolume]
    exact mul_nonneg (by positivity) (G.sample_nonneg hv)
  by_cases h : (a,b) = (0:ℝ × ℝ)
  · exact Or.inl h
  refine Or.inr ⟨?_,?_⟩
  · change 0 < a * (projectiveDegree (P ∘ u) univ:ℝ) + b * projectiveDegree (Q ∘ v) univ
    rcases ha.eq_or_lt with ha|ha
    · have h' : 0 < b := hb.lt_of_ne (fun hb => h (Prod.ext ha.symm hb.symm))
      positivity
    · positivity
  · have hy := sampleMixed_nonneg H G hu hv hw
    rw [samplePairing,planeIntersection_square]
    dsimp only
    positivity

theorem samplePairing_square_index (H : KummerPresentation P) (G : KummerPresentation Q)
    (hu : CurveSeries (P ∘ u)) (hv : CurveSeries (Q ∘ v))
    (hw : CurveSeries (diagonalSeries (P ∘ u) (Q ∘ v))) {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hn : ((a,b),(c,d)) ≠ (0:(ℝ × ℝ) × (ℝ × ℝ))) :
    ((samplePairing P Q u v).square (samplePairing_index H G hu hv hw)).IndexAt
      ((a,b),(c,d)) :=
  (samplePairing P Q u v).square_index _ ⟨samplePairing_positive H G hu hv hw ha hb,
    samplePairing_positive H G hu hv hw hc hd⟩ hn

end
end Bogomolov
