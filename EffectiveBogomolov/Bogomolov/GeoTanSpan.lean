import Bogomolov.GeoTanCone

/-! Tangent generation on transverse subvarieties. A single tuple of
points from any Zariski dense subset of S suffices for all tangent
directions at once. The only field restriction is characteristic zero. -/
namespace Bogomolov
open Filter MvPolynomial Set
open scoped Pointwise
noncomputable section
variable {I A F : Type*} [Field F] [AddCommGroup A] {P : A → I → F} {S T : Set A}

theorem geo_closure_map₂ {B : Type*} [TopologicalSpace B]
    (f : B → B → B) (hf : ∀ x, Continuous (f x)) (hg : ∀ y, Continuous (fun x => f x y))
    {u v s t : Set B} (hs : s ⊆ closure u) (ht : t ⊆ closure v) :
    image2 f s t ⊆ closure (image2 f u v) := by
  rintro _ ⟨x,hx,y,hy,rfl⟩
  have h₁ (a : B) (ha : a ∈ u) : f a y ∈ closure (image2 f u v) := by
    have he : f a '' v ⊆ image2 f u v := by
      rintro _ ⟨b,hb,rfl⟩
      exact ⟨a,ha,b,hb,rfl⟩
    exact closure_mono he (image_closure_subset_closure_image (hf a) ⟨y,ht hy,rfl⟩)
  have h₂ : (fun a => f a y) '' u ⊆ closure (image2 f u v) := by
    rintro _ ⟨a,ha,rfl⟩
    exact h₁ a ha
  exact closure_minimal h₂ isClosed_closure
    (image_closure_subset_closure_image (hg y) ⟨x,hs hx,rfl⟩)

theorem geo_sums_closure (H : KummerPresentation P) (ht : S ⊆ @closure A (zariski P) T)
    (n : ℕ) : sums S n ⊆ @closure A (zariski P) (sums T n) := by
  let _ := zariski P
  let _ := zariski (segreSquare P)
  induction n with
  | zero => exact subset_closure (s := ({0} : Set A))
  | succ n ih =>
    exact geo_closure_map₂ (· + ·) (fun a => by simp_rw [add_comm a]; exact H.translate a)
      H.translate ih (geo_closure_map₂ (· - ·)
        (fun a => (segre_snd H.nonzero).comp (H.sum_diff.comp (segre_slice_first P a)))
        (fun a => (segre_snd H.nonzero).comp (H.sum_diff.comp (segre_slice_second P a))) ht ht)

/-- Simultaneous surjectivity of the differential of the sum of differences
in translation-invariant projective coordinates. -/
def SpanningTuple {J : Type*} [Fintype J] (H : KummerPresentation P)
    (S : Set A) (x y : J → A) : Prop :=
  ∀ v, ConeJet P univ 0 v →
    ∃ p q : J → I → DualNumber F,
     (∀ i, ConeJet P S (x i) (p i)) ∧ (∀ i, ConeJet P S (y i) (q i)) ∧
     normJet (H.entry 0) v = ∑ i, (velocity H (x i) (p i) - velocity H (y i) (q i))

variable [Fintype I] [CharZero F] (H : PolarizedModel P)

theorem geo_spanning_tuple (hS : IntegralProper P S) (htr : transverse P S)
    (ht : T ⊆ S) (hd : S ⊆ @closure A (zariski P) T) :
    ∃ x y : Fin (ambientDim P) → A, (∀ i, x i ∈ T) ∧ (∀ i, y i ∈ T) ∧
      SpanningTuple H.toKummerPresentation S x y := by
  classical
  let _ := zariski P
  let J := Fin (ambientDim P)
  let Y := J → T × T
  let x (z : Y) (i : J) := (z i).1.val
  let y (z : Y) (i : J) := (z i).2.val
  let f (z : Y) := ∑ i, (x z i - y z i)
  have hD : Dense (range f) := by
    have he : sums T (ambientDim P) = range f := sums_representation T _
    rw [← he]
    exact fun a => closure_minimal (geo_sums_closure H.toKummerPresentation hd _)
      isClosed_closure (sums_dense H hS htr a)
  by_contra hyp
  have hbad (z : Y) : ¬ SpanningTuple H.toKummerPresentation S (x z) (y z) :=
    fun h => hyp ⟨_,_,fun i => (z i).1.prop,fun i => (z i).2.prop,h⟩
  unfold SpanningTuple at hbad
  push Not at hbad
  choose v hv hneq using hbad
  obtain ⟨l,s,he⟩ := geo_velocity_lift H.toKummerPresentation H.integral hD hv
  let p (i : J) (z : Y × F) := x z.1 i
  let q (i : J) (z : Y × F) := y z.1 i
  have hp : ∀ᶠ z in (l : Filter (Y × F)), ∀ i,
      ConeJet P S (p i z) (s.vector (P ∘ p i) z) :=
    eventually_all.mpr fun i => s.jet P (p i) (fun z => ht (z.1 i).1.prop)
  have hq : ∀ᶠ z in (l : Filter (Y × F)), ∀ i,
      ConeJet P S (q i z) (s.vector (P ∘ q i) z) :=
    eventually_all.mpr fun i => s.jet P (q i) (fun z => ht (z.1 i).2.prop)
  obtain ⟨z,hp',hq',he',hs⟩ :=
    (hp.and (hq.and (he.and (s.speed_difference_sum H.toKummerPresentation p q)))).exists
  exact hneq z.1 (fun i => s.vector (P ∘ p i) z) (fun i => s.vector (P ∘ q i) z)
    hp' hq' (he'.symm.trans hs)

def geoDirections (K : KummerPresentation P) (S T : Set A) : Set (I → F) :=
  {a | ∃ x ∈ T, ∃ v, ConeJet P S x v ∧ a = velocity K x v}

theorem transverse_velocity_span (hS : IntegralProper P S) (htr : transverse P S)
    (ht : T ⊆ S) (hd : S ⊆ @closure A (zariski P) T) {v : I → DualNumber F}
    (hv : ConeJet P univ 0 v) :
    normJet (H.entry 0) v ∈ Submodule.span F (geoDirections H.toKummerPresentation S T) := by
  obtain ⟨x,y,hx,hy,h⟩ := geo_spanning_tuple H hS htr ht hd
  obtain ⟨p,q,hp,hq,he⟩ := h v hv
  rw [he]
  refine Submodule.sum_mem _ fun i _ => Submodule.sub_mem _ ?_ ?_
  · exact Submodule.subset_span ⟨_,hx i,_,hp i,rfl⟩
  · exact Submodule.subset_span ⟨_,hy i,_,hq i,rfl⟩

end
end Bogomolov
