import Bogomolov.Heat

namespace Bogomolov
noncomputable section

/-- Weighted second-moment bound in the covariance argument. -/
theorem mean_sq {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i * x i)^2 ≤ ∑ i ∈ s, w i * x i ^2 := by
  let m := ∑ i ∈ s, w i * x i
  have hv : 0 ≤ ∑ i ∈ s, w i * (x i - m)^2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hf : ∀ i, w i * (x i - m)^2 =
      w i * x i^2 - w i * x i * (2*m) + w i * m^2 := fun i => by ring
  simp only [hf, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, mass] at hv
  change m^2 ≤ _
  change 0 ≤ _ - m * (2*m) + 1 * m^2 at hv
  linarith

/-- Fourth-power version of the covariance inequality of Section 3.
The three intersection estimates, including the negative sign in b, are inputs. -/
theorem covariance {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (mass : ∑ i ∈ s, w i = 1)
    {a b e D r C g u v μ A G : ℝ} (he : 0 ≤ e)
    (hD : 0 < D) (hr : 0 < r)
    (index : ∀ t : ℝ, a + 2*t*b - t^2*e ≤ 0)
    (ha : -a ≤ 18*C*g*u*v*D^2*μ)
    (hb : b = -(2*D^2/r^2)*(∑ i ∈ s, w i * x i ^2))
    (hen : e ≤ 2*g*v*D^2*A^2*G^2) :
    (∑ i ∈ s, w i * x i)^4 ≤ 9*g^2*r^4*C*u*v^2*μ*A^2*G^2 := by
  have han : 0 ≤ -a := by have h := index 0; linarith
  have hz := (quadratic index he).trans (mul_le_mul ha hen he (han.trans ha))
  rw [hb, mul_pow, neg_sq] at hz
  have hav := pow_le_pow_left₀ (sq_nonneg _) (mean_sq s w x hw mass) 2
  rw [← pow_mul] at hav
  apply hav.trans
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2*D^2/r^2)^2)
  apply hz.trans
  apply le_of_eq
  field_simp
  ring

/-- A continuous surjection whose nonempty open sets have images with
nonempty interior preserves density in both directions under pullback. -/
theorem dense_preimage_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : Y → X) (hf : Continuous f) (hs : Function.Surjective f)
    (ho : ∀ U : Set Y, IsOpen U → U.Nonempty → (interior (f '' U)).Nonempty)
    (S : Set X) : Dense (f ⁻¹' S) ↔ Dense S := by
  constructor
  · intro h
    exact (hs.denseRange.dense_image hf h).mono (Set.image_preimage_subset f S)
  · intro h
    apply dense_iff_inter_open.mpr
    intro U hU hu
    obtain ⟨x, hx, hxS⟩ := dense_iff_inter_open.mp h _ isOpen_interior (ho U hU hu)
    obtain ⟨y, hy, rfl⟩ := interior_subset hx
    exact ⟨y, hy, hxS⟩

/-- Scaling of the infimum on a cover. No assertion of existence of an
isogeny or of its geometric and height properties is made here. -/
theorem essential_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] (f : Y → X) (hf : Continuous f) (hs : Function.Surjective f)
    (ho : ∀ U : Set Y, IsOpen U → U.Nonempty → (interior (f '' U)).Nonempty)
    (h : X → ℝ) (k : Y → ℝ) (n : ℝ) (hn : 0 < n)
    (pos : ∀ x, 0 ≤ h x) (scale : ∀ y, h (f y) = n^2 * k y)
    (hd : ∃ t : ℝ, Dense {x : X | h x ≤ t}) :
    essential k = essential h / n^2 := by
  have eq (t : ℝ) : Dense {y | k y ≤ t} ↔ Dense {x | h x ≤ n^2*t} := by
    rw [← dense_preimage_iff f hf hs ho]
    have heq : {y | k y ≤ t} = f ⁻¹' {x | h x ≤ n^2*t} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, scale, mul_le_mul_iff_right₀ (sq_pos_of_pos hn)]
    rw [heq]
  have bd : BddBelow {t : ℝ | Dense {x | h x ≤ t}} := by
    refine ⟨0, fun t ht => ?_⟩
    obtain ⟨x, hx⟩ := Dense.nonempty (show Dense {x | h x ≤ t} from ht)
    exact (pos x).trans hx
  have pull (t : ℝ) (ht : Dense {x | h x ≤ t}) : Dense {y | k y ≤ t/n^2} := by
    rw [eq, mul_div_cancel₀ _ (by positivity : n^2 ≠ 0)]
    exact ht
  have nonempty : ∃ t : ℝ, Dense {y | k y ≤ t} := ⟨_,pull hd.choose hd.choose_spec⟩
  have lb (t : ℝ) (ht : Dense {y | k y ≤ t}) : essential h / n^2 ≤ t := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact csInf_le bd ((eq t).mp ht)
  apply le_antisymm
  · rw [le_div_iff₀ (by positivity)]
    refine le_csInf hd (fun t ht => ?_)
    rw [← le_div_iff₀ (by positivity)]
    exact csInf_le (show BddBelow {u | Dense {y | k y ≤ u}} from
      ⟨_, fun u hu => lb u hu⟩) (pull t ht)
  · exact le_csInf nonempty (fun t ht => lb t ht)

end
end Bogomolov
