import Bogomolov.GeoTanRegular

/-! A coordinate projection with uniformly bounded inverse on a
complex plane. Successively choose a pivot attaining the supremum
norm and eliminate its coordinate. The constant depends only on the
dimension of the plane, including at planes close to rank jumps. -/
namespace Bogomolov
open Set Module
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J] {d : ℕ}

def geoSlice (V : Submodule ℂ (I → ℂ)) (i : I) :=
  V ⊓ LinearMap.ker (LinearMap.proj i : (I → ℂ) →ₗ[ℂ] ℂ)

theorem geo_slice_rank {V : Submodule ℂ (I → ℂ)} (hd : finrank ℂ V = d+1)
    {p : I → ℂ} (hp : p ∈ V) {i : I} (hi : p i ≠ 0) :
    finrank ℂ (geoSlice V i) = d := by
  let L : (I → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj i
  let M := L.comp V.subtype
  have hn : M ≠ 0 := fun h => hi (LinearMap.congr_fun h ⟨p,hp⟩)
  have hs : Function.Surjective M := LinearMap.surjective_iff_ne_zero.mpr hn
  have he : M.ker.map V.subtype = geoSlice V i := by
    rw [show M = L.comp V.subtype from rfl,LinearMap.ker_comp,Submodule.map_comap_subtype]
    rfl
  have h := M.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_self,hd] at h
  rw [← he,Submodule.finrank_map_subtype_eq]
  omega

theorem geo_coord_norm (v : I → ℂ) (j : J → I) : ‖v ∘ j‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => norm_le_pi_norm _ _

theorem geo_coordinate_control {V : Submodule ℂ (I → ℂ)} (hd : finrank ℂ V = d) :
    ∃ j : Fin d → I, ∀ v ∈ V, ‖v‖ ≤ (3:ℝ)^d * ‖v ∘ j‖ := by
  induction d generalizing V with
  | zero =>
    refine ⟨Fin.elim0,fun v hv => ?_⟩
    obtain ⟨c,hc,he⟩ := (Module.finrank_eq_zero_iff.mp hd) ⟨v,hv⟩
    have hz : v = 0 := congrArg Subtype.val ((smul_eq_zero.mp he).resolve_left hc)
    rw [hz,norm_zero]
    positivity
  | succ d ih =>
    have hne : Nontrivial V := (finrank_pos_iff (R := ℂ)).mp (by rw [hd]; exact Nat.succ_pos _)
    obtain ⟨u,hu⟩ := exists_ne (0 : V)
    have hu' : u.val ≠ 0 := fun h => hu (Subtype.ext h)
    obtain ⟨i₀,_⟩ := Function.ne_iff.mp hu'
    have _ : Nonempty I := ⟨i₀⟩
    obtain ⟨i,hi⟩ := Finite.exists_max fun i => ‖u.val i‖
    have hmax : ‖u.val‖ = ‖u.val i‖ :=
      le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr hi)
        (norm_le_pi_norm _ _)
    have hni : u.val i ≠ 0 := norm_ne_zero_iff.mp (hmax ▸ norm_ne_zero_iff.mpr hu')
    obtain ⟨j,hj⟩ := ih (geo_slice_rank hd u.prop hni)
    let J : Fin (d+1) → I := Fin.cons i j
    refine ⟨J,fun v hv => ?_⟩
    let a := v i / u.val i
    let w := v - a • u.val
    have hw : w ∈ geoSlice V i := by
      refine ⟨V.sub_mem hv (V.smul_mem _ u.prop),LinearMap.mem_ker.mpr ?_⟩
      change v i - (v i / u.val i) * u.val i = 0
      rw [div_mul_cancel₀ _ hni,sub_self]
    have ha : ‖a • u.val‖ ≤ ‖v ∘ J‖ := by
      rw [norm_smul,hmax,show a = v i / u.val i from rfl,norm_div,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hni)]
      simpa only [J,Function.comp_apply,Fin.cons_zero] using norm_le_pi_norm (v ∘ J) 0
    have hb : ‖v ∘ j‖ ≤ ‖v ∘ J‖ := by
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro k
      simpa only [J,Function.comp_apply,Fin.cons_succ] using norm_le_pi_norm (v ∘ J) k.succ
    have h₁ : ‖w ∘ j‖ ≤ 2 * ‖v ∘ J‖ := by
      have h := norm_sub_le (v ∘ j) ((a • u.val) ∘ j)
      change ‖w ∘ j‖ ≤ _ at h
      linarith [geo_coord_norm (a • u.val) j]
    have h₂ : ‖v‖ ≤ ‖w‖ + ‖a • u.val‖ := norm_le_norm_sub_add _ _
    have h₃ := (hj w hw).trans (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (3:ℝ)^d))
    have h₄ := mul_le_mul_of_nonneg_right
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n := d)) (norm_nonneg (v ∘ J))
    rw [pow_succ]
    linarith

variable {A : Type*} [AddCommGroup A] {P : A → I → ℂ} {S : Set A}
    {x : A}

omit [AddCommGroup A] in
theorem geo_affine_slice_rank (hx : x ∈ geoRegular P S) {a : ℂ} (ha : a ≠ 0)
    {i : I} (hi : P x i ≠ 0) :
    finrank ℂ (geoSlice (geoAffineTangent (locusIdeal P S) (a • P x)) i) =
      dimension P S := by
  rw [geo_affine_scale hx.1 ha]
  exact geo_slice_rank hx.2 (geoAffineTangent_radial hx.1) hi

end
end Bogomolov