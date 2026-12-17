import EinsteinSmallDiameter.Approx.VolumeBulkAux3
import EinsteinSmallDiameter.Approx.AtlasBulkAux7
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Helper for `bsa_angle`: the local angle function

For a smooth local section `σ` of `bulkProj` over an open `W ⊂ ℝ⁶`, the map `vbxF σ (z, t) = rot_t σ(z)`
(`VolumeBulkAux3`) has invertible `mfderiv` (`dproj∘dF(ξ) = ξ_H`, `θ(dF e₆) = g_s ≠ 0`, `7 = 6 + 1`), hence is a local
diffeomorphism, and a smooth map `p` into the bulk cover with `toE6 (bulkProj (p x₀)) ∈ W` is, near `x₀`,
`p x = rotB (a x) (σ (toE6 (bulkProj (p x))))` with `a` smooth (`a = coord 6 ∘ F⁻¹ ∘ p`).
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

section
variable (I : ConstructionInput) {σ : E6 → BulkCover I.D} {W : Set E6} (hW : IsOpen W)
  (hσ : ContMDiffOn 𝓘(ℝ, E6) 𝓘₇ ∞ σ W) (hsec : ∀ w ∈ W, toE6 (bulkProj I.D (σ w)) = w)

theorem bsa_vbxF_eq (σ : E6 → BulkCover I.D) (y : E7) :
    vbxF I σ y = rotB I (E7.coord 6 y) (σ (first6' y)) := by
  refine Subtype.ext ?_
  have h : (vbxF I σ y).1 = I.D.rot (E7.coord 6 y * 1) (σ (first6' y)).1 := vbxRot_val I _ _
  rw [h, mul_one]
  rfl

include hW hσ hsec in
theorem bsa_F_injective {y : E7} (hy : first6' y ∈ W) :
    Function.Injective (mfderiv 𝓘₇ 𝓘₇ (vbxF I σ) y : E7 →L[ℝ] E7) := by
  set Lm : E7 →L[ℝ] E7 := mfderiv 𝓘₇ 𝓘₇ (vbxF I σ) y with hLm
  rw [injective_iff_map_eq_zero]
  change ∀ ξ : E7, Lm ξ = 0 → ξ = 0
  intro ξ hξ
  -- the base map
  set g1 : BulkCover I.D → E6 := fun q => toE6 (bulkProj I.D q) with hg1
  have hg1s : ContMDiff 𝓘₇ 𝓘(ℝ, E6) ∞ g1 :=
    contMDiff_toE6.comp (BulkTorsion.bt_bulkProj_smooth I.D)
  have hFd : MDifferentiableAt 𝓘₇ 𝓘₇ (vbxF I σ) y :=
    (vbxF_smoothAt I hW hσ hy).mdifferentiableAt (by simp)
  have hev : (fun y' => g1 (vbxF I σ y')) =ᶠ[𝓝 y] first6' := by
    have : {y' : E7 | first6' y' ∈ W} ∈ 𝓝 y := (hW.preimage first6L.continuous).mem_nhds hy
    filter_upwards [this] with y' hy'
    exact vbxF_proj I hsec hy'
  have h1 : mfderiv 𝓘₇ 𝓘(ℝ, E6) (fun y' => g1 (vbxF I σ y')) y =
      (mfderiv 𝓘₇ 𝓘(ℝ, E6) g1 (vbxF I σ y)).comp Lm :=
    mfderiv_comp (I := 𝓘₇) (I' := 𝓘₇) (I'' := 𝓘(ℝ, E6)) y
      ((hg1s _).mdifferentiableAt (by simp)) hFd
  have h2 : mfderiv 𝓘₇ 𝓘(ℝ, E6) (fun y' => g1 (vbxF I σ y')) y = (first6L : E7 →L[ℝ] E6) := by
    rw [hev.mfderiv_eq, mfderiv_eq_fderiv]
    exact first6L.fderiv
  have h3 : first6L ξ = 0 := by
    have h7 : first6L ξ = (mfderiv 𝓘₇ 𝓘(ℝ, E6) g1 (vbxF I σ y)) (Lm ξ) :=
      congrArg (fun T => T ξ) (h2.symm.trans h1)
    rw [h7]
    have hz : (Lm ξ : E7) = 0 := hξ
    rw [hz]
    exact map_zero _
  -- the vertical part
  set c : ℝ := E7.coord 6 ξ with hc
  have hξc : ξ = c • E7.e 6 := by
    refine vbx_e7_ext ?_ ?_
    · have h3' : first6' ξ = 0 := h3
      rw [h3']
      ext i
      simp only [first6', E7.coord_smul, E7.coord_e]
      have : (i.castSucc : Fin 7) ≠ 6 := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [this]
    · simp [hc]
  have hθ := vbxF_theta I hW hσ hy
  have hLe : (Lm ξ : E7) = c • (Lm (E7.e 6) : E7) := by
    rw [hξc, map_smul]
  have hz : (Lm ξ : E7) = 0 := hξ
  have h4 : atPoint (thetaCover I.D).val (vbxF I σ y) ![(Lm ξ : E7)] = c * I.P.gs := by
    rw [hLe, bt_alt1_smul]
    exact congrArg (fun r => c * r) hθ
  have h5 : atPoint (thetaCover I.D).val (vbxF I σ y) ![(Lm ξ : E7)] = 0 := by
    rw [hz]
    have := bt_alt1_smul (atPoint (thetaCover I.D).val (vbxF I σ y)) 0 (0 : E7)
    simpa using this
  have hc0 : c = 0 := by
    have := I.P.gs_pos
    have h6 : c * I.P.gs = 0 := h4.symm.trans h5
    rcases mul_eq_zero.1 h6 with h | h
    · exact h
    · exact absurd h this.ne'
  rw [hξc, hc0, zero_smul]

include hW hσ hsec in
theorem bsa_F_localDiffeo {y : E7} (hy : first6' y ∈ W) :
    IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ (vbxF I σ) y := by
  have hinj := bsa_F_injective I hW hσ hsec hy
  set Lm : E7 →L[ℝ] E7 := mfderiv 𝓘₇ 𝓘₇ (vbxF I σ) y with hLm
  have hsurj : Function.Surjective Lm := by
    have h : Function.Injective (Lm : E7 →ₗ[ℝ] E7) := hinj
    exact LinearMap.injective_iff_surjective.1 h
  have hs : IsOpen {y' : E7 | first6' y' ∈ W} := hW.preimage first6L.continuous
  have hF : ContMDiffOn 𝓘₇ 𝓘₇ ∞ (vbxF I σ) {y' : E7 | first6' y' ∈ W} :=
    fun y' hy' => (vbxF_smoothAt I hW hσ hy').contMDiffWithinAt
  exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq (s := {y' : E7 | first6' y' ∈ W}) hF hs hy
    BoundarylessManifold.isInteriorPoint (by simp)
    (e := ContinuousLinearEquiv.ofBijective Lm (LinearMap.ker_eq_bot.2 hinj)
      (LinearMap.range_eq_top.2 hsurj)) rfl

include hW hσ hsec in
/-- **Local angle.** A smooth map `p` into the bulk cover whose base point lies in `W` at `x₀` is near `x₀`
`rotB (a x) (σ (toE6 (bulkProj (p x))))` with `a` smooth at `x₀`. -/
theorem bsa_loc {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E → BulkCover I.D} {x₀ : E}
    (hp : ContMDiffAt 𝓘(ℝ, E) 𝓘₇ ∞ p x₀) (hw : toE6 (bulkProj I.D (p x₀)) ∈ W) :
    ∃ a : E → ℝ, ContDiffAt ℝ ∞ a x₀ ∧
      ∀ᶠ x in 𝓝 x₀, p x = rotB I (a x) (σ (toE6 (bulkProj I.D (p x)))) := by
  set z : E6 := toE6 (bulkProj I.D (p x₀)) with hz
  have hproj : I.D.proj (σ z).1 = I.D.proj (p x₀).1 := by
    have h1 : bulkProj I.D (σ z) = bulkProj I.D (p x₀) := by
      apply toE6.injective; rw [hsec z hw]
    exact Subtype.ext (by simpa [bulkProj] using h1)
  obtain ⟨t, ht⟩ := I.D.fibre_orbit (σ z).1 (p x₀).1 hproj
  set y₀ : E7 := vbxMk z t with hy₀
  have hy₀W : first6' y₀ ∈ W := by rw [hy₀, vbxMk_first6]; exact hw
  have hFy₀ : vbxF I σ y₀ = p x₀ := by
    refine Subtype.ext ?_
    simp only [vbxF, vbxRot_val, hy₀, vbxMk_first6, vbxMk_coord6, mul_one]
    exact ht.symm
  have hld := bsa_F_localDiffeo I hW hσ hsec hy₀W
  set L := hld.localInverse with hL
  have hmem : p x₀ ∈ L.source := by
    have := hld.localInverse_mem_source
    rwa [hFy₀] at this
  have hLy : L (p x₀) = y₀ := by
    have := hld.localInverse_left_inv (x' := y₀) hld.localInverse_mem_target
    rwa [hFy₀] at this
  have hLs : ContMDiffOn 𝓘₇ 𝓘₇ ∞ L L.source := hld.contMDiffOn_localInverse
  have hLat : ContMDiffAt 𝓘₇ 𝓘₇ ∞ L (p x₀) := hLs.contMDiffAt (L.open_source.mem_nhds hmem)
  have hpc : ContinuousAt p x₀ := hp.continuousAt
  have hev1 : ∀ᶠ x in 𝓝 x₀, p x ∈ L.source := hpc.eventually (L.open_source.mem_nhds hmem)
  have hLc : ContinuousAt L (p x₀) := hLat.continuousAt
  have hev2 : ∀ᶠ x in 𝓝 x₀, first6' (L (p x)) ∈ W := by
    have : ContinuousAt (fun x => first6' (L (p x))) x₀ :=
      first6L.continuous.continuousAt.comp (hLc.comp hpc)
    refine this.eventually (hW.mem_nhds ?_)
    show first6' (L (p x₀)) ∈ W
    rw [hLy]; exact hy₀W
  refine ⟨fun x => E7.coord 6 (L (p x)), ?_, ?_⟩
  · have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘₇ ∞ (fun x => L (p x)) x₀ := hLat.comp x₀ hp
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => E7.coord 6 (L (p x))) x₀ :=
      ((E7.coord 6).contMDiff.contMDiffAt).comp x₀ h1
    exact contMDiffAt_iff_contDiffAt.1 h2
  · filter_upwards [hev1, hev2] with x hx1 hx2
    have hF : vbxF I σ (L (p x)) = p x := hld.localInverse_right_inv hx1
    have hpr : toE6 (bulkProj I.D (p x)) = first6' (L (p x)) := by
      have := vbxF_proj I hsec hx2
      rw [hF] at this; exact this
    rw [hpr]
    exact hF.symm.trans (bsa_vbxF_eq I σ _)

end

end Approx
end EinsteinSmallDiameter
