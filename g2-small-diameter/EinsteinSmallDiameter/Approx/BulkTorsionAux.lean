import EinsteinSmallDiameter.Approx.BulkTorsionDefs

/-!
# Helpers for `BulkTorsion.lean`: the coframe of the bulk cover is invertible

`dπ` is onto with kernel spanned by the generator of the circle action (on which `θ = g_s ≠ 0`), and the
`η^i` are jointly injective: so `(θ, e¹, …, e⁶)` is injective on `T_pM`.
-/

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace BulkTorsion

open Construction Existence Nil Curv

theorem bt_alt1_smul (u : Alt 1) (c : ℝ) (w : E7) : u ![c • w] = c * u ![w] := by
  have key : ∀ x : E7, u ![x] = (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1)).symm u x := by
    intro x
    have h := (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1)).apply_symm_apply u
    conv_lhs => rw [← h]
    rfl
  rw [key, key, map_smul, smul_eq_mul]

section CofrAux
variable {P : Params} {F : TauCeti.SmoothForm 𝓘(ℝ, E6) HcircOpens ℝ 2} (D : BulkDatum P F)

theorem bt_bulkProj_smooth : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E6) ∞ (bulkProj D) :=
  contMDiff_subtypeVal.comp (D.proj_smooth.comp contMDiff_subtypeVal)

/-- `d(bulkProj)` is `d(proj)` at the underlying point. -/
theorem bt_mfderiv_bulkProj (p : BulkCover D) (v : E7) :
    mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E6) (bulkProj D) p v = mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E6) D.proj p.1 v := by
  have h1 : bulkProj D = (Subtype.val : HcircOpens → H) ∘ (D.proj ∘ (Subtype.val : BulkCover D → D.P)) := rfl
  rw [h1]
  exact (TauCeti.Manifold.mfderiv_subtype_val_comp_apply (f := D.proj ∘ (Subtype.val : BulkCover D → D.P)) (x := p) v).trans
    (TauCeti.Manifold.mfderiv_comp_subtype_val_apply (U := bulkCoverOpens D) (f := D.proj) (x := p) v)

/-- `dproj` is onto. -/
theorem bt_dproj_surj (q : D.P) :
    Function.Surjective (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E6) D.proj q) := by
  obtain ⟨U, hU, s, hs, hps⟩ := D.local_section (D.proj q)
  have hb : D.proj q ∈ U := mem_of_mem_nhds hU
  obtain ⟨t, ht⟩ := D.fibre_orbit (s (D.proj q)) q ((hps _ hb))
  rw [ht]
  have hs' : ContMDiffAt 𝓘(ℝ, E6) 𝓘(ℝ, E7) ∞ (fun x : HcircOpens => D.rot t (s x)) (D.proj q) :=
    ((D.rot_smooth t).contMDiffAt).comp _ ((hs.contMDiffAt hU))
  have hev : (D.proj ∘ fun x => D.rot t (s x)) =ᶠ[nhds (D.proj q)] id := by
    filter_upwards [hU] with x hx
    simp only [Function.comp_apply, id_eq, D.proj_rot]
    exact hps x hx
  have hder := Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, E6)) (I' := 𝓘(ℝ, E6)) hev
  rw [mfderiv_comp (I := 𝓘(ℝ, E6)) (I' := 𝓘(ℝ, E7)) (I'' := 𝓘(ℝ, E6)) (D.proj q) ((D.proj_smooth.mdifferentiable (by simp)).mdifferentiableAt)
    (hs'.mdifferentiableAt (by simp)), mfderiv_id] at hder
  intro w
  refine ⟨mfderiv 𝓘(ℝ, E6) 𝓘(ℝ, E7) (fun x : HcircOpens => D.rot t (s x)) (D.proj q) w, ?_⟩
  have := congrArg (fun A => A w) hder
  exact this

/-- The generator `ξ` of the circle action at `q` is killed by `d proj`. -/
theorem bt_dproj_gen (q : D.P) :
    mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E6) D.proj q
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) (fun t ↦ D.rot t q) 0 (1 : ℝ)) = 0 := by
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) ∞ (fun t ↦ D.rot t q) :=
    D.rot_smooth_joint.comp (contMDiff_id.prodMk contMDiff_const)
  have hc : (D.proj ∘ fun t ↦ D.rot t q) = fun _ => D.proj q := funext fun t => D.proj_rot t q
  have h0 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E7)) (I'' := 𝓘(ℝ, E6)) (0 : ℝ)
    ((D.proj_smooth.mdifferentiable (by simp)).mdifferentiableAt) (hγ.mdifferentiableAt (by simp))
  rw [hc, mfderiv_const] at h0
  have h1 := congrArg (fun A => A (1 : ℝ)) h0
  have key : ∀ x, x = q → (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E6) D.proj x
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) (fun t ↦ D.rot t q) 0 (1 : ℝ)) : E6) =
      mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E6) D.proj q
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) (fun t ↦ D.rot t q) 0 (1 : ℝ)) := by
    rintro x rfl; rfl
  rw [← key (D.rot 0 q) (D.rot_zero q)]
  exact h1.symm

/-- Kernel of `d proj` is spanned by `ξ`: a vector killed by `d proj` and by `θ` vanishes. -/
theorem bt_ker_dproj (q : D.P) (v : E7)
    (h1 : mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E6) D.proj q v = 0) (h2 : D.θ.val q ![v] = 0) : v = 0 := by
  set L : E7 →ₗ[ℝ] E6 := (show E7 →L[ℝ] E6 from mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E6) D.proj q).toLinearMap
  set ξ : E7 := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E7) (fun t ↦ D.rot t q) 0 (1 : ℝ) with hξ
  have hθ : D.θ.val q ![ξ] = P.gs := D.θ_generator q
  have hξne : ξ ≠ 0 := by
    intro h
    rw [h] at hθ
    have : D.θ.val q ![(0 : E7)] = 0 := by
      have := (D.θ.val q).map_coord_zero (0 : Fin 1) (m := ![(0 : E7)]) rfl
      exact this
    rw [this] at hθ
    exact P.gs_pos.ne hθ
  have hrank := LinearMap.finrank_range_add_finrank_ker L
  have hsurj : LinearMap.range L = ⊤ := LinearMap.range_eq_top.2 (bt_dproj_surj D q)
  rw [hsurj, finrank_top] at hrank
  have hf6 : Module.finrank ℝ E6 = 6 := by simp [E6]
  have hf7 : Module.finrank ℝ E7 = 7 := G2.finrank_E7.out
  have hker : Module.finrank ℝ (LinearMap.ker L) = 1 := by omega
  have hle : Submodule.span ℝ {ξ} ≤ LinearMap.ker L := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    exact bt_dproj_gen D q
  have heq : Submodule.span ℝ {ξ} = LinearMap.ker L :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hker, finrank_span_singleton hξne])
  have hv : v ∈ Submodule.span ℝ {ξ} := by rw [heq]; exact h1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hv
  rw [← hc] at h2
  have h3 : c * P.gs = 0 := by
    have := bt_alt1_smul (D.θ.val q) c ξ
    exact (congrArg (c * ·) hθ).symm.trans (this.symm.trans h2)
  rcases mul_eq_zero.1 h3 with h | h
  · rw [← hc, h, zero_smul]
  · exact absurd h P.gs_pos.ne'

theorem bt_theta_apply (p : BulkCover D) (v : E7) :
    Existence.atPoint (thetaCover D).val p ![v] = D.θ.val p.1 ![v] := by
  show TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (Subtype.val : BulkCover D → D.P) D.θ.val p ![v] = _
  refine (TauCeti.mpullback_apply_one (I := 𝓘(ℝ, E7)) (I' := 𝓘(ℝ, E7)) (Subtype.val : BulkCover D → D.P) D.θ.val p v).trans ?_
  have := TauCeti.Manifold.mfderiv_subtype_val_apply (I := 𝓘(ℝ, E7)) (U := bulkCoverOpens D) p v
  exact congrArg (fun w => D.θ.val p.1 ![w]) this

theorem bt_etaLin_inj (y : H) (w : E6) (h : ∀ i, etaLin y i w = 0) : w = 0 := by
  have h0 := h 0
  have h5 := h 5
  have hm : ∀ i : Fin 6, i ≠ 0 → i ≠ 5 → w i = 0 := fun i h0 h5 => by
    have := h i
    rwa [etaLin_mid_apply i h0 h5, dy] at this
  have h2 : w 2 = 0 := hm 2 (by decide) (by decide)
  have h4 : w 4 = 0 := hm 4 (by decide) (by decide)
  have h3 : w 3 = 0 := hm 3 (by decide) (by decide)
  have h1 : w 1 = 0 := hm 1 (by decide) (by decide)
  have e0 : w 0 = 0 := by
    have : etaLin y 0 w = w 0 - y.y2 * w 2 - y.y4 * w 4 := by
      simp [etaLin, dy]
    rw [this, h2, h4] at h0; linarith
  have e5 : w 5 = 0 := by
    have : etaLin y 5 w = w 5 - y.y2 * w 4 - y.y3 * w 3 := by
      simp [etaLin, dy]
    rw [this, h3, h4] at h5; linarith
  ext i; fin_cases i <;> simp [e0, h1, h2, h3, h4, e5]

end CofrAux

theorem bt_eC_apply (I : ConstructionInput) (i : Fin 6) (p : BulkCover I.D) (v : E7) :
    eC i p ![v] = (![I.P.LT, I.P.L2, I.P.L3, I.P.L2, I.P.L3, I.P.LT] i) *
      etaLin (bulkProj I.D p) i (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E6) I.D.proj p.1 v) := by
  show TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E6) (bulkProj I.D) (coframe I.P i) p ![v] = _
  refine (TauCeti.mpullback_apply_one (I := 𝓘(ℝ, E7)) (I' := 𝓘(ℝ, E6)) (bulkProj I.D) (coframe I.P i) p v).trans ?_
  have h2 := bt_mfderiv_bulkProj I.D p v
  rw [coframe]
  simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply]
  rw [smul_eq_mul]
  congr 1
  rw [eta]
  show (etaLin (bulkProj I.D p) i) ((mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E6) (bulkProj I.D) p) v) = _
  rw [h2]

end BulkTorsion
end Approx
end EinsteinSmallDiameter
