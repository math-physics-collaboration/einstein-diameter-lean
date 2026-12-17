import EinsteinSmallDiameter.Approx.Core
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndCoreY
import EinsteinSmallDiameter.Existence.CoreStep1Aux

/-!
# Helpers for `CoreCorrectionParts`: smoothness of the projections of `CoreCover`, of `lamN`, pull-back forms.
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence
variable (P : Params) (AH : AtiyahHitchinData)



theorem cc_contMDiff_pi1_aux (P : Params) (Y : CoreY) :
    ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E3) ∞ (fun q : CoreCover P Y.ah ↦ q.1.1) := by
  have h := (CoreStep1Aux.contMDiff_idN Y)
  have h2 : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E3) ∞ (Prod.fst : E3 × Y.ah.Y → E3) :=
    contMDiff_fst.comp h
  exact h2.comp contMDiff_subtypeVal

theorem cc_contMDiff_pi2_aux (P : Params) (Y : CoreY) :
    ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E4) ∞ (fun q : CoreCover P Y.ah ↦ q.1.2) := by
  exact (CoreStep1Aux.contMDiff_sndN Y).comp contMDiff_subtypeVal

theorem cc_contMDiff_pi1 :
    ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E3) ∞ (fun q : CoreCover P AH ↦ q.1.1) :=
  cc_contMDiff_pi1_aux P (AHEndFacts.coreYOfEnd AH)

theorem cc_contMDiff_pi2 :
    ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E4) ∞ (fun q : CoreCover P AH ↦ q.1.2) :=
  cc_contMDiff_pi2_aux P (AHEndFacts.coreYOfEnd AH)




theorem cc_dE (j : Fin 3) (n : E3) :
    TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, E3) (fun m : E3 ↦ m j)) n = dn j := by
  rw [TauCeti.mextDeriv_ofFunction, mvfderiv_eq_fderiv]
  unfold dn
  congr 1
  exact (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).fderiv

theorem cc_dE_smooth (j : Fin 3) :
    TauCeti.IsSmoothForm 𝓘(ℝ, E3) ∞
      (TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction 𝓘(ℝ, E3) (fun m : E3 ↦ m j))) :=
  TauCeti.isSmoothForm_mextDeriv (p := ∞)
    (TauCeti.isSmoothForm_ofFunction_iff.mpr
      ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).contDiff.contMDiff)) (by simp)

theorem lamN_smooth (i : Fin 3) : TauCeti.IsSmoothForm 𝓘(ℝ, E3) ∞ (lamN P i) := by
  fin_cases i
  · have h0 := cc_dE_smooth 0
    have h2 := cc_dE_smooth 2
    have hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun m : E3 ↦ m 1) :=
      (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.contMDiff
    have := ((h0.add ((h2.fun_smul hf).neg)).smul P.LT)
    convert this using 1
    funext n
    simp only [lamN, Pi.smul_apply, Pi.add_apply, Pi.neg_apply, cc_dE]
    rw [sub_eq_add_neg]
    rfl
  · have := (cc_dE_smooth 1).smul P.L2
    convert this using 1
    funext n
    simp only [lamN, Pi.smul_apply, cc_dE]
    rfl
  · have := (cc_dE_smooth 2).smul P.L3
    convert this using 1
    funext n
    simp only [lamN, Pi.smul_apply, cc_dE]
    rfl



/-- `λⁱ` as a rough form on the core cover. -/
noncomputable def LamC (i : Fin 3) : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 1 :=
  TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E3) (fun q : CoreCover P AH ↦ q.1.1) (lamN P i)

/-- pull-back of a `Y`-form to the core cover. -/
noncomputable def YFC {k : ℕ} (om : TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ k) :
    TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ k :=
  TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E4) (fun q : CoreCover P AH ↦ q.1.2) om

theorem cc_lamC_smooth (i : Fin 3) : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (LamC P AH i) :=
  (lamN_smooth P i).mpullback (by simpa using cc_contMDiff_pi1 P AH)

theorem cc_yfc_smooth {k : ℕ} {om : TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ k}
    (h : TauCeti.IsSmoothForm 𝓘(ℝ, E4) ∞ om) : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (YFC P AH om) :=
  h.mpullback (by simpa using cc_contMDiff_pi2 P AH)

end Approx
end EinsteinSmallDiameter
