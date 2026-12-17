import EinsteinSmallDiameter.Approx.ShellBoundsLeavesDefs

/-!
# Aux of `ShellBoundsLeavesData`

`shellData_of_pieces` with a cut-off `ψ' = 1 − cutoff(16 g_s r_Y/r_c − 8)` (`0` on `{g_s r_Y ≤ 9r_c/16}`,
`1` on `{g_s r_Y ≥ 5r_c/8}`) rather than `ψ = 1 − cutoff(4g_s r_Y/r_c − 1)`. REASON: `ShellLow.split` has the hypothesis
`3r_c/4 ≤ g_s r_Y` (non-strict) and asks the identity on an OPEN neighbourhood of `q`; `ψ` (equal to `1`
only on the closed set `g_s r_Y ≥ 3r_c/4`, strictly `< 1` below) fails the identity at points with `g_s r_Y = 3r_c/4`.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

/-- The cut-off `ψ'(g_s r_Y)`. -/
noncomputable def sbldPsi (P : Params) (AH : AtiyahHitchinData) (q : CoreCover P AH) : ℝ :=
  1 - cutoff (16 * (P.gs * AH.r q.1.2) / Scales.rc P - 8)

theorem sbldPsi_smooth (P : Params) (AH : AtiyahHitchinData) (hrc : 0 < Scales.rc P)
    (hR : P.gs * AH.R₁ < Scales.rc P / 2) :
    ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ (sbldPsi P AH) := by
  have hpi : Continuous (fun q : CoreCover P AH ↦ AH.r q.1.2) :=
    AH.r_continuous.comp (continuous_snd.comp continuous_subtypeVal)
  intro q
  by_cases h : AH.R₁ < AH.r q.1.2
  · have hr : ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ (fun q : CoreCover P AH ↦ AH.r q.1.2) q := by
      have h1 : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, ℝ) ∞ AH.r (q.1.2) :=
        (AHEndFacts.r_smooth_of_end AH).contMDiffAt
          (IsOpen.mem_nhds (isOpen_lt continuous_const AH.r_continuous) h)
      exact h1.comp q ((cc_contMDiff_pi2 P AH) q)
    have hg : ContDiff ℝ ∞ (fun t : ℝ ↦ 1 - cutoff (16 * (P.gs * t) / Scales.rc P - 8)) := by
      refine contDiff_const.sub (ss_cutoff_contDiff.comp ?_)
      exact (((contDiff_const.mul (contDiff_const.mul contDiff_id)).div_const _).sub contDiff_const)
    exact (hg.contMDiff.contMDiffAt).comp q hr
  · push Not at h
    have hev : ∀ᶠ q' in nhds q, sbldPsi P AH q' = 0 := by
      have hopen : IsOpen {q' : CoreCover P AH | P.gs * AH.r q'.1.2 < Scales.rc P / 2} :=
        isOpen_lt (continuous_const.mul hpi) continuous_const
      have hq : q ∈ {q' : CoreCover P AH | P.gs * AH.r q'.1.2 < Scales.rc P / 2} := by
        show P.gs * AH.r q.1.2 < Scales.rc P / 2
        have : 0 < P.gs := P.gs_pos
        nlinarith
      filter_upwards [hopen.mem_nhds hq] with q' hq'
      unfold sbldPsi
      have hc : cutoff (16 * (P.gs * AH.r q'.1.2) / Scales.rc P - 8) = 1 := by
        refine (fcC_cutoff_props.2.1 _ ?_)
        have : P.gs * AH.r q'.1.2 < Scales.rc P / 2 := hq'
        rw [sub_le_iff_le_add, div_le_iff₀ hrc]
        linarith
      rw [hc]; ring
    exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev

theorem sbldPsi_inv {P : Params} {AH : AtiyahHitchinData} (g : coreGroup) (q : CoreCover P AH) :
    sbldPsi P AH (g • q) = sbldPsi P AH q := by
  unfold sbldPsi
  rw [coe_smul_coreCover]
  simp only
  rw [AH.r_rot]

/-- `ψ'` equals `1` where `g_s r_Y ≥ 5r_c/8`. -/
theorem sbldPsi_one {P : Params} {AH : AtiyahHitchinData} (hrc : 0 < Scales.rc P) (q : CoreCover P AH)
    (h : 5 * Scales.rc P / 8 ≤ P.gs * AH.r q.1.2) : sbldPsi P AH q = 1 := by
  unfold sbldPsi
  have hc : cutoff (16 * (P.gs * AH.r q.1.2) / Scales.rc P - 8) = 0 := by
    refine fcC_cutoff_props.2.2 _ ?_
    rw [le_sub_iff_add_le, le_div_iff₀ hrc]
    linarith
  rw [hc]; ring

/-- `D = ψ'(g_s r_Y)·X`. -/
noncomputable def sbldD (I : ConstructionInput) (φ₁ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3) (F : Fam)
    (om : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3)
    (Γ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 2) :
    TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3 :=
  fun q ↦ sbldPsi I.P I.AH q • shellX I φ₁ F om Γ q

theorem sbldD_inv (I : ConstructionInput) (φ₁ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3) (F : Fam)
    (om : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3)
    (Γ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 2) (g : coreGroup)
    (hΓs : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ Γ)
    (hom : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q') om = om)
    (hc : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q') (phiCore I φ₁ F) = phiCore I φ₁ F)
    (hΓ : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q') Γ = Γ) :
    TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q') (sbldD I φ₁ F om Γ) =
      sbldD I φ₁ F om Γ := by
  have hT : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (fun q' : CoreCover I.P I.AH ↦ g • q') :=
    contMDiff_const_smul (I := 𝓘(ℝ, E7)) (n := ∞) g
  have hdΓ : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q') (TauCeti.mextDeriv Γ) =
      TauCeti.mextDeriv Γ := by
    rw [TauCeti.mpullback_mextDeriv (hT.of_le (by simp))
      ((TauCeti.isSmoothBundleForm_def 1 Γ).mpr (hΓs.of_le (by simp)).contMDiff), hΓ]
  have hX : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover I.P I.AH ↦ g • q') (shellX I φ₁ F om Γ) =
      shellX I φ₁ F om Γ := by
    unfold shellX
    rw [TauCeti.mpullback_sub, TauCeti.mpullback_sub, hom, hc, hdΓ]
  unfold sbldD
  rw [TauCeti.mpullback_fun_smul, hX]
  funext q
  rw [sbldPsi_inv]

end Approx
end EinsteinSmallDiameter
