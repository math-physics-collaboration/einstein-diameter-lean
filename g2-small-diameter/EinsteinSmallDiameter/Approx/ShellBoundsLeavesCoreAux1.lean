import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsion

/-!
# Helpers 1: smoothness, invariance and the two exact regions of `phiC`, `shellG`, `shellE`
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

theorem sblkx_chi_smooth (I : ConstructionInput) : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ (shellChi I) := by
  have hrc := sr_rc_pos I
  exact cutPsi_smooth I.P I.AH (by linarith) (sblc_gsR1_lt I)

theorem sblkx_chi_inv (I : ConstructionInput) (g : coreGroup) (q : CoreCover I.P I.AH) :
    shellChi I (g • q) = shellChi I q := cutPsi_inv _ _ g q

theorem sblkx_chi_zero (I : ConstructionInput) {q : CoreCover I.P I.AH}
    (h : I.P.gs * I.AH.r q.1.2 ≤ Scales.rc I.P) : shellChi I q = 0 := by
  have hrc := sr_rc_pos I
  exact cutPsi_zero (by linarith) h

theorem sblkx_chi_one (I : ConstructionInput) {q : CoreCover I.P I.AH}
    (h : 3 * Scales.rc I.P / 2 ≤ I.P.gs * I.AH.r q.1.2) : shellChi I q = 1 := by
  have hrc := sr_rc_pos I
  exact cutPsi_one (by linarith) h

theorem sblkx_chi_nonneg (I : ConstructionInput) (q : CoreCover I.P I.AH) : 0 ≤ shellChi I q := by
  unfold shellChi cutPsi
  have := fcC_cutoff_props.1 (1 + (I.P.gs * I.AH.r q.1.2 - Scales.rc I.P) /
    (3 * Scales.rc I.P / 2 - Scales.rc I.P))
  linarith [this.1, this.2]

theorem sblkx_smooth {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) {K : ℝ → ℝ} (N : ℕ)
    (S : ShellData (Is N) K) (F : Fam) :
    TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (phiC S F) ∧ TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (shellG S F) ∧
      TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (shellE S F) := by
  have hχ := sblkx_chi_smooth (Is N)
  have h1 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (phiCore (Is N) S.φ₁ F) :=
    phiCore_smooth (Is N) F S.φ₁ S.φ₁_smooth (phiProd_smooth _ _) (aCore_smooth hI N F)
  have h2 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞
      (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.Γ F q') := (S.Γ_smooth F).fun_smul hχ
  have h3 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (TauCeti.mextDeriv
      (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.Γ F q')) :=
    TauCeti.isSmoothForm_mextDeriv (p := ∞) h2 (by simp)
  have h4 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞
      (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.D F q') := (S.D_smooth F).fun_smul hχ
  have hc : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ (fun q ↦ 1 - shellChi (Is N) q) := contMDiff_const.sub hχ
  refine ⟨?_, (S.Γ_smooth F).fun_smul hc, (S.D_smooth F).fun_smul hc⟩
  exact (h1.add h3).add h4

theorem sblkx_inv {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) {K : ℝ → ℝ} (N : ℕ)
    (S : ShellData (Is N) K) (F : Fam) (g : coreGroup) (q : CoreCover (Is N).P (Is N).AH) :
    atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover (Is N).P (Is N).AH ↦ g • q') (phiC S F)) q =
        atPoint (phiC S F) q ∧
      atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover (Is N).P (Is N).AH ↦ g • q') (shellG S F)) q =
        atPoint (shellG S F) q ∧
      atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover (Is N).P (Is N).AH ↦ g • q') (shellE S F)) q =
        atPoint (shellE S F) q := by
  have hT : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (fun q' : CoreCover (Is N).P (Is N).AH ↦ g • q') :=
    contMDiff_const_smul (I := 𝓘(ℝ, E7)) (n := ∞) g
  have hχ := sblkx_chi_smooth (Is N)
  have hΓ := S.Γ_inv F g
  have hD := S.D_inv F g
  have hΓ' : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover (Is N).P (Is N).AH ↦ g • q') (S.Γ F) =
      S.Γ F := funext hΓ
  have hD' : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover (Is N).P (Is N).AH ↦ g • q') (S.D F) =
      S.D F := funext hD
  have hχΓ : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover (Is N).P (Is N).AH ↦ g • q')
      (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.Γ F q') =
      fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.Γ F q' := by
    rw [TauCeti.mpullback_fun_smul, hΓ']
    funext x
    rw [sblkx_chi_inv]
  have hdχΓ : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover (Is N).P (Is N).AH ↦ g • q')
      (TauCeti.mextDeriv (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.Γ F q')) =
      TauCeti.mextDeriv (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.Γ F q') := by
    rw [TauCeti.mpullback_mextDeriv (hT.of_le (by simp))
      ((TauCeti.isSmoothBundleForm_def 1 _).mpr (((S.Γ_smooth F).fun_smul hχ).of_le (by simp)).contMDiff), hχΓ]
  have hχD : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover (Is N).P (Is N).AH ↦ g • q')
      (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.D F q') =
      fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.D F q' := by
    rw [TauCeti.mpullback_fun_smul, hD']
    funext x
    rw [sblkx_chi_inv]
  have hphi : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover (Is N).P (Is N).AH ↦ g • q') (phiCore (Is N) S.φ₁ F) =
      phiCore (Is N) S.φ₁ F :=
    phiCore_inv (Is N) F S.φ₁ S.φ₁_inv (phiProd_inv _ _) (fun g q ↦ aCore_inv hI N F g q) g
  refine ⟨?_, ?_, ?_⟩
  · have : phiC S F = phiCore (Is N) S.φ₁ F + TauCeti.mextDeriv
        (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.Γ F q') +
        (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.D F q') := rfl
    rw [this, TauCeti.mpullback_add, TauCeti.mpullback_add, hphi, hdχΓ, hχD]
  · have : shellG S F = fun q' : CoreCover (Is N).P (Is N).AH ↦ (1 - shellChi (Is N) q') • S.Γ F q' := rfl
    rw [this, TauCeti.mpullback_fun_smul, hΓ']
    simp only [sblkx_chi_inv]
  · have : shellE S F = fun q' : CoreCover (Is N).P (Is N).AH ↦ (1 - shellChi (Is N) q') • S.D F q' := rfl
    rw [this, TauCeti.mpullback_fun_smul, hD']
    simp only [sblkx_chi_inv]

end Approx
end EinsteinSmallDiameter
