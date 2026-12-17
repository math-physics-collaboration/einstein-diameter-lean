import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCoreAux2
import EinsteinSmallDiameter.Approx.AtlasPartsAux6
import EinsteinSmallDiameter.Approx.CoreTheta

/-!
# Helpers 8: the torsion identity `T₁(phiC) = τ₀(Θ(φ_prod) − Θ(phiC)) + d(χ_cD)`
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

theorem sblkx_alg (τ c : ℝ) (hτ : τ = -c) (ψ θ d : Alt 4) :
    τ • ψ + d - τ • θ = (c • θ - c • ψ) + d := by
  subst hτ
  module

theorem sblkx_alg2 (a θ : Alt 4) (τ : ℝ) : a - τ • θ = a + (-τ) • θ := by
  module

theorem sblkx_dphiC {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) {K : ℝ → ℝ} (N : ℕ)
    (S : ShellData (Is N) K) (F : Fam) (q : CoreCover (Is N).P (Is N).AH) :
    atPoint (k := 4) (TauCeti.mextDeriv (phiC S F)) q =
      Scales.τ₀ (Is N).P • atPoint (k := 4) (psiProd (Is N).P (Is N).AH) q +
        atPoint (k := 4) (TauCeti.mextDeriv
          (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.D F q')) q := by
  have hχ := sblkx_chi_smooth (Is N)
  have h9 := aCore_smooth hI N F
  have hY : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (phiProd (Is N).P (Is N).AH + Scales.mt (Is N).P • S.φ₁) :=
    (phiProd_smooth _ _).add (S.φ₁_smooth.smul _)
  have hZ : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞
      (fun q ↦ aCore (Is N) F q • lam123 (Is N).P (Is N).AH q) :=
    (lam123_smooth _ _).fun_smul (aCore_smooth_mfd (Is N) F h9)
  have hΓ : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞
      (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.Γ F q') := (S.Γ_smooth F).fun_smul hχ
  have hG : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (TauCeti.mextDeriv
      (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.Γ F q')) :=
    TauCeti.isSmoothForm_mextDeriv (p := ∞) hΓ (by simp)
  have hH : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞
      (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.D F q') := (S.D_smooth F).fun_smul hχ
  have hphi : phiC S F = (phiProd (Is N).P (Is N).AH + Scales.mt (Is N).P • S.φ₁ +
      (fun q ↦ aCore (Is N) F q • lam123 (Is N).P (Is N).AH q)) +
      TauCeti.mextDeriv (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.Γ F q') +
      (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.D F q') := rfl
  have h1 : TauCeti.mextDeriv (phiC S F) =
      TauCeti.mextDeriv (phiProd (Is N).P (Is N).AH + Scales.mt (Is N).P • S.φ₁) +
        TauCeti.mextDeriv (fun q ↦ aCore (Is N) F q • lam123 (Is N).P (Is N).AH q) +
      TauCeti.mextDeriv (TauCeti.mextDeriv
        (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.Γ F q')) +
      TauCeti.mextDeriv (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.D F q') := by
    rw [hphi, TauCeti.IsSmoothForm.mextDeriv_add ((hY.add hZ |>.add hG).of_le (by simp)) (hH.of_le (by simp)),
      TauCeti.IsSmoothForm.mextDeriv_add ((hY.add hZ).of_le (by simp)) (hG.of_le (by simp)),
      TauCeti.IsSmoothForm.mextDeriv_add (hY.of_le (by simp)) (hZ.of_le (by simp))]
  have hdd : TauCeti.mextDeriv (TauCeti.mextDeriv
      (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.Γ F q')) = 0 :=
    TauCeti.mextDeriv_mextDeriv _ ((TauCeti.isSmoothBundleForm_def 2 _).mpr (hΓ.of_le (by simp)).contMDiff)
  have hZc := AtlasPartsAux6.apa6_Z_closed (Is N) F h9 q
  have hYc : atPoint (k := 4) (TauCeti.mextDeriv (phiProd (Is N).P (Is N).AH + Scales.mt (Is N).P • S.φ₁)) q =
      Scales.τ₀ (Is N).P • atPoint (k := 4) (psiProd (Is N).P (Is N).AH) q := S.φ₁_eq q
  rw [h1]
  show (TauCeti.mextDeriv (phiProd (Is N).P (Is N).AH + Scales.mt (Is N).P • S.φ₁)) q +
      (TauCeti.mextDeriv (fun q ↦ aCore (Is N) F q • lam123 (Is N).P (Is N).AH q)) q +
      (TauCeti.mextDeriv (TauCeti.mextDeriv
        (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.Γ F q'))) q +
      (TauCeti.mextDeriv (fun q' : CoreCover (Is N).P (Is N).AH ↦ shellChi (Is N) q' • S.D F q')) q = _
  rw [hdd]
  have hZc' : (TauCeti.mextDeriv (fun q ↦ aCore (Is N) F q • lam123 (Is N).P (Is N).AH q)) q = 0 := hZc
  rw [hZc']
  have hYc' : (TauCeti.mextDeriv (phiProd (Is N).P (Is N).AH + Scales.mt (Is N).P • S.φ₁)) q =
      Scales.τ₀ (Is N).P • psiProd (Is N).P (Is N).AH q := hYc
  rw [hYc']
  simp only [add_zero, Pi.zero_apply]
  rfl

end Approx
end EinsteinSmallDiameter
