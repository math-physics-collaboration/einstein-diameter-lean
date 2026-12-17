import EinsteinSmallDiameter.Approx.ShellBoundsLeavesDefs
import EinsteinSmallDiameter.Approx.AtlasPartsAux6
import EinsteinSmallDiameter.Approx.CoreTheta
import EinsteinSmallDiameter.Approx.ShellSplit
import EinsteinSmallDiameter.Approx.SolutionParts

/-!
# The identity `dD = T₁(ω) + τ₀(Θ(ω) − Θ(φ_prod))` on the core cover (helpers of `sblt_dD_band`)
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

theorem sbltD_omega_smooth {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) {K : ℝ → ℝ} (N : ℕ)
    (S : ShellData (Is N) K) (F : Fam) : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (omegaOf S F) := by
  have h1 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (phiCore (Is N) S.φ₁ F) :=
    phiCore_smooth (Is N) F S.φ₁ S.φ₁_smooth (phiProd_smooth _ _) (aCore_smooth hI N F)
  have h2 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞
      (fun q ↦ atPoint (k := 3) (TauCeti.mextDeriv (S.Γ F)) q) :=
    TauCeti.isSmoothForm_mextDeriv (p := ∞) (S.Γ_smooth F) (by simp)
  have h3 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (fun q ↦ (atPoint (S.D F) q : Alt 3)) := S.D_smooth F
  exact (h1.add h2).add h3

/-- `dD = T₁(ω) + τ₀(Θ(ω) − Θ(φ_prod))` at every point of the core cover. -/
theorem sbltD_dD_eq {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) {K : ℝ → ℝ} (N : ℕ)
    (S : ShellData (Is N) K) (F : Fam) (q : CoreCover (Is N).P (Is N).AH) :
    atPoint (k := 4) (TauCeti.mextDeriv (S.D F)) q =
      torsionOf (Scales.τ₀ (Is N).P) (omegaOf S F) q +
        Scales.τ₀ (Is N).P • (Theta (atPoint (omegaOf S F) q) -
          Theta (atPoint (phiProd (Is N).P (Is N).AH) q)) := by
  have h9 := aCore_smooth hI N F
  have hY : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (phiProd (Is N).P (Is N).AH + Scales.mt (Is N).P • S.φ₁) :=
    (phiProd_smooth _ _).add (S.φ₁_smooth.smul _)
  have hZ : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞
      (fun q ↦ aCore (Is N) F q • lam123 (Is N).P (Is N).AH q) :=
    (lam123_smooth _ _).fun_smul (aCore_smooth_mfd (Is N) F h9)
  have hΓ : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (TauCeti.mextDeriv (S.Γ F)) :=
    TauCeti.isSmoothForm_mextDeriv (p := ∞) (S.Γ_smooth F) (by simp)
  have hD : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (S.D F) := S.D_smooth F
  have hom : omegaOf S F = (phiProd (Is N).P (Is N).AH + Scales.mt (Is N).P • S.φ₁ +
      (fun q ↦ aCore (Is N) F q • lam123 (Is N).P (Is N).AH q)) +
      TauCeti.mextDeriv (S.Γ F) + S.D F := rfl
  have h1 : TauCeti.mextDeriv (omegaOf S F) =
      TauCeti.mextDeriv (phiProd (Is N).P (Is N).AH + Scales.mt (Is N).P • S.φ₁) +
        TauCeti.mextDeriv (fun q ↦ aCore (Is N) F q • lam123 (Is N).P (Is N).AH q) +
      TauCeti.mextDeriv (TauCeti.mextDeriv (S.Γ F)) + TauCeti.mextDeriv (S.D F) := by
    rw [hom, TauCeti.IsSmoothForm.mextDeriv_add ((hY.add hZ |>.add hΓ).of_le (by simp)) (hD.of_le (by simp)),
      TauCeti.IsSmoothForm.mextDeriv_add ((hY.add hZ).of_le (by simp)) (hΓ.of_le (by simp)),
      TauCeti.IsSmoothForm.mextDeriv_add (hY.of_le (by simp)) (hZ.of_le (by simp))]
  have hdd : TauCeti.mextDeriv (TauCeti.mextDeriv (S.Γ F)) = 0 :=
    TauCeti.mextDeriv_mextDeriv _ ((TauCeti.isSmoothBundleForm_def 2 _).mpr (S.Γ_smooth F |>.of_le (by simp)).contMDiff)
  have hZc := AtlasPartsAux6.apa6_Z_closed (Is N) F h9 q
  have hYc : atPoint (k := 4) (TauCeti.mextDeriv (phiProd (Is N).P (Is N).AH + Scales.mt (Is N).P • S.φ₁)) q =
      Scales.τ₀ (Is N).P • atPoint (k := 4) (psiProd (Is N).P (Is N).AH) q := S.φ₁_eq q
  have hθ : Theta (atPoint (phiProd (Is N).P (Is N).AH) q) = atPoint (k := 4) (psiProd (Is N).P (Is N).AH) q :=
    theta_phiProd _ _ q
  have hdω : atPoint (k := 4) (TauCeti.mextDeriv (omegaOf S F)) q =
      Scales.τ₀ (Is N).P • atPoint (k := 4) (psiProd (Is N).P (Is N).AH) q +
        atPoint (k := 4) (TauCeti.mextDeriv (S.D F)) q := by
    rw [h1]
    show (TauCeti.mextDeriv (phiProd (Is N).P (Is N).AH + Scales.mt (Is N).P • S.φ₁)) q +
      (TauCeti.mextDeriv (fun q ↦ aCore (Is N) F q • lam123 (Is N).P (Is N).AH q)) q +
      (TauCeti.mextDeriv (TauCeti.mextDeriv (S.Γ F))) q + (TauCeti.mextDeriv (S.D F)) q = _
    rw [hdd]
    have hZc' : (TauCeti.mextDeriv (fun q ↦ aCore (Is N) F q • lam123 (Is N).P (Is N).AH q)) q = 0 := hZc
    rw [hZc']
    have hYc' : (TauCeti.mextDeriv (phiProd (Is N).P (Is N).AH + Scales.mt (Is N).P • S.φ₁)) q =
        Scales.τ₀ (Is N).P • psiProd (Is N).P (Is N).AH q := hYc
    rw [hYc']
    simp only [add_zero, Pi.zero_apply]
    rfl
  have e : atPoint (k := 4) (torsionOf (Scales.τ₀ (Is N).P) (omegaOf S F)) q =
      atPoint (k := 4) (TauCeti.mextDeriv (omegaOf S F)) q -
        Scales.τ₀ (Is N).P • Theta (atPoint (omegaOf S F) q) := rfl
  rw [hθ, smul_sub]
  show _ = atPoint (k := 4) (torsionOf (Scales.τ₀ (Is N).P) (omegaOf S F)) q + _
  rw [e, hdω]
  abel

end Approx
end EinsteinSmallDiameter
