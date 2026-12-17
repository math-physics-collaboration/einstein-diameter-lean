import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCoreAux9

/-!
# Helpers 10: the pointwise consequences of `close3` and `shell_torsion3`
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

theorem sblkx_pointwise {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ (X N₀ : ℝ), 0 ≤ X ∧ ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) → ShellLow S → ∀ (F : Fam)
      (q : CoreCover (Is N).P (Is N).AH),
      formNorm (atPoint (phiProd (Is N).P (Is N).AH) q)
          (atPoint (phiC S F) q - atPoint (phiProd (Is N).P (Is N).AH) q) ≤ X * S.err ∧
        IsPositive (atPoint (phiC S F) q) ∧
        (Scales.rc (Is N).P ≤ (Is N).P.gs * (Is N).AH.r q.1.2 →
          formNorm (atPoint (phiC S F) q) (torsionOf (Scales.τ₀ (Is N).P) (phiC S F) q) ≤
            |Scales.τ₀ (Is N).P| * (X * S.err)) := by
  obtain ⟨X1, N1, hX1, hpw⟩ := sblkx_pos_pw hI hF hY K C hC
  obtain ⟨Kt, Nt, hKt, ht3⟩ := sblkx_torsion3 hI hF hY K C hC
  obtain ⟨A₀, C₀, Np, hC₀, hpwu⟩ := sblkx_pointwise_u hI hY
  refine ⟨max X1 (2 * C₀ * Kt A₀), max (max N1 Nt) Np, le_trans hX1 (le_max_left _ _), ?_⟩
  intro N hN S hS hL F q
  have hN1 : N1 ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2 : Nt ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN3 : Np ≤ N := (le_max_right _ _).trans hN
  have herr : 0 ≤ S.err := by
    rw [hS, mul_assoc]; exact mul_nonneg (by linarith) (fam_epsLog_nonneg hI N)
  obtain ⟨h1, h2, h3⟩ := hpw N hN1 S hS hL F q
  have hXle : X1 ≤ max X1 (2 * C₀ * Kt A₀) := le_max_left _ _
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right hXle herr), h2, fun hq ↦ ?_⟩
  have hrc := sr_rc_pos (Is N)
  have hτ : Scales.τ₀ (Is N).P < 0 := sblkx_tau_neg (Is N) hI N
  have hposC : ∀ q', IsPositive (atPoint (phiC S F) q') := fun q' ↦ (hpw N hN1 S hS hL F q').2.1
  have hsm := sblkx_smooth hI N S F
  have htsm : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (fun q' ↦ torsionOf (Scales.τ₀ (Is N).P) (phiC S F) q') := by
    have h1 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (TauCeti.mextDeriv (phiC S F)) :=
      TauCeti.isSmoothForm_mextDeriv (p := ∞) hsm.1 (by simp)
    have h2 := (isSmoothForm_Theta (phiC S F) hsm.1 hposC).smul (-Scales.τ₀ (Is N).P)
    have := h1.add h2
    have e : (fun q' ↦ torsionOf (Scales.τ₀ (Is N).P) (phiC S F) q') =
        TauCeti.mextDeriv (phiC S F) +
          (-Scales.τ₀ (Is N).P) • ofPt (fun x ↦ Theta (atPoint (k := 3) (phiC S F) x)) :=
      funext fun q' ↦ by
        show atPoint (k := 4) (TauCeti.mextDeriv (phiC S F)) q' - Scales.τ₀ (Is N).P • Theta (atPoint (phiC S F) q') =
          atPoint (k := 4) (TauCeti.mextDeriv (phiC S F)) q' + (-Scales.τ₀ (Is N).P) • Theta (atPoint (phiC S F) q')
        exact sblkx_alg2 (atPoint (k := 4) (TauCeti.mextDeriv (phiC S F)) q') (Theta (atPoint (phiC S F) q'))
          (Scales.τ₀ (Is N).P)
    rw [e]; exact this
  have hτe : 0 ≤ |Scales.τ₀ (Is N).P| * S.err := mul_nonneg (abs_nonneg _) herr
  have hpt := hpwu N hN3 (K := Kt) (lo := Scales.rc (Is N).P / 2) (hi := 2 * Scales.rc (Is N).P) (k := 4)
    (fun q' ↦ torsionOf (Scales.τ₀ (Is N).P) (phiC S F) q') hKt hτe le_rfl htsm
    (ht3 N hN2 S hS hL F) q (by linarith) (sblkx_gsr_lt (Is N) q)
  have hcmp := h3 (torsionOf (Scales.τ₀ (Is N).P) (phiC S F) q)
  refine hcmp.trans ?_
  calc 2 * formNorm (atPoint (phiProd (Is N).P (Is N).AH) q) (torsionOf (Scales.τ₀ (Is N).P) (phiC S F) q)
      ≤ 2 * (C₀ * (Kt A₀ * (|Scales.τ₀ (Is N).P| * S.err))) := mul_le_mul_of_nonneg_left hpt (by norm_num)
    _ = |Scales.τ₀ (Is N).P| * ((2 * C₀ * Kt A₀) * S.err) := by ring
    _ ≤ |Scales.τ₀ (Is N).P| * (max X1 (2 * C₀ * Kt A₀) * S.err) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) herr) (abs_nonneg _)

end Approx
end EinsteinSmallDiameter
