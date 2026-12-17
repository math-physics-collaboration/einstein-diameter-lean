import EinsteinSmallDiameter.Approx.ShellBoundsLeavesGlueAux4
import EinsteinSmallDiameter.Existence.BlowupFlatAuxA1
import EinsteinSmallDiameter.Existence.ThetaSmooth

/-!
# Helpers for `ShellBoundsLeavesGlue`: `sblg_shellTorsion`
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

variable (I : ConstructionInput)

/-- Naturality of the torsion norm under a local diffeomorphism at a point. -/
theorem sblga_torsion_nat {X : Type} [TopologicalSpace X] [ChartedSpace E7 X] [IsManifold 𝓘(ℝ, E7) ∞ X]
    {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘(ℝ, E7) ∞ M]
    (g : X → M) (q : X) (hgs : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ g)
    (hg : IsLocalDiffeomorphAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ g q)
    (φ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 3) (hφ : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φ)
    (hpos : IsPositive (φ (g q))) (τ : ℝ) :
    formNorm (atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) g φ) q)
      (atPoint (k := 4) (TauCeti.mextDeriv (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) g φ)) q -
        τ • Theta (atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) g φ) q)) =
    formNorm (φ (g q)) (atPoint (k := 4) (TauCeti.mextDeriv φ) (g q) - τ • Theta (φ (g q))) := by
  obtain ⟨B0, hB⟩ := hg.isInvertible_mfderiv (by simp)
  let B : E7 ≃L[ℝ] E7 := B0
  have hψ : atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) g φ) q =
      pullAlt (B : E7 →L[ℝ] E7) (atPoint (k := 3) φ (g q)) := by
    ext v
    show φ (g q) (fun i => mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) g q (v i)) = _
    rw [← hB]; rfl
  have hd : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) g (TauCeti.mextDeriv φ) q =
      TauCeti.mextDeriv (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) g φ) q :=
    TauCeti.mpullback_mextDeriv_at (hgs.of_le (by simp) q)
      ((TauCeti.isSmoothForm_def 1 φ).mp (hφ.of_le (by simp)) (g q))
  have hd' : atPoint (k := 4) (TauCeti.mextDeriv (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) g φ)) q =
      pullAlt (B : E7 →L[ℝ] E7) (atPoint (k := 4) (TauCeti.mextDeriv φ) (g q)) := by
    show TauCeti.mextDeriv (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) g φ) q = _
    rw [← hd]
    ext v
    show TauCeti.mextDeriv φ (g q) (fun i => mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) g q (v i)) = _
    rw [← hB]; rfl
  rw [hψ, hd', Theta_pullAlt (w := atPoint (k := 3) φ (g q)) hpos B]
  have e : pullAlt (B : E7 →L[ℝ] E7) (atPoint (k := 4) (TauCeti.mextDeriv φ) (g q)) -
      τ • pullAlt (B : E7 →L[ℝ] E7) (Theta (atPoint (k := 3) φ (g q))) =
      pullAlt (B : E7 →L[ℝ] E7) (atPoint (k := 4) (TauCeti.mextDeriv φ) (g q) -
        τ • Theta (atPoint (k := 3) φ (g q))) := by
    ext v; simp [pullAlt]
  rw [e]
  exact bfA_formNorm_natural hpos B _

theorem sblga_shellTorsion {K : ℝ → ℝ} (Cf : CoverForms I K)
    (φ : TauCeti.RoughForm 𝓘(ℝ, E7) I.sevenManifold.M ℝ 3) (hsm : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φ)
    (hB : ∀ p, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) φ) p = atPoint Cf.φB p)
    (hC : ∀ F q, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap I F) φ) q = atPoint (Cf.φC F) q) :
    ∀ x : I.sevenManifold.M, Scales.rc I.P ≤ I.rM x → I.rM x ≤ 2 * Scales.rc I.P →
      formNorm (φ x) (atPoint (k := 4) (TauCeti.mextDeriv φ) x - Scales.τ₀ I.P • Theta (φ x)) ≤
        |Scales.τ₀ I.P| * Cf.err := by
  intro x hx1 hx2
  have hpos := sblga_positive I Cf φ hB hC
  by_cases hx : I.rM x < I.P.r1
  · obtain ⟨F, q, rfl⟩ := coreMap_onto I x hx
    have hrad := coreMap_radius I F q
    have hC' : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap I F) φ = Cf.φC F :=
      funext fun q ↦ hC F q
    rw [← sblga_torsion_nat (coreMap I F) q (coreMap_smooth I F) (coreMap_localDiffeo I F q) φ hsm
      (hpos _) (Scales.τ₀ I.P), hC']
    exact Cf.shell_torsionC F q (hrad ▸ hx1)
  · push Not at hx
    obtain ⟨p, rfl⟩ := bulkMap_onto I x (lt_of_lt_of_le I.P.R_lt_r1 hx)
    have hrad := bulkMap_radius I p
    have hB' : TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) φ = Cf.φB :=
      funext fun p ↦ hB p
    rw [← sblga_torsion_nat (bulkMap I) p (bulkMap_smooth I) (bulkMap_localDiffeo I p) φ hsm
      (hpos _) (Scales.τ₀ I.P), hB']
    exact Cf.shell_torsionB p (hrad ▸ hx1) (hrad ▸ hx2)

end Approx
end EinsteinSmallDiameter
