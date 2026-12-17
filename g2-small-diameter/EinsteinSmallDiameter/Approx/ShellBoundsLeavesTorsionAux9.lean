import EinsteinSmallDiameter.Approx.ShellBoundsLeavesDefs
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsionAux2
import EinsteinSmallDiameter.Approx.AtlasPartsAux3
import EinsteinSmallDiameter.Approx.SolutionParts

/-!
# Naturality of the torsion under a local lift (helpers of `sblt_torsion_band`)
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Naturality of `T₁` under a lift `ℓ` along which `φ_add` pulls back to `om` on an open set (pointwise, at `q`). -/
theorem sbltB_T1_local (I : ConstructionInput) (τ : ℝ) (hφs : TauCeti.IsSmoothForm 𝓘₇ ∞ (phiAdd I))
    (om : TauCeti.RoughForm 𝓘₇ (CoreCover I.P I.AH) ℝ 3) (q : CoreCover I.P I.AH)
    (U : Set (CoreCover I.P I.AH)) (hU : IsOpen U) (hqU : q ∈ U) (ℓ : CoreCover I.P I.AH → BulkCover I.D)
    (hℓ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ ℓ U)
    (hℓφ : ∀ q' ∈ U, atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ ℓ (phiAdd I)) q' = atPoint om q')
    (hpos : IsPositive (atPoint (phiAdd I) (ℓ q))) (hinv : (mfderiv 𝓘₇ 𝓘₇ ℓ q).IsInvertible) :
    atPoint (k := 4) (torsionOf τ om) q =
      atPoint (k := 4) (TauCeti.mpullback 𝓘₇ 𝓘₇ ℓ (torsionOf τ (phiAdd I))) q := by
  obtain ⟨B0, hB⟩ := hinv
  let B : E7 ≃L[ℝ] E7 := B0
  have hψ : atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ ℓ (phiAdd I)) q =
      pullAlt (B : E7 →L[ℝ] E7) (atPoint (k := 3) (phiAdd I) (ℓ q)) := by
    ext v
    show phiAdd I (ℓ q) (fun i => mfderiv 𝓘₇ 𝓘₇ ℓ q (v i)) = _
    rw [← hB]; rfl
  have hω : atPoint om q = pullAlt (B : E7 →L[ℝ] E7) (atPoint (k := 3) (phiAdd I) (ℓ q)) := by
    rw [← hψ]; exact (hℓφ q hqU).symm
  have hd : atPoint (k := 4) (TauCeti.mextDeriv om) q =
      atPoint (k := 4) (TauCeti.mextDeriv (TauCeti.mpullback 𝓘₇ 𝓘₇ ℓ (phiAdd I))) q := by
    refine TauCeti.mextDeriv_congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hqU] with y hy
    exact (hℓφ y hy).symm
  have hnat : TauCeti.mpullback 𝓘₇ 𝓘₇ ℓ (TauCeti.mextDeriv (phiAdd I)) q =
      TauCeti.mextDeriv (TauCeti.mpullback 𝓘₇ 𝓘₇ ℓ (phiAdd I)) q :=
    TauCeti.mpullback_mextDeriv_at ((hℓ.contMDiffAt (hU.mem_nhds hqU)).of_le (by simp))
      ((TauCeti.isSmoothForm_def 1 (phiAdd I)).mp (hφs.of_le (by simp)) (ℓ q))
  have hΘ : Theta (atPoint om q) = pullAlt (B : E7 →L[ℝ] E7) (Theta (atPoint (k := 3) (phiAdd I) (ℓ q))) := by
    rw [hω]; exact Theta_pullAlt hpos B
  ext v
  have e1 : (atPoint (k := 4) (TauCeti.mpullback 𝓘₇ 𝓘₇ ℓ (torsionOf τ (phiAdd I))) q) v =
      (torsionOf τ (phiAdd I) (ℓ q)) (fun i => mfderiv 𝓘₇ 𝓘₇ ℓ q (v i)) := rfl
  rw [e1]
  have e2 : (atPoint (k := 4) (torsionOf τ om) q) v =
      (atPoint (k := 4) (TauCeti.mextDeriv om) q) v - τ * (Theta (atPoint om q)) v := by
    rfl
  rw [e2, hd, hΘ]
  have e3 : (torsionOf τ (phiAdd I) (ℓ q)) (fun i => mfderiv 𝓘₇ 𝓘₇ ℓ q (v i)) =
      (atPoint (k := 4) (TauCeti.mextDeriv (phiAdd I)) (ℓ q)) (fun i => mfderiv 𝓘₇ 𝓘₇ ℓ q (v i)) -
        τ * (Theta (atPoint (k := 3) (phiAdd I) (ℓ q))) (fun i => mfderiv 𝓘₇ 𝓘₇ ℓ q (v i)) := by
    rfl
  rw [e3]
  have e4 : (TauCeti.mpullback 𝓘₇ 𝓘₇ ℓ (TauCeti.mextDeriv (phiAdd I)) q) v =
      (atPoint (k := 4) (TauCeti.mextDeriv (phiAdd I)) (ℓ q)) (fun i => mfderiv 𝓘₇ 𝓘₇ ℓ q (v i)) := rfl
  have e5 : (atPoint (k := 4) (TauCeti.mextDeriv (TauCeti.mpullback 𝓘₇ 𝓘₇ ℓ (phiAdd I))) q) v =
      (TauCeti.mpullback 𝓘₇ 𝓘₇ ℓ (TauCeti.mextDeriv (phiAdd I)) q) v := by
    rw [hnat]; rfl
  rw [e5, e4]
  have e6 : (pullAlt (B : E7 →L[ℝ] E7) (Theta (atPoint (k := 3) (phiAdd I) (ℓ q)))) v =
      (Theta (atPoint (k := 3) (phiAdd I) (ℓ q))) (fun i => mfderiv 𝓘₇ 𝓘₇ ℓ q (v i)) := by
    rw [← hB]; rfl
  rw [e6]

end Approx
end EinsteinSmallDiameter
