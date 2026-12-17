import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsionAux6
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesDefs
import EinsteinSmallDiameter.Approx.ChartNormLam
import EinsteinSmallDiameter.Approx.AtlasPartsAux3
import EinsteinSmallDiameter.Existence.BlowupEquationAux

/-!
# Positivity and metric lower bound of the `ω`-reading in a core chart (helpers of `sblt_torsion_band`)
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil ChartNorm

/-- If the scaled `φ_prod`-reading in a chart is positive and `ω` is pointwise `δ`-close to `φ_prod` in the metric of
`φ_prod`, then the scaled `ω`-reading is positive with metric `≥ (4A)⁻¹` (`δ` is the constant of `sbltP_pos_close1`). -/
theorem sbltB_chart_metric (I : ConstructionInput) (Φ : E7 → CoreCover I.P I.AH) (s A δ : ℝ) (hs : 0 < s)
    (hδ : ∀ (w η : Alt 3), IsPositive w → formNorm w η ≤ δ →
      IsPositive (w + η) ∧ ∀ α : Alt 1, formNorm (w + η) α ≤ 2 * formNorm w α)
    (om : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3) (hA : 0 < A)
    (hlow : ∀ p ∈ ball (0 : E7) 1, ∀ v : E7,
      A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p) v‖ ^ 2)
    (hpos : ∀ p ∈ ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p))
    (hclose : ∀ p ∈ ball (0 : E7) 1, formNorm (atPoint (phiProd I.P I.AH) (Φ p))
      (atPoint om (Φ p) - atPoint (phiProd I.P I.AH) (Φ p)) ≤ δ) :
    ∀ p ∈ ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Φ om p) ∧ ∀ v : E7,
      (4 * A)⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ om p) v‖ ^ 2 := by
  intro p hp
  have hinv := Existence.be_inv_of_pos (s := s) (phiProd I.P I.AH) (hpos p hp)
  set T : E7 →L[ℝ] E7 := mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ p with hT
  have hinvT : T.IsInvertible := hinv
  obtain ⟨e1, he1⟩ := hinvT
  let B : E7 ≃L[ℝ] E7 := e1.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 s⁻¹ (inv_ne_zero hs.ne')))
  have hB : (B : E7 →L[ℝ] E7) = s⁻¹ • T := by
    refine ContinuousLinearMap.ext fun x => ?_
    have h1 : (e1 : E7 →L[ℝ] E7) x = T x := congrArg (fun L => L x) he1
    show s⁻¹ • (e1 x) = s⁻¹ • T x
    rw [← h1]; rfl
  set w : Alt 3 := atPoint (phiProd I.P I.AH) (Φ p) with hw
  set u : Alt 3 := atPoint om (Φ p) with hu
  have hread : ∀ (x : Alt 3), s⁻¹ ^ 3 • x.compContinuousLinearMap T = pullAlt (B : E7 →L[ℝ] E7) x := by
    intro x
    rw [hB, cn_pullAlt_scalar]
    rfl
  have e1' : s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p = pullAlt (B : E7 →L[ℝ] E7) w := hread w
  have e2' : s⁻¹ ^ 3 • chartReading Φ om p = pullAlt (B : E7 →L[ℝ] E7) u := hread u
  have hwpos : IsPositive w := apa_phiProd_pos I.P I.AH (Φ p)
  have hsplit : u = w + (u - w) := by abel
  have hnat := bfA_formNorm_natural hwpos B (u - w)
  obtain ⟨hp1, hp2⟩ := hδ w (u - w) hwpos (hclose p hp)
  have hup : IsPositive u := by rw [hsplit]; exact hp1
  have hupos : IsPositive (pullAlt (B : E7 →L[ℝ] E7) u) := isPositive_pullAlt hup B
  rw [e2']
  refine ⟨hupos, fun v => ?_⟩
  have hRprod : IsPositive (pullAlt (B : E7 →L[ℝ] E7) w) := isPositive_pullAlt hwpos B
  have hsplit' : pullAlt (B : E7 →L[ℝ] E7) u =
      pullAlt (B : E7 →L[ℝ] E7) w + pullAlt (B : E7 →L[ℝ] E7) (u - w) := by
    rw [← sblo_aux_pullAlt_add]; congr 1
  have hcov : ∀ α : Alt 1, formNorm (pullAlt (B : E7 →L[ℝ] E7) u) α ≤ 2 * formNorm (pullAlt (B : E7 →L[ℝ] E7) w) α := by
    have hclose' : formNorm (pullAlt (B : E7 →L[ℝ] E7) w) (pullAlt (B : E7 →L[ℝ] E7) (u - w)) ≤ δ := by
      rw [hnat]; exact hclose p hp
    obtain ⟨-, h2⟩ := hδ (pullAlt (B : E7 →L[ℝ] E7) w) (pullAlt (B : E7 →L[ℝ] E7) (u - w)) hRprod hclose'
    rw [hsplit']; exact h2
  have hm := sbltP_metric hRprod hupos hcov v
  have hl := hlow p hp v
  rw [e1'] at hl
  have hn : 0 ≤ ‖(frame (pullAlt (B : E7 →L[ℝ] E7) u) : E7 ≃L[ℝ] E7) v‖ := norm_nonneg _
  have : ‖(frame (pullAlt (B : E7 →L[ℝ] E7) w) : E7 ≃L[ℝ] E7) v‖ ^ 2 ≤
      4 * ‖(frame (pullAlt (B : E7 →L[ℝ] E7) u) : E7 ≃L[ℝ] E7) v‖ ^ 2 := by
    nlinarith [norm_nonneg ((frame (pullAlt (B : E7 →L[ℝ] E7) w) : E7 ≃L[ℝ] E7) v)]
  have h4A : (4 * A)⁻¹ * ‖v‖ ^ 2 = (A⁻¹ * ‖v‖ ^ 2) / 4 := by field_simp
  rw [h4A]
  linarith

end Approx
end EinsteinSmallDiameter
