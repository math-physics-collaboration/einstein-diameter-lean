import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCoreAux5
import EinsteinSmallDiameter.Approx.AtlasPartsAux7
import EinsteinSmallDiameter.Approx.ShellBoundsDiamAux
import EinsteinSmallDiameter.Approx.ShellReduceAux7
import EinsteinSmallDiameter.Approx.ShellBoundsAux2
import EinsteinSmallDiameter.Approx.AtlasMemberAux3

/-!
# Helpers 6: the `Θ`-term of the shell torsion in an admissible chart

For a positive smooth `ω₃` with `|ω₃ − φ_prod|_{φ_prod} ≤ δ` pointwise and `CoreChartSmall Kc lo hi (ω₃ − φ_prod) 3 e`
(`e ≤ 1`), the form `c(Θ(ω₃) − Θ(φ_prod))` satisfies `CoreChartSmall Kθ lo hi · 2 (c e)` with `Kθ` depending on `Kc` only
(`apa5_theta_comp` on the scaled readings; metric two-sided bound from `exists_formInner_add_two_sided`).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

/-- A positive reading forces the differential of the chart to be invertible. -/
theorem sblkx_inv_of_reading {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] (Φ : E7 → M)
    (om : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ 3) (p : E7) {s : ℝ} (hs : 0 < s)
    (hP : IsPositive (s⁻¹ ^ 3 • chartReading Φ om p)) : (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ p).IsInvertible := by
  have h1 : IsPositive (s ^ 3 • (s⁻¹ ^ 3 • chartReading Φ om p)) := csAux_isPositive_smul hP hs.ne'
  have e : s ^ 3 • (s⁻¹ ^ 3 • chartReading Φ om p) = chartReading Φ om p := by
    rw [smul_smul, ← mul_pow, mul_inv_cancel₀ hs.ne', one_pow, one_smul]
  rw [e] at h1
  exact amem3_isInv_of_inj _ (ShellReduceAux5.pullAlt_pos_inj (W := om (Φ p)) h1)

/-- `formNorm` is invariant under the scaled reading. -/
theorem sblkx_formNorm_reading {T : E7 →L[ℝ] E7} (hT : T.IsInvertible) {w : Alt 3} (hw : IsPositive w) (η : Alt 3)
    {s : ℝ} (hs : 0 < s) :
    formNorm (s⁻¹ ^ 3 • pullAlt T w) (s⁻¹ ^ 3 • pullAlt T η) = formNorm w η := by
  obtain ⟨B, rfl⟩ := hT
  have hW : IsPositive (pullAlt (B : E7 →L[ℝ] E7) w) := csAux_isPositive_pullAlt hw B
  have ht : 0 < s⁻¹ := inv_pos.2 hs
  have h1 := bfA_formNorm_scale hW ht (s⁻¹ ^ 3 • pullAlt (B : E7 →L[ℝ] E7) η)
  have h2 : ∀ (c : ℝ) (β : Alt 3), formNorm (pullAlt (B : E7 →L[ℝ] E7) w) (c • β) =
      |c| * formNorm (pullAlt (B : E7 →L[ℝ] E7) w) β := by
    intro c β
    unfold formNorm
    have : pullAlt (((frame (pullAlt (B : E7 →L[ℝ] E7) w)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (c • β) =
        c • pullAlt (((frame (pullAlt (B : E7 →L[ℝ] E7) w)).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) β := by
      ext v; rfl
    rw [this, norm_smul, Real.norm_eq_abs]
  rw [h1, h2, bfA_formNorm_natural hw B η, abs_of_pos (pow_pos ht 3), inv_inv, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ hs.ne', one_pow, one_mul]

/-- Lowering the order of a Hölder norm: `C³ ⇒ C²` with the constant `5`. -/
theorem sblkx_hold_lower {s : Set E7} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E7 → F} {M : ℝ}
    (hM : 0 ≤ M) (h : holderENormOn 3 0 s f ≤ ENNReal.ofReal M) :
    holderENormOn 2 0 s f ≤ ENNReal.ofReal (5 * M) := by
  have := ShellReduceAux7.holder_of_jets (s := s) (f := f) (j := 2) hM (fun i hi x hx ↦ by
    have h1 := (AtlasPartsAux4.apa4_it_le 3 0 f (s := s) (j := i) (by omega) hx).trans h
    rwa [← ofReal_norm_eq_enorm, ENNReal.ofReal_le_ofReal_iff hM] at h1)
  convert this using 2
  norm_num

/-- The scaled reading is additive: `ω₃ = φ_prod + (ω₃ − φ_prod)`. -/
theorem sblkx_reading_add (I : ConstructionInput) (om3 : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3)
    (Φ : E7 → CoreCover I.P I.AH) (p : E7) :
    chartReading Φ om3 p = chartReading Φ (phiProd I.P I.AH) p +
      chartReading Φ (fun q ↦ (atPoint om3 q - atPoint (phiProd I.P I.AH) q : Alt 3)) p := by
  unfold chartReading
  ext v
  show om3 (Φ p) (fun i ↦ mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ p (v i)) =
    phiProd I.P I.AH (Φ p) (fun i ↦ mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ p (v i)) +
      (om3 (Φ p) - phiProd I.P I.AH (Φ p)) (fun i ↦ mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ p (v i))
  rw [ContinuousAlternatingMap.sub_apply]
  ring

end Approx
end EinsteinSmallDiameter
