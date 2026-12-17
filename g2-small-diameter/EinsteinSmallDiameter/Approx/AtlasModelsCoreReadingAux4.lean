import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux2

/-!
# AtlasModelsCoreReadingAux4: `close3` in a unit chart with `RefPhi`

`coRA_G_close`: for a globally smooth chart `Φ : ℝ⁷ → CoreCover` lying in `{g_s r_Y < r_c}` and the `RefPhi` bounds of the
reading of `φ_prod` at a scale `s' ≤ g_s`, the scaled difference `G = s'⁻³ Φ^*(coreMap^*φ_app − φ_prod)` is smooth on `ℝ⁷`
and its jets of order `≤ 3` on `B(0,1)` are `≤ |K(A)|·|err|` (`ApproxSolution.close3` + `jets_of_holder`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CoreReadingA4

open Construction Existence Nil Models Phi1RR2 AtlasCpt16

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The scaled difference `s'⁻³ Φ^*(coreMap^*φ_app − φ_prod)`. -/
noncomputable def coRA_G {Is : ℕ → ConstructionInput} (Sf : SolFamily Is) (k : ℕ) (F : Fam)
    (Φ : E7 → CoreCover (IK Sf k).P (IK Sf k).AH) (s' : ℝ) (q : E7) : Alt 3 :=
  s'⁻¹ ^ 3 • (chartReading Φ (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap (IK Sf k) F) (Sf.S k).φ) q -
    chartReading Φ (phiProd (IK Sf k).P (IK Sf k).AH) q)

theorem coRA_G_close {Is : ℕ → ConstructionInput} (Sf : SolFamily Is) (k : ℕ) (F : Fam)
    (Φ : E7 → CoreCover (IK Sf k).P (IK Sf k).AH) {s' A : ℝ} (hs' : 0 < s') (hs'g : s' ≤ (IK Sf k).P.gs)
    (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ)
    (hreg : ∀ p, (IK Sf k).P.gs * (IK Sf k).AH.r (Φ p).1.2 < Scales.rc (IK Sf k).P)
    (hA : RefPhi (phiProd (IK Sf k).P (IK Sf k).AH) Φ s' A) :
    ContDiff ℝ ∞ (coRA_G Sf k F Φ s') ∧
      ∀ q ∈ ball (0 : E7) 1, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (coRA_G Sf k F Φ s') q‖ ≤ |Sf.K A| * |(Sf.S k).err| := by
  have hf0 : ContMDiff 𝓘₇ 𝓘₇ ∞ (coreMap (IK Sf k) F) := coreMap_smooth _ F
  have hωsm : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap (IK Sf k) F) (Sf.S k).φ) :=
    (Sf.S k).smooth.mpullback hf0
  have hcd : ContDiff ℝ ∞ (coRA_G Sf k F Φ s') := by
    have h1 := reading_cd_top Φ hΦ _ hωsm
    have h2 := reading_cd_top Φ hΦ _ (phiProd_smooth (IK Sf k).P (IK Sf k).AH)
    exact (h1.sub h2).const_smul _
  refine ⟨hcd, ?_⟩
  have hrc : 0 < Scales.rc (IK Sf k).P := by
    unfold Scales.rc; linarith [(IK Sf k).P.LT_pos]
  have hreg' : ∀ p ∈ ball (0 : E7) 1, (IK Sf k).P.gs * (IK Sf k).AH.r (Φ p).1.2 ≤ 2 * Scales.rc (IK Sf k).P ∧
      s' ≤ max (IK Sf k).P.gs ((IK Sf k).P.gs * (IK Sf k).AH.r (Φ p).1.2) :=
    fun p _ => ⟨(hreg p).le.trans (by linarith), hs'g.trans (le_max_left _ _)⟩
  have hcl := (Sf.S k).close3 F Φ s' A hs' hΦ hreg' hA.2.1 (fun p hp v => (hA.2.2 p hp).2 v)
    (fun p hp => (hA.2.2 p hp).1)
  have hcl' : holderENormOn 3 0 (ball 0 1) (coRA_G Sf k F Φ s') ≤ ENNReal.ofReal (|Sf.K A| * |(Sf.S k).err|) := by
    refine hcl.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← abs_mul]; exact le_abs_self _
  intro q hq j hj
  exact jets_of_holder (by positivity) hcl' j hj q hq

end CoreReadingA4
end Approx
end EinsteinSmallDiameter
