import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN4T1c

/-!
# `arrN_GE`, term (a): Atiyah–Hitchin against Taub–NUT on the whole end range

`n4_prodTN`: in the unwrapped end chart with centre `GHPt … (2r_c)` (only `2R₁ < |x₀|` below) and `2s ≤ g_s|x₀|`,
`endCorePull φ_prodX − φ_prod^TN` reads `≤ C/|x₀|` with three derivatives.
Plan: for `|x₀| ≥ R₀` (large constant) copy `Phi1RR2.matching_end_main` stopping before the shell comparison
(`D = 1024 BM²·(η/|x₀|²)` with any fixed `η`, e.g. `error_small … 1`; `IsTNTriple` from the existing `exists_WTNY`-type lemma;
`endCorePull (phiProdTNX WT) = endPhiTN` on `{|z|² > 2R₁}` as in `X3d.phiCoreTN_pullsTo_X3` (`lam_pull`, `yform_pull`));
for `2R₁ < |x₀| ≤ R₀` both readings are bounded (`phiProdX_refPhi_end` through `bridge_read`-type germ identity
`ghReadW (endCorePull om) = s⁻³ chartReading endChartU om`, and `read_phiTN` + jets of `PhiPhat` from `jb_LamC`, `jb_W2q`,
`jb_wedge_oc`, `jb_wedge_oc_oc2`), so the bound is `≤ C R₀/|x₀|`.
-/

open scoped ContDiff Manifold ENNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNearN4

open Construction Existence Nil AHEndModel Models EndDefs

theorem n4_prodTN {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ N, N₀ ≤ N → ∀ (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ),
      GHPt (Is N).P (Is N).AH north x₀ s (2 * Scales.rc (Is N).P) → 2 * s ≤ (Is N).P.gs * ‖x₀‖ →
      EndReadU (Is N).P n₀ north x₀ ψ₀ s (k := 3)
        (fun w ↦ endCorePull (Is N).AH (phiProdX (Is N).P (Is N).AH) w - endPhiTN (Is N).P w.1 w.2) 3
        (C / ‖x₀‖) := by
  obtain ⟨CL, hCL0, hL⟩ := n4a_large (Is 0).AH
  obtain ⟨CB, hCB0, hB⟩ := n4a_bdd (Is 0).AH
  obtain ⟨WT, hWT⟩ := exists_WTNY (Is 0).AH
  have hR := (Is 0).AH.two_lt_R₁
  refine ⟨CL + CB * (3 * (Is 0).AH.R₁), 0, by positivity, fun N _ n₀ north x₀ ψ₀ s h _ ↦ ?_⟩
  have key : ∀ AH : AtiyahHitchinData, AH = (Is 0).AH → GHPt (Is N).P AH north x₀ s (2 * Scales.rc (Is N).P) →
      EndReadU (Is N).P n₀ north x₀ ψ₀ s (k := 3)
        (fun w ↦ endCorePull AH (phiProdX (Is N).P AH) w - endPhiTN (Is N).P w.1 w.2) 3
        ((CL + CB * (3 * (Is 0).AH.R₁)) / ‖x₀‖) := by
    intro AH hAH h'
    subst hAH
    have hx0 : 0 < ‖x₀‖ := by have := h'.2.1; linarith
    by_cases h3 : 3 * (Is 0).AH.R₁ ≤ ‖x₀‖
    · refine n4a_mono (hL WT hWT _ n₀ north x₀ ψ₀ s h' h3) ?_
      exact div_le_div_of_nonneg_right (by nlinarith) hx0.le
    · refine n4a_mono (hB _ n₀ north x₀ ψ₀ s h') ?_
      rw [le_div_iff₀ hx0]
      push_neg at h3
      nlinarith
  exact key (Is N).AH (hY N) h

end ArrNearN4
end Approx
end EinsteinSmallDiameter
