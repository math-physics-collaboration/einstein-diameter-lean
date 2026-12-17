import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd22

/-!
# Phi1RefReadingEnd23: `phi1X_refOm_end` (proof; the lemma in `Phi1RefReading.lean` refers to it)
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem QS_smul (c ρ' a : ℝ) (M1 M2 : E7 → Alt 1) (Ps : E7 → Alt 3) (p : E7) :
    QS c ρ' (fun q ↦ a • M1 q) (fun q ↦ a • M2 q) (fun q ↦ a • Ps q) p = a • QS c ρ' M1 M2 Ps p := by
  unfold QS
  simp only [ContinuousAlternatingMap.wedge_smul_left]
  module

theorem phi1X_end_main (AH : AtiyahHitchinData) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ),
      GHPt P AH north x₀ s (2 * Scales.rc P) → P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi →
      RefOm (Scales.mt P • phi1X P AH) (endChartU P AH n₀ north x₀ ψ₀ s) s (C * Scales.ε P) 3 := by
  obtain ⟨CMu, hCMu0, hCMu⟩ := jb_Yend_mu AH
  obtain ⟨CPs, hCPs0, hCPs⟩ := jb_Yend_psi AH
  obtain ⟨CQ, hCQ0, hCQ⟩ := jb_QS (1 / 64) (1 / 8) CMu CPs (by norm_num) (by norm_num) hCMu0 hCPs0
  refine ⟨6 * CQ, by positivity, fun P n₀ north x₀ ψ₀ s h hgs ↦ ?_⟩
  have hR := AH.two_lt_R₁
  have hr1 : 1 ≤ ‖x₀‖ := by have := h.2.1; linarith
  have hr0 : 0 < ‖x₀‖ := by linarith
  have hs := h.1
  have hc := end_c_bound P AH north x₀ s h
  have hM : ∀ i : Fin 3, JB 3 (ball (0 : E7) 1)
      (fun q ↦ ‖x₀‖⁻¹ • Yend P AH north x₀ ψ₀ s (CoreCorrectionAux.muForm AH i).val q) CMu := fun i ↦ by
    have := (hCMu P north x₀ ψ₀ s _ h i).smul_const isOpen_ball ‖x₀‖⁻¹
    refine this.mono le_rfl (le_of_eq ?_)
    rw [abs_of_pos (inv_pos.2 hr0)]; field_simp
  have hPs : JB 3 (ball (0 : E7) 1) (fun q ↦ ‖x₀‖⁻¹ • Yend P AH north x₀ ψ₀ s (psiY AH) q) CPs := by
    have := (hCPs P north x₀ ψ₀ s _ h).smul_const isOpen_ball ‖x₀‖⁻¹
    refine this.mono le_rfl (le_of_eq ?_)
    rw [abs_of_pos (inv_pos.2 hr0)]; field_simp
  have hQ := hCQ (s * P.LT / (P.L2 * P.L3)) (1 / 8) _ _ _ hc (by norm_num) (hM 1) (hM 2) hPs
  have hread : ∀ y ∈ ball (0 : E7) 1,
      s⁻¹ ^ 3 • chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (Scales.mt P • phi1X P AH) y =
        (Scales.mt P * P.gs * ‖x₀‖) • QS (s * P.LT / (P.L2 * P.L3)) (1 / 8)
          (fun q ↦ ‖x₀‖⁻¹ • Yend P AH north x₀ ψ₀ s (CoreCorrectionAux.muForm AH 1).val q)
          (fun q ↦ ‖x₀‖⁻¹ • Yend P AH north x₀ ψ₀ s (CoreCorrectionAux.muForm AH 2).val q)
          (fun q ↦ ‖x₀‖⁻¹ • Yend P AH north x₀ ψ₀ s (psiY AH) q) y := by
    intro y hy
    rw [reading_phi1X_end P AH n₀ north x₀ ψ₀ s _ h hy]
    have e1 : (fun q ↦ Yend P AH north x₀ ψ₀ s (CoreCorrectionAux.muForm AH 1).val q) =
        (fun q ↦ ‖x₀‖ • (‖x₀‖⁻¹ • Yend P AH north x₀ ψ₀ s (CoreCorrectionAux.muForm AH 1).val q)) := by
      funext q; rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
    have e2 : (fun q ↦ Yend P AH north x₀ ψ₀ s (CoreCorrectionAux.muForm AH 2).val q) =
        (fun q ↦ ‖x₀‖ • (‖x₀‖⁻¹ • Yend P AH north x₀ ψ₀ s (CoreCorrectionAux.muForm AH 2).val q)) := by
      funext q; rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
    have e3 : (fun q ↦ Yend P AH north x₀ ψ₀ s (psiY AH) q) =
        (fun q ↦ ‖x₀‖ • (‖x₀‖⁻¹ • Yend P AH north x₀ ψ₀ s (psiY AH) q)) := by
      funext q; rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
    rw [e1, e2, e3, QS_smul, smul_smul]
  have hJB := hQ.smul_const isOpen_ball (Scales.mt P * P.gs * ‖x₀‖)
  have hJB' : JB 3 (ball (0 : E7) 1)
      (fun y ↦ s⁻¹ ^ 3 • chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (Scales.mt P • phi1X P AH) y)
      (|Scales.mt P * P.gs * ‖x₀‖| * CQ) := hJB.congr isOpen_ball (fun y hy ↦ (hread y hy).symm)
  refine ⟨hJB'.1, ?_⟩
  have hmt := mt_nonneg' P
  have hgs0 := P.gs_pos
  have hLT := P.LT_pos
  have ha0 : 0 ≤ Scales.mt P * P.gs * ‖x₀‖ := by positivity
  have hrc : Scales.rc P = P.LT / 8 := rfl
  have ha : Scales.mt P * P.gs * ‖x₀‖ ≤ Scales.ε P := by
    have h1 : P.gs * ‖x₀‖ ≤ P.LT / 4 := by
      have := h.2.2.2.1; rw [hrc] at this; linarith
    have h2 : Scales.mt P * P.gs * ‖x₀‖ ≤ Scales.mt P * (P.LT / 4) := by
      calc Scales.mt P * P.gs * ‖x₀‖ = Scales.mt P * (P.gs * ‖x₀‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hmt
    have hpi := Real.pi_pos
    have hpi4 := Real.pi_le_four
    unfold Scales.ε
    rw [le_div_iff₀ hLT]
    have h3 : Scales.mt P * P.gs * ‖x₀‖ * P.LT ≤ Scales.mt P * (P.LT / 4) * P.LT :=
      mul_le_mul_of_nonneg_right h2 hLT.le
    refine h3.trans ?_
    rw [hgs, le_div_iff₀ hpi]
    have h4 : 0 ≤ Scales.mt P * P.LT ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hpi4 h4]
  refine (ShellReduceAux7.holder_of_jets (by positivity) hJB'.2).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [abs_of_nonneg ha0]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right ha hCQ0]

end Phi1RR2

open Construction Existence Nil AHEndModel Models

/-- **`phi1X_refOm_end`** (statement of `Phi1RefReading.lean`): proof by `Phi1RR2.phi1X_end_main`. -/
theorem phi1X_refOm_end_proof {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ),
      GHPt (Is N).P (Is N).AH north x₀ s (2 * Scales.rc (Is N).P) →
      RefOm (Scales.mt (Is N).P • phi1X (Is N).P (Is N).AH) (endChartU (Is N).P (Is N).AH n₀ north x₀ ψ₀ s) s
        (C * Scales.ε (Is N).P) 3 := by
  obtain ⟨C, hC, hmain⟩ := Phi1RR2.phi1X_end_main (Is 0).AH
  have hgen : ∀ (AH : AtiyahHitchinData), AH = (Is 0).AH → ∀ (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3)
      (ψ₀ s : ℝ), GHPt P AH north x₀ s (2 * Scales.rc P) → P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi →
        RefOm (Scales.mt P • phi1X P AH) (endChartU P AH n₀ north x₀ ψ₀ s) s (C * Scales.ε P) 3 := by
    intro AH hAH
    subst hAH
    exact hmain
  exact ⟨C, hC, fun N n₀ north x₀ ψ₀ s h ↦ hgen (Is N).AH (hY N) (Is N).P n₀ north x₀ ψ₀ s h (hI.gs_eq N)⟩

end Approx
end EinsteinSmallDiameter
