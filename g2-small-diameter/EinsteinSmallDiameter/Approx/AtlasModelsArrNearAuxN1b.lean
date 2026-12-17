import EinsteinSmallDiameter.Approx.AtlasModelsArrNear1

/-!
# Array near-plane: lemma `arrN_chartRef` ((N-a))
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNear

open Construction Existence Nil Models AHEndModel EndDefs

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

theorem n1_ghptG {P : Params} {AH : AtiyahHitchinData} {north : Bool} {x₀ : E3} {s hi : ℝ}
    (h : GHPt P AH north x₀ s hi) : GHPtG P AH north x₀ s hi := by
  obtain ⟨hs, hR, hsl, hhi, hd⟩ := h
  have := AH.two_lt_R₁
  refine ⟨hs, by linarith, hsl, hhi, ?_⟩
  have := norm_nonneg x₀
  split_ifs at hd ⊢ <;> linarith

theorem n1_read {I : ConstructionInput} (Φ : E7 → CoreCover I.P I.AH) (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ)
    (Ech : E7 → E3 × I.AH.Y) (hval : ∀ w ∈ ball (0 : E7) 1, (Φ w).1 = Ech w) {p : E7}
    (hp : p ∈ ball (0 : E7) 1) :
    chartReading Φ (phiProd I.P I.AH) p = chartReading Ech (phiProdX I.P I.AH) p := by
  have h1 : phiProd I.P I.AH = fun q : CoreCover I.P I.AH => phiProdX I.P I.AH q.1 := funext (phiProd_eq_X _ _)
  rw [h1, ← chartReading_val (coreCoverOpens I.P I.AH) _ _ hΦ p]
  have hev : (Subtype.val ∘ Φ) =ᶠ[nhds p] Ech := by
    filter_upwards [isOpen_ball.mem_nhds hp] with y hy using hval y hy
  unfold chartReading
  rw [hev.mfderiv_eq]
  have hp' := hev.eq_of_nhds
  rw [hp']
  rfl

theorem arrN_chartRef_aux (hI : FamilyScales Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ (N : ℕ) (Φ : E7 → CoreCover (Is N).P (Is N).AH) (n₀ : E3) (north : Bool) (x₀ : E3)
      (ψ₀ s' : ℝ), ContMDiff 𝓘₇ 𝓘₇ ∞ Φ → GHPt (Is N).P (Is N).AH north x₀ s' (2 * Scales.rc (Is N).P) →
      2 * s' ≤ (Is N).P.gs * ‖x₀‖ →
      (∀ w ∈ ball (0 : E7) 1, (Φ w).1 = endChartU (Is N).P (Is N).AH n₀ north x₀ ψ₀ s' w) →
      (∀ q ∈ ball (0 : E7) 1, (Is N).P.gs * (Is N).AH.r (Φ q).1.2 ≤ 2 * Scales.rc (Is N).P ∧
        s' ≤ max (Is N).P.gs ((Is N).P.gs * (Is N).AH.r (Φ q).1.2)) ∧
      RefPhi (phiProd (Is N).P (Is N).AH) Φ s' A₀ := by
  obtain ⟨A₀, hA, hmain⟩ := phiProdX_refPhi_end_proofG hI (fun N => (hY N).trans (hY 0).symm)
  refine ⟨A₀, hA, fun N Φ n₀ north x₀ ψ₀ s' hΦ hG hs hval => ?_⟩
  have hGG := n1_ghptG hG
  have hg := (Is N).P.gs_pos
  have hRef := hmain N n₀ north x₀ ψ₀ s' hGG
  have hR := (Is N).AH.two_lt_R₁
  have hx0 : 2 * (Is N).AH.R₁ < ‖x₀‖ := hG.2.1
  refine ⟨fun q hq => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := u1_gh_ballG (Is N).P (Is N).AH north x₀ ψ₀ s' _ hGG (q) hq
    have hrad : (Is N).AH.r (endChartU (Is N).P (Is N).AH n₀ north x₀ ψ₀ s' q).2 = sqNorm (ghF (Is N).P north x₀ ψ₀ s' (wProj q)) :=
      (Is N).AH.r_endMap _ (by linarith)
    rw [hval q hq, hrad]
    have hlt : (Is N).P.gs * (Is N).AH.r (Φ q).1.2 < (Is N).P.r1 := (Φ q).2
    have hr1 : (Is N).P.r1 = 2 * Scales.rc (Is N).P := by
      rw [hI.r1_eq N]; unfold Scales.rc; ring
    rw [show (Φ q).1.2 = (endChartU (Is N).P (Is N).AH n₀ north x₀ ψ₀ s' q).2 by rw [hval q hq]] at hlt
    rw [hrad] at hlt
    refine ⟨by linarith, le_max_of_le_right ?_⟩
    have : (Is N).P.gs * (7 / 8 * ‖x₀‖) ≤ (Is N).P.gs * sqNorm (ghF (Is N).P north x₀ ψ₀ s' (wProj q)) :=
      mul_le_mul_of_nonneg_left h1 hg.le
    nlinarith
  · have hread : ∀ p ∈ ball (0 : E7) 1, s'⁻¹ ^ 3 • chartReading Φ (phiProd (Is N).P (Is N).AH) p =
        s'⁻¹ ^ 3 • chartReading (endChartU (Is N).P (Is N).AH n₀ north x₀ ψ₀ s') (phiProdX (Is N).P (Is N).AH) p := fun p hp ↦ by
      rw [n1_read Φ hΦ _ hval hp]
    obtain ⟨hC, hH, hP⟩ := hRef
    refine ⟨hC.congr (fun p hp ↦ hread p hp), ?_, fun p hp ↦ ?_⟩
    · rw [holderENormOn_congr_open 3 0 isOpen_ball hread]
      exact hH
    · rw [hread p hp]
      exact hP p hp

end ArrNear
end Approx
end EinsteinSmallDiameter
