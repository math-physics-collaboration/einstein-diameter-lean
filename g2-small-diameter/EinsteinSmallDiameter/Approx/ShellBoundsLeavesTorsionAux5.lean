import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsionAux4
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsionAux3
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesDefs
import EinsteinSmallDiameter.Approx.ShellReduceAux7
import EinsteinSmallDiameter.Approx.AtlasPartsAux4
import EinsteinSmallDiameter.Approx.AtlasPartsAux3

/-!
# `sblt_bulk_torsion_chart`

Chart-universal bulk torsion in a chart of the bulk cover smooth on the unit ball: `C²` bound of `s⁻⁴Φ^*T₁(φ_add)`.
Proof: `SBLTAux4.sbltM_core` (the proof of `ChartNorm.cn_chart_norm_main` with the unit ball and the scale `s`) applied to
`Φ ∘ σ` (`SBLTAux3.exists_squash`) near each point of the ball, then `ShellReduceAux7.holder_of_jets`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv BulkTorsion ChartNorm

variable {Is : ℕ → ConstructionInput}

namespace SBLTAux5

theorem bulk_torsion_chart (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (Kb : ℝ → ℝ) (N₀ : ℝ), (∀ A, 0 ≤ Kb A) ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ (Φ : E7 → BulkCover (Is N).D) (s A : ℝ), BulkAdmB (Is N) ((Is N).P.LT / 64) Φ s A →
      holderENormOn 2 0 (ball 0 1) (fun p ↦ s⁻¹ ^ 4 •
        chartReading Φ (torsionOf (Scales.τ₀ (Is N).P) (phiAdd (Is N))) p) ≤
        ENNReal.ofReal (Kb A * (|Scales.τ₀ (Is N).P| *
          (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)))) := by
  obtain ⟨Nf, Ct, hCt0, hcoreA⟩ := SBLTAux4.sbltM_core hI hF
  have hex : ∀ A : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, Nf ≤ N →
      ∀ (Φ : E7 → BulkCover (Is N).D), ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ → ∀ s : ℝ, 0 < s →
      ∀ U : Set E7, IsOpen U →
      (∀ q ∈ U, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D (Φ q)) ∧
        s ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D (Φ q))) →
      (∀ q ∈ U, ∀ j ≤ 3,
        ‖iteratedFDeriv ℝ j (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) p) q‖ ≤ max A 1) →
      (∀ q ∈ U, ∀ v : E7, (max A 1)⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) q) v‖ ^ 2) →
      (∀ q ∈ U, IsPositive (s⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) q)) →
      ∀ q ∈ U, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun p ↦ s⁻¹ ^ 4 •
        chartReading Φ (torsionOf (Scales.τ₀ (Is N).P) (phiAdd (Is N))) p) q‖ ≤
        K * (|Scales.τ₀ (Is N).P| * (Ct * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)))) :=
    fun A => hcoreA (max A 1) (lt_max_of_lt_right one_pos)
  choose KA hKA0 hKA using hex
  obtain ⟨Ne', hε'⟩ := bt_eps_small hI 1 one_pos
  refine ⟨fun A => 5 * KA A * Ct, max Nf Ne', fun A => by have := hKA0 A; positivity, ?_⟩
  intro N hN' Φ s A hadm
  have hN : Nf ≤ (N : ℝ) := (le_max_left _ _).trans hN'
  have hNe' : Ne' ≤ (N : ℝ) := (le_max_right _ _).trans hN'
  obtain ⟨hs, hΦ, hreg, hψ, hψlow, hposB⟩ := hadm
  have hmem0 : (0 : E7) ∈ ball (0 : E7) 1 := mem_ball_self one_pos
  -- `A > 0`
  have hA : 0 < A := by
    have hne := apa_pos_ne_zero (hposB 0 hmem0)
    have h0 := AtlasPartsAux4.apa4_it_le 3 0 (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) p)
      (j := 0) (by norm_num) hmem0
    have h0' := h0.trans hψ
    rw [enorm_iteratedFDeriv_zero'] at h0'
    by_contra hneg
    push_neg at hneg
    rw [ENNReal.ofReal_of_nonpos hneg, le_zero_iff, enorm_eq_zero] at h0'
    exact hne h0'
  have hmax : max A 1 = max A 1 := rfl
  -- jets of the torsion reading at every point of the ball
  have hjets : ∀ q ∈ ball (0 : E7) 1, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun p ↦ s⁻¹ ^ 4 •
      chartReading Φ (torsionOf (Scales.τ₀ (Is N).P) (phiAdd (Is N))) p) q‖ ≤
      (KA A * Ct) * (|Scales.τ₀ (Is N).P| * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P))) := by
    intro q hq j hj
    have hqn : ‖q‖ < 1 := by simpa using hq
    set d : ℝ := 1 - ‖q‖ with hd
    have hdpos : 0 < d := by rw [hd]; linarith
    set t : ℝ := ‖q‖ + d / 3 with ht
    set u : ℝ := ‖q‖ + 2 * d / 3 with hu
    have ht0 : 0 < t := by rw [ht]; have := norm_nonneg q; positivity
    have htu : t < u := by rw [ht, hu]; linarith
    have hu1 : u < 1 := by rw [hu, hd]; linarith
    obtain ⟨σ, hσ, hσid, hσb⟩ := SBLTAux3.exists_squash ht0 htu hu1
    have hqt : q ∈ ball (0 : E7) t := by rw [mem_ball_zero_iff, ht]; linarith
    set Φ' : E7 → BulkCover (Is N).D := Φ ∘ σ with hΦ'
    have hΦ's : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ' :=
      hΦ.comp_contMDiff hσ.contMDiff hσb
    have hU : IsOpen (ball (0 : E7) t) := isOpen_ball
    have hΦeq : ∀ q' ∈ ball (0 : E7) t, Φ' =ᶠ[𝓝 q'] Φ := fun q' hq' => by
      filter_upwards [hU.mem_nhds hq'] with w hw
      simp [hΦ', hσid w hw]
    have hsub : ball (0 : E7) t ⊆ ball (0 : E7) 1 := ball_subset_ball (by linarith)
    have hrd : ∀ (k : ℕ) (κ : ℝ) (u' : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover (Is N).D) ℝ k) (i : ℕ) (q' : E7),
        q' ∈ ball (0 : E7) t →
        iteratedFDeriv ℝ i (fun p ↦ κ • chartReading Φ' u' p) q' =
          iteratedFDeriv ℝ i (fun p ↦ κ • chartReading Φ u' p) q' := by
      intro k κ u' i q' hq'
      have h1 := SBLTAux3.reading_eventuallyEq (hΦeq q' hq') u'
      have h2 : (fun p ↦ κ • chartReading Φ' u' p) =ᶠ[𝓝 q'] (fun p ↦ κ • chartReading Φ u' p) :=
        h1.mono fun p hp => by simp [hp]
      exact (h2.iteratedFDeriv ℝ i).self_of_nhds
    have hkey := hKA A N hN Φ' hΦ's s hs (ball (0 : E7) t) hU
      (fun q' hq' => by
        have := hreg q' (hsub hq')
        simpa [hΦ', hσid q' hq'] using this)
      (fun q' hq' j' hj' => by
        rw [hrd 3 (s⁻¹ ^ 3) (phiAdd (Is N)) j' q' hq']
        have h1 := (AtlasPartsAux4.apa4_it_le 3 0
          (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) p) hj' (hsub hq')).trans hψ
        rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_le_ofReal_iff'] at h1
        rcases h1 with h1 | h1
        · exact h1.trans (le_max_left _ _)
        · exact h1.trans (zero_le_one.trans (le_max_right _ _))
      )
      (fun q' hq' v => by
        have h1 := hψlow q' (hsub hq') v
        have h2 : (max A 1)⁻¹ ≤ A⁻¹ := inv_anti₀ hA (le_max_left _ _)
        have h3 : s⁻¹ ^ 3 • chartReading Φ' (phiAdd (Is N)) q' = s⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) q' := by
          have := SBLTAux3.reading_eventuallyEq (hΦeq q' hq') (phiAdd (Is N))
          rw [this.self_of_nhds]
        rw [h3]
        exact le_trans (by gcongr) h1)
      (fun q' hq' => by
        have h3 : s⁻¹ ^ 3 • chartReading Φ' (phiAdd (Is N)) q' = s⁻¹ ^ 3 • chartReading Φ (phiAdd (Is N)) q' := by
          have := SBLTAux3.reading_eventuallyEq (hΦeq q' hq') (phiAdd (Is N))
          rw [this.self_of_nhds]
        rw [h3]; exact hposB q' (hsub hq'))
      q hqt j hj
    rw [hrd 4 (s⁻¹ ^ 4) (torsionOf (Scales.τ₀ (Is N).P) (phiAdd (Is N))) j q hqt] at hkey
    calc _ ≤ _ := hkey
      _ = _ := by ring
  have h2 := ShellReduceAux7.holder_of_jets (s := ball (0 : E7) 1) (j := 2)
    (f := fun p ↦ s⁻¹ ^ 4 • chartReading Φ (torsionOf (Scales.τ₀ (Is N).P) (phiAdd (Is N))) p)
    (B := (KA A * Ct) * (|Scales.τ₀ (Is N).P| * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P))))
    (by
      have := hKA0 A
      obtain ⟨hε0, hε3, -⟩ := hε' N hNe'
      have hE : 0 ≤ Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) := by
        refine mul_nonneg hε0.le (Real.log_nonneg ?_)
        rw [le_div_iff₀ hε0]; linarith
      positivity)
    (fun i hi q hq => hjets q hq i hi)
  refine h2.trans (le_of_eq ?_)
  congr 1
  push_cast
  ring

end SBLTAux5

end Approx
end EinsteinSmallDiameter
