import EinsteinSmallDiameter.Approx.AtlasRawGenericAux1
import EinsteinSmallDiameter.Approx.AtlasPartsAux2

/-!
# Raw charts: assembly of `good_of_rawChart` (R1)
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- **Lemma G1.** -/
theorem good_of_rawChart' (c₀ A : ℝ) (α : ℝ≥0) (hα : α ≤ 1) (hc : 0 < c₀) (hc1 : c₀ < 1) (hA : 0 < A) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ (D : G2Datum) (x : D.M) (Φ raw : E7 → D.M),
      RawChart D c₀ A x Φ raw → GoodScaleChart D c₀ C₀ α x Φ := by
  have hA4 : 0 < A ^ 4 := by positivity
  refine ⟨1 + 3 * A + A ^ 4, by linarith, fun D x Φ raw h => ?_⟩
  have hsq : ∀ p ∈ ball (0 : E7) c₀, sqBall c₀ p = p := fun p hp =>
    acpt_sqBall_eq hc (by rw [mem_ball_zero_iff] at hp; exact hp.le)
  have hΦeq : ∀ p ∈ ball (0 : E7) c₀, Φ p = raw p := fun p hp => by rw [h.eq, hsq p hp]
  have hev : ∀ p ∈ ball (0 : E7) c₀, Φ =ᶠ[𝓝 p] raw := fun p hp =>
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hp) fun v hv => hΦeq v hv
  have hmf : ∀ p ∈ ball (0 : E7) c₀, mfderiv 𝓘₇ 𝓘₇ Φ p = mfderiv 𝓘₇ 𝓘₇ raw p := fun p hp =>
    (hev p hp).mfderiv_eq
  have hread : ∀ p ∈ ball (0 : E7) c₀, chartReading Φ D.φ p = chartReading raw D.φ p := fun p hp => by
    unfold chartReading; rw [hΦeq p hp, hmf p hp]
  have hsub : ball (0 : E7) c₀ ⊆ ball (0 : E7) (2 * c₀) := ball_subset_ball (by linarith)
  have hsm : ContMDiff 𝓘₇ 𝓘₇ ∞ (fun v : E7 => sqBall c₀ v) := contMDiff_iff_contDiff.2 (acpt_sqBall_contDiff c₀)
  have hΦs : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ := by
    have : Φ = raw ∘ (fun v : E7 => sqBall c₀ v) := funext h.eq
    rw [this]
    refine h.smooth.comp_contMDiff hsm fun v => ?_
    rw [mem_ball_zero_iff]
    have := acpt_sqBall_norm_le hc v
    linarith
  have hcpos : ∀ p ∈ ball (0 : E7) c₀, 0 < A ∧ True := fun _ _ => ⟨hA, trivial⟩
  refine ⟨hΦs, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.eq, show sqBall c₀ (0 : E7) = 0 by unfold sqBall; simp]; exact h.zero
  · intro p hp
    rw [hmf p hp]
    exact h.isInvertible p (hsub hp)
  · rw [apa_holder_congr 2 α isOpen_ball (fun p hp => by rw [hread p hp])]
    refine (agr_c3_c2 hα hc1.le h.c3 hc).trans ?_
    calc _ ≤ 3 * ENNReal.ofReal A := by gcongr; exact h.bound
      _ = ENNReal.ofReal (3 * A) := by
          rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  · intro p hp v
    rw [hread p hp]
    have hp2 := hsub hp
    obtain ⟨hpos, hlow⟩ := h.pos p hp2
    have hwn : ‖(D.ρ x)⁻¹ ^ 3 • chartReading raw D.φ p‖ ≤ A := by
      have h1 := (AtlasPartsAux4.apa4_it_le 3 0 (s := ball (0 : E7) (2 * c₀))
        (fun p ↦ (D.ρ x)⁻¹ ^ 3 • chartReading raw D.φ p) (j := 0) (by norm_num) hp2).trans h.bound
      rw [enorm_iteratedFDeriv_zero', ← ofReal_norm,
        ENNReal.ofReal_le_ofReal_iff hA.le] at h1
      exact h1
    have hup := AtlasPartsAux5.apa5_frame_upper hpos hA hwn (fun v => hlow v) v
    refine ⟨?_, ?_⟩
    · refine le_trans ?_ (hlow v)
      gcongr
      linarith
    · refine hup.trans ?_
      gcongr
      linarith
  · intro p hp
    rw [hΦeq p hp]
    exact h.rho p (hsub hp)

end Approx
end EinsteinSmallDiameter
