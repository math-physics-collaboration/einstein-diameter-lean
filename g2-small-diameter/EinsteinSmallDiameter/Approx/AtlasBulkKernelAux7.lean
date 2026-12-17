import EinsteinSmallDiameter.Approx.AtlasBulkKernelAux6
import EinsteinSmallDiameter.Approx.AtlasFamilyDefs
import EinsteinSmallDiameter.Approx.AtlasPartsAux2

/-!
# Bulk kernel clause, auxiliary 7: the kernel clause for LATE members

`bulk_kernel_late'`: the statement of `bulk_kernel_clause` for `k ≥ K₀` (constants uniform in `k`, the piece and the parameter).
The lemma itself (`∀ k`) is not touched: the bounds on the frame components of the curvature hold for `N ≥ N₀` only.
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion ChartNorm

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- **Kernel clause for the bulk charts, late members.** Same statement as `bulk_kernel_clause` with `K₀ ≤ k`. -/
theorem bulk_kernel_late' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is) :
    ∃ cB > 0, ∀ c₀ ∈ Set.Ioc 0 cB, ∃ (A₁ : ℝ) (K₀ : ℕ), ∀ k, K₀ ≤ k → ∀ B : BulkPiece (Is (k + Sf.N₀)),
      BulkPieceOK (Is (k + Sf.N₀)) c₀ B → ∀ q ∈ bulkKp (Is (k + Sf.N₀)) c₀ B,
        KernelClause hI Sf k c₀ A₁ (bulkPsi (Is (k + Sf.N₀)) c₀ B q 0) (bulkPsi (Is (k + Sf.N₀)) c₀ B q) := by
  obtain ⟨At, Nt, hθ⟩ := abk_theta_clause hI hF
  obtain ⟨Ns, hRs⟩ := abk_R_small hI
  refine ⟨1 / 75, by norm_num, fun c₀ hc₀ => ⟨max At 5, ⌈max Nt Ns⌉₊, fun k hk B hB q hq => ?_⟩⟩
  have hN : max Nt Ns ≤ ((k + Sf.N₀ : ℕ) : ℝ) := by
    have h1 := Nat.le_ceil (max Nt Ns)
    have h2 : (⌈max Nt Ns⌉₊ : ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    have : (0 : ℝ) ≤ Sf.N₀ := Nat.cast_nonneg _
    linarith
  have hc0 := hB.1
  have hc75 : c₀ ≤ 1 / 75 := hc₀.2
  obtain ⟨hsq, hs7⟩ := abx_kp_scale (Is (k + Sf.N₀)) c₀ B hB hq
  have hρeq : (Sf.datum hI k).ρ (bulkPsi (Is (k + Sf.N₀)) c₀ B q 0) = q 7 := hq.2.2.2.symm
  refine Or.inr ⟨fun p => bulkChartUp (Is (k + Sf.N₀)) (bulkCentre (Is (k + Sf.N₀)) B q) (sqIcc B.s₁ B.s₂ (q 7)) (sqBall c₀ p), ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    exact abx_chart_smoothAt (Is (k + Sf.N₀)) _ _ (acpt_sqBall_contDiff c₀) (abx_hdom_squash (Is (k + Sf.N₀)) c₀ B hB q p)
  · intro p _
    rfl
  · rw [hρeq]
    exact (hθ _ ((le_max_left _ _).trans hN) c₀ B hB hc75 q hq).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · intro i
    rw [hρeq]
    exact (abx_bulk_e_squash (Is (k + Sf.N₀)) c₀ B hB (by linarith) hq rfl i 0).trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  · have hR4 : 4 * (Is (k + Sf.N₀)).P.R ≤ Scales.rc (Is (k + Sf.N₀)).P := hRs _ ((le_max_right _ _).trans hN)
    have hRp := (Is (k + Sf.N₀)).P.R_pos
    have hz : ∀ p ∈ ball (0 : E7) c₀, cutoff (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
        (bulkProj (Is (k + Sf.N₀)).D (bulkChartUp (Is (k + Sf.N₀)) (bulkCentre (Is (k + Sf.N₀)) B q) (sqIcc B.s₁ B.s₂ (q 7)) (sqBall c₀ p))) / (2 * (Is (k + Sf.N₀)).P.R)) = 0 := by
      intro p hp
      have hn : ‖p‖ ≤ c₀ := (mem_ball_zero_iff.1 hp).le
      rw [hsq, acpt_sqBall_eq hc0 hn]
      have h := abx_rmin_chart (Is (k + Sf.N₀)) c₀ B hB q (q 7) hs7 p
        ((abx_v16_norm p).trans (by linarith))
      refine cutoff_of_ge ((le_div_iff₀ (by positivity)).2 ?_)
      have := hB.2.1
      linarith
    rw [holderENormOn_congr_open 2 0 isOpen_ball hz, apa_holder_zero]
    exact bot_le

end Approx
end EinsteinSmallDiameter
