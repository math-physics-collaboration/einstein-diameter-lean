import EinsteinSmallDiameter.Approx.AtlasBulkKernelAux7

/-!
# Bulk kernel clause in tail form

`bulk_kernel_tail'`: the statement of the lemma `AtlasFamilyLeavesBulk.bulk_kernel_tail` (threshold `N₁` BEFORE the family
and before `c₀`). The proof is the proof of `bulk_kernel_late'` (`AtlasBulkKernelAux7`), whose thresholds
(`abk_theta_clause`, `abk_R_small`) depend only on `hI`, `hF`.
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion ChartNorm

variable {Is : ℕ → ConstructionInput}

/-- **Kernel clause for the bulk charts, tail form**. There is `N₁` such that for every family with
`N₁ ≤ Sf.N₀`, every member, valid bulk piece and parameter, the bulk chart satisfies alternative (b) of `KernelClause` with
one constant (`c₀ ≤ 1/75`). -/
theorem bulk_kernel_tail' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ →
    ∃ cB > 0, ∀ c₀ ∈ Set.Ioc 0 cB, ∃ A₁ : ℝ, ∀ k (B : BulkPiece (Is (k + Sf.N₀))),
      BulkPieceOK (Is (k + Sf.N₀)) c₀ B → ∀ q ∈ bulkKp (Is (k + Sf.N₀)) c₀ B,
        KernelClause hI Sf k c₀ A₁ (bulkPsi (Is (k + Sf.N₀)) c₀ B q 0) (bulkPsi (Is (k + Sf.N₀)) c₀ B q) := by
  obtain ⟨At, Nt, hθ⟩ := abk_theta_clause hI hF
  obtain ⟨Ns, hRs⟩ := abk_R_small hI
  refine ⟨⌈max Nt Ns⌉₊, fun Sf hS => ⟨1 / 75, by norm_num, fun c₀ hc₀ => ⟨max At 5, fun k B hB q hq => ?_⟩⟩⟩
  have hN : max Nt Ns ≤ ((k + Sf.N₀ : ℕ) : ℝ) := by
    have h1 := Nat.le_ceil (max Nt Ns)
    have h2 : (⌈max Nt Ns⌉₊ : ℝ) ≤ ((k + Sf.N₀ : ℕ) : ℝ) := by
      exact_mod_cast hS.trans (Nat.le_add_left _ k)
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
