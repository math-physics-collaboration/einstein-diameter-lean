import EinsteinSmallDiameter.Approx.AtlasEndKernelAux2
import EinsteinSmallDiameter.Approx.AtlasEndKernelAux4
import EinsteinSmallDiameter.Approx.AtlasEndKernelAux5
import EinsteinSmallDiameter.Approx.AtlasEndRawAux17

/-!
# Core end kernel clause, auxiliary 6: `coreEnd_kernel_tail'`

Tail form of `coreEnd_kernel_clause`: `∃ N₁, ∀ Sf, N₁ ≤ Sf.N₀ → …` (the jets of the regular connection, `GaugeExtX.gaugeA_jets`, hold for
`N ≥ N₀` only), in exactly the quantifier shape of `bulk_kernel_tail`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models EndDefs

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- `EndReadU` (order `3`, unit ball) gives the `C^{2,0}` bound on every smaller ball. -/
theorem aek_holder2_of_readU (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) {k : ℕ} (fo : EndRough k)
    (e : ℝ) (he : 0 ≤ e) (h : EndReadU P n₀ north x₀ ψ₀ s fo 3 e) {c₀ : ℝ} (hc₀ : c₀ ≤ 1) :
    holderENormOn 2 0 (ball (0 : E7) c₀) (ghReadW P n₀ north x₀ ψ₀ s fo) ≤ ENNReal.ofReal (5 * e) := by
  have hj : ∀ i ≤ 3, ∀ x ∈ ball (0 : E7) 1, ‖iteratedFDeriv ℝ i (ghReadW P n₀ north x₀ ψ₀ s fo) x‖ ≤ e := by
    intro i hi x hx
    have h1 : ‖iteratedFDeriv ℝ i (ghReadW P n₀ north x₀ ψ₀ s fo) x‖ₑ ≤ ENNReal.ofReal e := by
      refine le_trans ?_ h.2
      unfold holderENormOn
      refine le_trans ?_ le_self_add
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => ⨆ y ∈ ball (0 : E7) 1,
        ‖iteratedFDeriv ℝ j (ghReadW P n₀ north x₀ ψ₀ s fo) y‖ₑ) (fun _ _ => bot_le)
        (Finset.mem_range.2 (by omega : i < 3 + 1)))
      exact le_iSup₂ (f := fun y (_ : y ∈ ball (0 : E7) 1) => ‖iteratedFDeriv ℝ i (ghReadW P n₀ north x₀ ψ₀ s fo) y‖ₑ) x hx
    rw [← ofReal_norm]  at h1
    exact (ENNReal.ofReal_le_ofReal_iff he).1 h1
  have := holder_of_jets_X1 (s := ball (0 : E7) c₀) (f := ghReadW P n₀ north x₀ ψ₀ s fo) (j := 2) he
    (fun i hi x hx => hj i (by omega) x (ball_subset_ball hc₀ hx))
  refine this.trans (le_of_eq ?_)
  norm_num

/-- **`coreEnd_kernel_clause`, tail form.** There is `N₁` (independent of the family `Sf` and of `c₀`) such that for every family with
`N₁ ≤ Sf.N₀`, all members, valid core end pieces and parameters satisfy alternative (b) of `KernelClause` with one constant. -/
theorem coreEnd_kernel_tail' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ →
    ∃ cE > 0, ∀ c₀ ∈ Set.Ioc 0 cE, ∃ A₁ : ℝ, ∀ k (B : CoreEndPiece (Is (k + Sf.N₀))),
      CoreEndPieceOK (Is (k + Sf.N₀)) c₀ B → ∀ q ∈ coreEndKp (Is (k + Sf.N₀)) c₀ B,
        3 * (Is (k + Sf.N₀)).P.R / 2 ≤ (Sf.datum hI k).r (coreEndPsi (Is (k + Sf.N₀)) c₀ B q 0) →
        KernelClause hI Sf k c₀ A₁ (coreEndPsi (Is (k + Sf.N₀)) c₀ B q 0) (coreEndPsi (Is (k + Sf.N₀)) c₀ B q) := by
  obtain ⟨Cθ, N₀, hCθ0, hθ⟩ := aek_readU_theta hI hF
  obtain ⟨Ce, hCe0, hE⟩ := aek_readU_coframe
  obtain ⟨Cc, hCc0, hcut⟩ := aek_cutoff_holder
  refine ⟨N₀, fun Sf hS => ⟨1, one_pos, fun c₀ hc₀ => ⟨max (5 * Cθ) (max (5 * Ce) Cc), fun k B hB q hq _ => ?_⟩⟩⟩
  have hN : N₀ ≤ k + Sf.N₀ := hS.trans (Nat.le_add_left _ k)
  have hc1 : c₀ ≤ 1 := hc₀.2
  have hρeq : (Sf.datum hI k).ρ (coreEndPsi (Is (k + Sf.N₀)) c₀ B q 0) = q 7 := hq.2.2.2.2.symm
  obtain ⟨Φ, hΦs, hΦv, hΦψ⟩ := aek_Phi_family hB q
  have hAE := endRaw_AEnd hB hq
  have hwd : ContDiff ℝ ∞ (fun v : E7 => aendW (Is (k + Sf.N₀)) c₀ B (q, v)) := aendW_contDiff hB q
  have hwt : ∀ v : E7, aendW (Is (k + Sf.N₀)) c₀ B (q, v) ∈ tubeDom (Is (k + Sf.N₀)).P := fun v => aendW_tube hB (q, v)
  have hw_eq : ∀ p ∈ ball (0 : E7) c₀, aendW (Is (k + Sf.N₀)) c₀ B (q, p) =
      ghChartW (Is (k + Sf.N₀)).P (B.nc + q03 q) B.north (B.xc + q36 q) (q 6) (q 7) p := fun p hp =>
    aendW_eq_chart hB hq (mem_ball_zero_iff.1 hp).le
  have hfd : ∀ p ∈ ball (0 : E7) c₀, fderiv ℝ (fun v : E7 => aendW (Is (k + Sf.N₀)) c₀ B (q, v)) p =
      fderiv ℝ (ghChartW (Is (k + Sf.N₀)).P (B.nc + q03 q) B.north (B.xc + q36 q) (q 6) (q 7)) p := by
    intro p hp
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [isOpen_ball.mem_nhds hp] with p' hp'
    exact hw_eq p' hp'
  refine Or.inr ⟨Φ, hΦs, fun p _ => hΦψ p, ?_, fun i => ?_, ?_⟩
  · -- `θ̃`
    rw [hρeq]
    have key : ∀ p ∈ ball (0 : E7) c₀, (q 7)⁻¹ • chartReading Φ (thetaCover (Is (k + Sf.N₀)).D).val p =
        ghReadW (Is (k + Sf.N₀)).P (B.nc + q03 q) B.north (B.xc + q36 q) (q 6) (q 7)
          (aekThetaFo (Is (k + Sf.N₀)) B.F) p := by
      intro p hp
      rw [aek_reading_theta _ B.F _ hwd hwt Φ hΦs hΦv p]
      unfold ghReadW
      rw [hw_eq p hp, hfd p hp, pow_one]
    rw [holderENormOn_congr_open 2 0 isOpen_ball key]
    exact (aek_holder2_of_readU _ _ _ _ _ _ _ Cθ hCθ0
      (hθ (k + Sf.N₀) hN B.F (B.nc + q03 q) B.north (B.xc + q36 q) (q 6) (q 7) hAE) hc1).trans
      (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · -- `eⁱ`
    rw [hρeq]
    have key : ∀ p ∈ ball (0 : E7) c₀, (q 7)⁻¹ • chartReading Φ (coframeCover (Is (k + Sf.N₀)).D i) p =
        ghReadW (Is (k + Sf.N₀)).P (B.nc + q03 q) B.north (B.xc + q36 q) (q 6) (q 7)
          (aekCoFo (Is (k + Sf.N₀)) B.F i) p := by
      intro p hp
      rw [aek_reading_coframe _ B.F _ hwd hwt Φ hΦs hΦv i p]
      unfold ghReadW
      rw [hw_eq p hp, hfd p hp, pow_one]
    rw [holderENormOn_congr_open 2 0 isOpen_ball key]
    exact (aek_holder2_of_readU _ _ _ _ _ _ _ Ce hCe0
      (hE (Is (k + Sf.N₀)) B.F i (B.nc + q03 q) B.north (B.xc + q36 q) (q 6) (q 7) hAE) hc1).trans
      (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_right _ _)))
  · -- the cut-off
    have hs0 : 0 < q 7 := lt_of_lt_of_le hB.2.2.2.1 hq.2.2.2.1.1
    have hz : ∀ p ∈ ball (0 : E7) c₀, cutoff (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
        (bulkProj (Is (k + Sf.N₀)).D (Φ p)) / (2 * (Is (k + Sf.N₀)).P.R)) =
        cutoff ((Is (k + Sf.N₀)).P.gs * ‖(B.xc + q36 q) + ghκ (Is (k + Sf.N₀)).P (q 7) • ghX3 (wProj p)‖ /
          (2 * (Is (k + Sf.N₀)).P.R)) := by
      intro p hp
      have hp' : ‖p‖ ≤ c₀ := (mem_ball_zero_iff.1 hp).le
      congr 2
      rw [← bulkMap_radius, ← hΦψ p]
      have h1 : (Is (k + Sf.N₀)).rM (coreEndPsi (Is (k + Sf.N₀)) c₀ B q p) =
          (Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (aendF (Is (k + Sf.N₀)) c₀ B (q, p)).1.2 :=
        coreMap_radius (Is (k + Sf.N₀)) B.F _
      rw [h1]
      have h2 : (aendF (Is (k + Sf.N₀)) c₀ B (q, p)).1.2 = (aendP (Is (k + Sf.N₀)) c₀ B (q, p)).2 := by
        rw [aendF_val hB]
      rw [h2, aend_radius hB, aend_Kp_X hB hq hp']
    rw [holderENormOn_congr_open 2 0 isOpen_ball hz]
    exact (hcut (Is (k + Sf.N₀)).P (B.xc + q36 q) (q 7) (Is (k + Sf.N₀)).P.R c₀ (Is (k + Sf.N₀)).P.R_pos hs0
      (aend_Kp_s_le hB hq) (fun p hp => by
        have := aend_Kp_X_norm hB hq (mem_ball_zero_iff.1 hp).le hc1
        rwa [aend_Kp_X hB hq (mem_ball_zero_iff.1 hp).le] at this)).trans
      (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_right _ _)))

end Approx
end EinsteinSmallDiameter
