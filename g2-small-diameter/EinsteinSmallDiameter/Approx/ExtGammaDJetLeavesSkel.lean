import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesCurv
import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesSplit
import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesAlg
import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesCrude
import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesAsm

/-!
# `phiExt_d_jets` (the external-part lemma, second bound): assembly

`phiExt_d_jets_main` is the content of `ExtGammaLeaves.phiExt_d_jets` with the three used clauses of `GaugeExt`
(`smooth`, `jets`, `curv`) as hypotheses (`GaugeExt` lives in `ExtGammaLeaves.lean`, which imports this file).
It is proved from the lemmas:
* D2 `dAh_eq_gaugeG` (`dAh = G_ext` on the wide tube), D1c `dPhiExt_split` (`nxFramed dφ_ext = mainD + crudeD`),
  D4c `mainD_eq_mainR` (the exact `O(m̃)` cancellation), so `nxFramed dφ_ext = mainR + crudeD` on the tube;
* `mainR_jets`, `crudeD_jets`: both `≤ C m̃ ε log(1/ε) L_T^{-k}`.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX AHEndModel

/-- Jets of a function that equals a sum of two smooth functions on an open set. -/
theorem jets_le_of_eqOn_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set NX} (hU : IsOpen U)
    {f g h : NX → E} (hfg : ∀ ξ ∈ U, f ξ = g ξ + h ξ) (hg : ContDiffOn ℝ ∞ g U) (hh : ContDiffOn ℝ ∞ h U)
    {ξ : NX} (hξ : ξ ∈ U) (m : ℕ) :
    ‖iteratedFDeriv ℝ m f ξ‖ ≤ ‖iteratedFDeriv ℝ m g ξ‖ + ‖iteratedFDeriv ℝ m h ξ‖ := by
  have hev : f =ᶠ[nhds ξ] g + h := Filter.eventually_of_mem (hU.mem_nhds hξ) (fun η hη => by
    rw [Pi.add_apply]; exact hfg η hη)
  rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
  have hg' : ContDiffAt ℝ m g ξ := (hg.contDiffAt (hU.mem_nhds hξ)).of_le (by exact_mod_cast le_top)
  have hh' : ContDiffAt ℝ m h ξ := (hh.contDiffAt (hU.mem_nhds hξ)).of_le (by exact_mod_cast le_top)
  rw [iteratedFDeriv_add_apply hg' hh']
  exact norm_add_le _ _

/-- **External-part lemma, `|∇^k dφ_ext| ≤ C m̃ ε log(1/ε) L_T^{-k}`, `k ≤ 3`** (statement of `ExtGammaLeaves.phiExt_d_jets`, with the
clauses `smooth`, `jets`, `curv` of `GaugeExt` as hypotheses). -/
theorem phiExt_d_jets_main {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hF : ∀ N, HasPaperCurvature (Is N)) (Cg : ℝ) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ N, N₀ ≤ N → ∀ (Fm : Fam) (Ah : NX → (NX →L[ℝ] ℝ)),
      ContDiffOn ℝ ∞ Ah {p : NX | ‖p.2‖ < 3 * (Is N).P.LT / 8} →
      (∀ (n₀ : E3) (k : ℕ), k ≤ 5 → ∀ p : NX, ‖p.1‖ ≤ (Is N).P.LT → ‖p.2‖ ≤ 9 * (Is N).P.LT / 32 →
        ‖iteratedFDeriv ℝ k (nxFramed (Is N).P n₀
          (fun q => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q))) p‖ ≤
          Cg * Scales.mt (Is N).P * (Is N).P.LT ^ (1 - (k : ℤ))) →
      (∀ w : W, 0 < sqNorm w.2 → (Is N).P.gs * sqNorm w.2 < 3 * (Is N).P.LT / 8 →
        extDeriv (endAform (Is N).P Ah) w =
          basicPull (Is N).P (nxPullB (Is N).P Fm (gCurvE (Is N))) w -
            (Is N).P.gs • extDeriv (fun w' : W => endTheta w'.2) w) →
      ∀ (n₀ : E3) (k : ℕ), k ≤ 3 → ∀ p : NX, ‖p.1‖ ≤ (Is N).P.LT → ‖p.2‖ ≤ 9 * (Is N).P.LT / 32 →
        ‖iteratedFDeriv ℝ k (nxFramed (Is N).P n₀ (fun q => extDeriv (phiExtNX (Is N).P Fm Ah) q)) p‖ ≤
          C * Scales.mt (Is N).P * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) *
            (Is N).P.LT ^ (-(k : ℤ)) := by
  obtain ⟨C1, hC1, hM⟩ := mainR_jets
  obtain ⟨C2, hC2, hCr⟩ := crudeD_jets Cg
  refine ⟨C1 + C2, 0, add_nonneg hC1 hC2, fun N _ Fm Ah hsm hj hcurv n₀ k hk p hp1 hp2 => ?_⟩
  have h23 : (Is N).P.L2 = (Is N).P.L3 := hI.L2_eq_L3 N
  have hgs := hI.gs_eq N
  obtain ⟨a, b, ω₂₄, ω₃₅, h24, h35, ha, hb, hFeq⟩ := (hF N).curv
  have hab : CurvAB (Is N) a b := ⟨ω₂₄, ω₃₅, h24, h35, ha, hb, hFeq⟩
  have hdA := dAh_eq_gaugeG (Is N) h23 Fm a b hab Ah hsm hcurv
  have hR := hM (Is N).P h23 hgs a b ha hb Fm n₀
  have hc := hCr (Is N).P h23 hgs Fm Ah hsm hj n₀
  have hU : IsOpen (tube (Is N).P) := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hLT := (Is N).P.LT_pos
  have hp : p ∈ tube (Is N).P := by
    show ‖p.2‖ < 3 * (Is N).P.LT / 8
    linarith
  have key := jets_le_of_eqOn_add hU
    (f := nxFramed (Is N).P n₀ (fun q => extDeriv (phiExtNX (Is N).P Fm Ah) q))
    (fun ξ hξ => (dPhiExt_split (Is N).P h23 hgs Fm a b Ah hsm hdA n₀ ξ hξ).trans
      (by rw [mainD_eq_mainR])) hR.1 hc.1 hp k
  calc _ ≤ _ := key
    _ ≤ C1 * Scales.mt (Is N).P * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) *
            (Is N).P.LT ^ (-(k : ℤ)) +
          C2 * Scales.mt (Is N).P * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) *
            (Is N).P.LT ^ (-(k : ℤ)) := add_le_add (hR.2 k hk p hp1 hp2) (hc.2 k hk p hp1 hp2)
    _ = _ := by ring

end DJet
end Approx
end EinsteinSmallDiameter
