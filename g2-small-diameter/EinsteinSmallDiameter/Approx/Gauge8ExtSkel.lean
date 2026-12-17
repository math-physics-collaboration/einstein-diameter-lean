import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesG
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesAh
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesJets
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesK

/-!
# `exists_gaugeExt`: the assembly

`gaugeExt_main` is the content of `ExtGammaLeaves.exists_gaugeExt` (the six clauses of `GaugeExt`, stated here as a
conjunction because `GaugeExt` lives in `ExtGammaLeaves.lean`, which imports this file), from the named lemmas:
the non-jet properties of `G_ext` (`gaugeG_*`), the transfer to `A_ext` (`gaugeAh_*`), the jets layer (`gaugeG_jets`), and `endRadialK_jets5`.
`gaugeA_jets` is the standalone jets bound of the constructed connection `A = I.N.A F` on the tube `|X| < r₁`, for the
atlas consumers (`coreEnd_kernel_clause`, `bulk_kernel_clause`).
-/

open scoped ContDiff Manifold Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX

open Construction Construction.PrequantumCert Nil EndDefs AHEndModel

/-- **Radial gauge lemma with jets**: for every family member and every family `Fm` there is a regular
connection 1-form `Ah` on the product chart of the base plane of `Fm` with the six properties of `GaugeExt`: smooth on the
wide tube, equal to `I.N.A Fm` on the tube `|X| < r₁`, odd under `σ`, `coreGroup`-invariant, frame jets
`|∇^kAh| ≤ C m̃ L_T^{1−k}` (`k ≤ 5`) on the chart region, and `d(endAform Ah) = chartF^*F − g_s dθ_model` in `W`.
`Ah = K(G_ext)` (`gaugeAh`). -/
theorem gaugeExt_main {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ N, N₀ ≤ N → ∀ Fm : Fam, ∃ Ah : NX → (NX →L[ℝ] ℝ),
      ContDiffOn ℝ ∞ Ah {p : NX | ‖p.2‖ < 3 * (Is N).P.LT / 8} ∧
      (∀ p : NX, ‖p.2‖ < (Is N).P.r1 → Ah p = (Is N).N.A Fm p) ∧
      (∀ p : NX, (Ah (nxSigma p)).comp (fderiv ℝ nxSigma p) = -Ah p) ∧
      (∀ (g : coreGroup) (p : NX), ‖p.2‖ < 3 * (Is N).P.LT / 8 →
        (Ah (coreActNX g p)).comp (fderiv ℝ (coreActNX g) p) = Ah p) ∧
      (∀ (n₀ : E3) (k : ℕ), k ≤ 5 → ∀ p : NX, ‖p.1‖ ≤ (Is N).P.LT → ‖p.2‖ ≤ 9 * (Is N).P.LT / 32 →
        ‖iteratedFDeriv ℝ k (nxFramed (Is N).P n₀
          (fun q ↦ ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q))) p‖ ≤
          C * Scales.mt (Is N).P * (Is N).P.LT ^ (1 - (k : ℤ))) ∧
      (∀ w : W, 0 < sqNorm w.2 → (Is N).P.gs * sqNorm w.2 < 3 * (Is N).P.LT / 8 →
        extDeriv (endAform (Is N).P Ah) w =
          basicPull (Is N).P (nxPullB (Is N).P Fm (gCurvE (Is N))) w -
            (Is N).P.gs • extDeriv (fun w' : W ↦ endTheta w'.2) w) := by
  obtain ⟨CG, hCG0, hGj⟩ := gaugeG_jets
  have hK := endRadialK_jets5
  refine ⟨Classical.choose hK * CG, 0, mul_nonneg (Classical.choose_spec hK).1 hCG0, fun N _ Fm => ?_⟩
  have h23 : (Is N).P.L2 = (Is N).P.L3 := hI.L2_eq_L3 N
  have hgs := hI.gs_eq N
  obtain ⟨a, b, ω₂₄, ω₃₅, h24, h35, ha, hb, hFeq⟩ := (hF N).curv
  have hab : CurvAB (Is N) a b := ⟨ω₂₄, ω₃₅, h24, h35, ha, hb, hFeq⟩
  have hG := gaugeG_smooth (Is N).P h23 Fm a b
  have hodd := gaugeG_odd (Is N) (hF N) h23 Fm a b hab
  exact ⟨gaugeAh (Is N).P Fm a b, gaugeAh_smooth (Is N).P Fm a b hG,
    gaugeAh_eqA (Is N) (hF N) Fm a b hG (fun p h0 h1 u v => gaugeG_eq_dA (Is N) (hF N) h23 Fm a b hab p h0 h1 u v),
    gaugeAh_odd (Is N).P Fm a b hG hodd,
    gaugeAh_equiv (Is N).P Fm a b hG (fun g p hp => gaugeG_equiv (Is N) (hF N) h23 Fm a b hab g p hp),
    gaugeAh_jets (Is N).P Fm a b CG hK hG
      (fun n₀ k hk p h1 h2 => hGj (Is N).P h23 hgs Fm a b ha hb n₀ k hk p h1 h2),
    gaugeAh_curv (Is N) Fm a b hG (fun p hp => gaugeG_closed (Is N).P h23 hgs Fm a b p hp) hodd
      (fun w h0 h1 => gaugeG_curv (Is N) h23 Fm a b hab w h0 h1)⟩

/-- **Jets of the constructed connection on the tube** (for the atlas lemmas `coreEnd_kernel_clause`,
`bulk_kernel_clause`; radial gauge lemma: `|∇^k A_ext| ≤ C m̃ L_T^{1−k}`): `|∇^k A_F| ≤ C m̃ L_T^{1−k}`, `k ≤ 5`, in the frame
`(λ, dX)` (`nxFramed`), on `{|u| ≤ L_T, |X| < r₁}`, uniformly in `N ≥ N₀`, `F`, `n₀`. From `gaugeExt_main`: `Ah = A` on the
open set `{|X| < r₁}`, which `nxPt` preserves, so the jets agree there; `r₁ ≤ L_T/4 < 9L_T/32`. -/
theorem gaugeA_jets {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ N, N₀ ≤ N → ∀ (Fm : Fam) (n₀ : E3) (k : ℕ), k ≤ 5 → ∀ p : NX,
      ‖p.1‖ ≤ (Is N).P.LT → ‖p.2‖ < (Is N).P.r1 →
      ‖iteratedFDeriv ℝ k (nxFramed (Is N).P n₀
        (fun q ↦ ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) ((Is N).N.A Fm q))) p‖ ≤
        C * Scales.mt (Is N).P * (Is N).P.LT ^ (1 - (k : ℤ)) := by
  obtain ⟨C, N₀, hC, h⟩ := gaugeExt_main hI hF
  refine ⟨C, N₀, hC, fun N hN Fm n₀ k hk p hp1 hp2 => ?_⟩
  obtain ⟨Ah, -, heq, -, -, hj, -⟩ := h N hN Fm
  have hopen : IsOpen {q : NX | ‖q.2‖ < (Is N).P.r1} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hev : nxFramed (Is N).P n₀
        (fun q ↦ ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) ((Is N).N.A Fm q)) =ᶠ[𝓝 p]
      nxFramed (Is N).P n₀ (fun q ↦ ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q)) := by
    filter_upwards [hopen.mem_nhds hp2] with q hq
    have hq' : ‖(nxPt (Is N).P n₀ q).2‖ < (Is N).P.r1 := hq
    unfold nxFramed
    dsimp only
    rw [← heq _ hq']
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
  have hr1 := (Is N).P.r1_le
  have hLT := (Is N).P.LT_pos
  exact hj n₀ k hk p hp1 (by linarith)

end GaugeExtX
end Approx
end EinsteinSmallDiameter
