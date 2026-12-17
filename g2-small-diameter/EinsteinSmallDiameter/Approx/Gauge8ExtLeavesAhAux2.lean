import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesAhAux1

/-! Helpers 2: jets (NA6) and the curvature identity (NA5). -/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX

open Construction Construction.PrequantumCert Nil EndDefs AHEndModel

theorem gaugeAh_jets_aux (P : Params) (Fm : Fam) (a b CG : ℝ) (hK : EndRadialKJets 5)
    (hG : ContDiffOn ℝ ∞ (gaugeG P Fm a b) {p : NX | ‖p.2‖ < 3 * P.LT / 8})
    (hGj : ∀ (n₀ : E3) (k : ℕ), k ≤ 5 → ∀ p : NX, ‖p.1‖ ≤ P.LT → ‖p.2‖ ≤ 9 * P.LT / 32 →
      ‖iteratedFDeriv ℝ k (nxFramed P n₀ (gaugeG P Fm a b)) p‖ ≤ CG * Scales.mt P * P.LT ^ (-(k : ℤ))) :
    ∀ (n₀ : E3) (k : ℕ), k ≤ 5 → ∀ p : NX, ‖p.1‖ ≤ P.LT → ‖p.2‖ ≤ 9 * P.LT / 32 →
      ‖iteratedFDeriv ℝ k (nxFramed P n₀
        (fun q ↦ ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (gaugeAh P Fm a b q))) p‖ ≤
        (Classical.choose hK * CG) * Scales.mt P * P.LT ^ (1 - (k : ℤ)) := by
  intro n₀ k hk p hp1 hp2
  have hLT := P.LT_pos
  have hρ : (0:ℝ) < 9 * P.LT / 32 := by positivity
  have hρL : 9 * P.LT / 32 ≤ P.LT := by linarith
  have hset : {p : NX | ‖p.2‖ < 4 * (9 * P.LT / 32) / 3} = {p : NX | ‖p.2‖ < 3 * P.LT / 8} := by
    ext q; simp only [Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  have hG' : ContDiffOn ℝ (5 : ℕ) (gaugeG P Fm a b) {p : NX | ‖p.2‖ < 4 * (9 * P.LT / 32) / 3} := by
    rw [hset]; exact hG.of_le (by simp)
  obtain ⟨hC0, hspec⟩ := Classical.choose_spec hK
  have hmain := hspec P n₀ (gaugeG P Fm a b) (CG * Scales.mt P) P.LT (9 * P.LT / 32) hρ hρL hG' (fun i hi => hGj n₀ i hi) k hk p hp1 hp2
  have hopen : IsOpen {x : NX | ‖x.2‖ < 3 * P.LT / 8} := isOpen_lt continuous_snd.norm continuous_const
  have heq : nxFramed P n₀ (fun q ↦ ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (gaugeAh P Fm a b q))
      =ᶠ[nhds p] nxFramed P n₀ (endRadialK (gaugeG P Fm a b)) := by
    filter_upwards [hopen.mem_nhds (show ‖p.2‖ < 3 * P.LT / 8 by linarith)] with x hx
    have hx' : ‖(nxPt P n₀ x).2‖ < 3 * P.LT / 8 := hx
    unfold nxFramed
    beta_reduce
    rw [gaugeAh_of_mem P Fm a b _ hx']
    simp
  rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds]
  calc _ ≤ _ := hmain
    _ = _ := by ring

theorem fderiv_endXmap_aux (P : Params) (q : W) :
    fderiv ℝ (endXmap P) q = (ContinuousLinearMap.fst ℝ E3 C2).prod
      (P.gs • (fderiv ℝ Xt q.2).comp (ContinuousLinearMap.snd ℝ E3 C2)) := by
  have hX : DifferentiableAt ℝ Xt q.2 := (nph2_contDiff_Xt.differentiable (by simp)) q.2
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk
    ((hX.hasFDerivAt.comp q (hasFDerivAt_snd (𝕜 := ℝ) (p := q))).const_smul P.gs)
  exact h.fderiv

theorem endAform_eq_basicPull_aux (P : Params) (Ah : NX → (NX →L[ℝ] ℝ)) (q : W) :
    endAform P Ah q = basicPull P (fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah x)) q := by
  unfold endAform basicPull
  rw [fderiv_endXmap_aux]
  ext v
  simp [endXmap, endX, ContinuousAlternatingMap.compContinuousLinearMap_apply]

theorem gaugeAh_curv_aux (I : ConstructionInput) (Fm : Fam) (a b : ℝ)
    (hG : ContDiffOn ℝ ∞ (gaugeG I.P Fm a b) {p : NX | ‖p.2‖ < 3 * I.P.LT / 8})
    (hclosed : ∀ p : NX, ‖p.2‖ < 3 * I.P.LT / 8 → extDeriv (gaugeG I.P Fm a b) p = 0)
    (hodd : ∀ p : NX, ‖p.2‖ < 3 * I.P.LT / 8 →
      (gaugeG I.P Fm a b (nxSigma p)).compContinuousLinearMap (fderiv ℝ nxSigma p) = -gaugeG I.P Fm a b p)
    (hcurv : ∀ w : W, 0 < sqNorm w.2 → I.P.gs * sqNorm w.2 < 3 * I.P.LT / 8 →
      basicPull I.P (gaugeG I.P Fm a b) w =
        basicPull I.P (nxPullB I.P Fm (gCurvE I)) w - I.P.gs • extDeriv (fun w' : W ↦ endTheta w'.2) w) :
    ∀ w : W, 0 < sqNorm w.2 → I.P.gs * sqNorm w.2 < 3 * I.P.LT / 8 →
      extDeriv (endAform I.P (gaugeAh I.P Fm a b)) w =
        basicPull I.P (nxPullB I.P Fm (gCurvE I)) w - I.P.gs • extDeriv (fun w' : W ↦ endTheta w'.2) w := by
  intro w hw0 hw
  set ρ : ℝ := 3 * I.P.LT / 8 with hρ
  have hLT := I.P.LT_pos
  have hG2 : ContDiffOn ℝ 2 (gaugeG I.P Fm a b) {p : NX | ‖p.2‖ < ρ} := hG.of_le (by simp)
  have hK2 : ContDiffOn ℝ 2 (endRadialK (gaugeG I.P Fm a b)) {p : NX | ‖p.2‖ < ρ} :=
    (endRadialK_contDiffOn_X3 (gaugeG I.P Fm a b) ρ hG).of_le (by simp)
  have hdK : ∀ q : NX, ‖q.2‖ < ρ → extDeriv (endRadialK (gaugeG I.P Fm a b)) q = gaugeG I.P Fm a b q := by
    intro q hq
    have hom := endRadialK_homotopy_on_X1 (gaugeG I.P Fm a b) ρ hG2 q hq
    have h0 : ‖(q.1, (0 : E3)).2‖ < ρ := by simp; positivity
    have hi := iota0_zero_of_odd_X5 (gaugeG I.P Fm a b) q.1 (hodd (q.1, 0) h0)
    have hK0 : endRadialK (extDeriv (gaugeG I.P Fm a b)) q = 0 := by
      unfold endRadialK
      have : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          ((extDeriv (gaugeG I.P Fm a b) (q.1, s • q.2)).curryLeft (0, q.2)).compContinuousLinearMap (mDil s) = 0 := by
        intro s hs
        rw [Set.uIcc_of_le zero_le_one] at hs
        have hn : ‖(q.1, s • q.2).2‖ < ρ := by
          show ‖s • q.2‖ < ρ
          rw [norm_smul, Real.norm_of_nonneg hs.1]
          nlinarith [norm_nonneg q.2, hs.2]
        rw [hclosed _ hn]
        ext v; simp
      rw [intervalIntegral.integral_congr this]
      simp
    rw [hi, hK0, sub_zero, add_zero] at hom
    exact hom.symm
  have hopen : IsOpen {q : W | ‖(endXmap I.P q).2‖ < ρ} :=
    isOpen_lt ((contDiff_endXmap_X1 I.P).continuous.snd.norm) continuous_const
  have hwn : ‖(endXmap I.P w).2‖ < ρ := by
    show ‖I.P.gs • Xt w.2‖ < ρ
    rw [norm_smul, npd_norm_Xt, Real.norm_of_nonneg I.P.gs_pos.le]; exact hw
  have h1 : endAform I.P (gaugeAh I.P Fm a b) =ᶠ[nhds w] basicPull I.P (endRadialK (gaugeG I.P Fm a b)) := by
    filter_upwards [hopen.mem_nhds hwn] with q hq
    rw [endAform_eq_basicPull_aux]
    unfold basicPull
    beta_reduce
    rw [gaugeAh_of_mem I.P Fm a b _ hq]
    simp
  rw [← hcurv w hw0 hw]
  unfold extDeriv
  rw [h1.fderiv_eq]
  show extDeriv (basicPull I.P (endRadialK (gaugeG I.P Fm a b))) w = _
  rw [basicPull_extDeriv_X1 I.P _ w ρ hK2 hw]
  unfold basicPull
  rw [hdK _ hwn]

end GaugeExtX
end Approx
end EinsteinSmallDiameter
