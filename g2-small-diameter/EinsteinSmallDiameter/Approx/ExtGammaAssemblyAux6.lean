import EinsteinSmallDiameter.Approx.ExtGammaAssemblyAux4
import EinsteinSmallDiameter.Approx.ExtGammaCoreAux12

/-!
# `ExtGammaAssemblyAux6`: `DW_univ_X6` (A3 per instance)

The shell residual `D_W = [φ_A + basicPull φ_ext] − [φ_prod^TN + m̃ endCore^*φ₁ + a_Fλ¹²³] − dΓ_W` equals, on the chart,
`D_A + m̃(φ₁^TN(Ψ_L) − endCore^*φ₁) + basicPull(K dφ_ext)`: the `Ψ`-part cancels exactly (`endPsiDiff_exact`), the `a_F λ¹²³`
term cancels against `π^*ι₀^*φ_ext` (`phiExt_iota0`), and `φ_ext − π^*ι₀^*φ_ext − dKφ_ext = K dφ_ext` (homotopy).
-/

open scoped ContDiff Manifold ENNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace X6

open Construction Existence Nil AHEndModel Models
open EndDefs
open NPD6

set_option maxHeartbeats 800000 in
/-- **A3 (per instance).** -/
theorem DW_univ_X6 : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (P : Params) (AH : AtiyahHitchinData)
    (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi) (hε : Scales.ε P ≤ 1 / 3)
    (hmr : Scales.mt P * (2 * Scales.rc P) ≤ 1) (Cd : ℝ) (hCd : 0 ≤ Cd)
    (φe : NX → NX [⋀^Fin 3]→L[ℝ] ℝ)
    (hφ : ContDiffOn ℝ ∞ φe {p : NX | ‖p.2‖ < 3 * P.LT / 8})
    (hd : ∀ (n₀ : E3) (k : ℕ), k ≤ 3 → ∀ p : NX, ‖p.1‖ ≤ P.LT → ‖p.2‖ ≤ 9 * P.LT / 32 →
      ‖iteratedFDeriv ℝ k (nxFramed P n₀ (fun q ↦ extDeriv φe q)) p‖ ≤
        Cd * Scales.mt P * Scales.ε P * Real.log (1 / Scales.ε P) * P.LT ^ (-(k : ℤ)))
    (ac : E3 → ℝ)
    (hι : ∀ n : E3, (φe (n, 0)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ E3 E3) =
      ac n • (lam123NX P (n, 0)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ E3 E3))
    (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ), GHPt P AH north x₀ s (2 * Scales.rc P) →
    EndReadU P n₀ north x₀ ψ₀ s (k := 3)
      (fun w ↦ Scales.mt P • (endPhi1With P endPsiL w.1 w.2 - endCorePull AH (phi1X P AH) w)) 3
      (|Scales.τ₀ P| * Scales.rc P * Scales.ε P) →
    EndReadU P n₀ north x₀ ψ₀ s (k := 3)
      (fun w ↦ (endPhiA P w.1 w.2 + basicPull P φe w) -
        (endPhiTN P w.1 w.2 + Scales.mt P • endCorePull AH (phi1X P AH) w + ac w.1 • lam123W P w.1) -
        extDeriv (endGammaCore P φe) w) 3
      (|Scales.τ₀ P| * Scales.rc P * ((C₁ + C₂ * Cd) * Scales.ε P * Real.log (1 / Scales.ε P))) := by
  obtain ⟨C1, hC1, hM⟩ := EGM9.endMatchA_readU_X2
  obtain ⟨Ck, hCk, hK⟩ := kr_X6 3
  refine ⟨5 * C1 + 1, 4 * Ck, by positivity, by positivity, ?_⟩
  intro P AH hgs hε hmr Cd hCd φe hφ hd ac hι n₀ north x₀ ψ₀ s hG hf2
  have hε0 := eps_pos_X6 P
  have hg := P.gs_pos
  have hlog := one_le_log_X6 hε0 hε
  have hrc := rc_pos_X6 P
  have hLT := P.LT_pos
  have hm := mt_pos_X6 P
  have hr0 : 0 ≤ P.gs * ‖x₀‖ := by have := P.gs_pos; positivity
  have hr2 : P.gs * ‖x₀‖ ≤ 2 * Scales.rc P := hG.2.2.2.1
  obtain ⟨hs2, hs1⟩ := scale2_X6 P hgs _ hr0 hr2
  obtain ⟨hmrc, hmLT, hmgs⟩ := scale_X6 P hgs
  have hmr' : Scales.mt P * (P.gs * ‖x₀‖) ≤ 1 := by
    calc _ ≤ Scales.mt P * (2 * Scales.rc P) := by gcongr
      _ ≤ 1 := hmr
  set L := Real.log (1 / Scales.ε P) with hLdef
  have hL0 : 0 ≤ L := by linarith
  have hB'0 : 0 ≤ Cd * Scales.mt P * Scales.ε P * L := by positivity
  have hτ : |Scales.τ₀ P| = 2 * Scales.mt P := by
    unfold Scales.τ₀
    rw [abs_mul, abs_of_nonneg hm.le]; norm_num
  have hopen : IsOpen {p : NX | ‖p.2‖ < 3 * P.LT / 8} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hdφ : ContDiffOn ℝ ∞ (extDeriv φe) {p : NX | ‖p.2‖ < 3 * P.LT / 8} :=
    TauCeti.contDiffOn_extDeriv hφ hopen (by simp)
  have R1 := hM P AH n₀ north x₀ ψ₀ s _ hG hmr'
  have R4 := hK P AH n₀ north x₀ ψ₀ s (extDeriv φe) _ hB'0 hG hdφ
    (fun i hi p h1 h2 ↦ hd n₀ i (by omega) p h1 h2)
  have τ0 : 0 ≤ |Scales.τ₀ P| * Scales.rc P * Scales.ε P := by positivity
  have R12 := endReadU_add'_X1 P n₀ north x₀ ψ₀ s _ _ 3 _ _ (by positivity) τ0 R1 hf2
  have R124 := endReadU_add'_X1 P n₀ north x₀ ψ₀ s _ _ 3 _ _ (by positivity) (by positivity) R12 R4
  refine endReadU_mono_X6 P n₀ north x₀ ψ₀ s _ 3 _ _
    (endReadU_congr_X1 P n₀ north x₀ ψ₀ s _ _ 3 _ (fun v hv ↦ ?_) R124) ?_
  · obtain ⟨c1, c2⟩ := chart_pt_X6 P AH n₀ north x₀ ψ₀ s hG v hv
    set w := ghChartW P n₀ north x₀ ψ₀ s v with hw
    have h1 := extDeriv_core_X6 P φe (3 * P.LT / 8) hφ w c1 c2
    have h2 := K_identity_X6 P φe (3 * P.LT / 8) hφ w c2
    have h4 := basicPull_iota_X6 P φe ac hι w
    have h5 : extDeriv (fun w' : W => (Scales.mt P * P.gs ^ 4) • endBetaPsi w'.2) w =
        (Scales.mt P * P.gs ^ 4) • (endPsiP w.2 - endPsiL w.2) := by
      have := endPsiDiff_exact w.1 w.2 c1
      rw [← this]
      exact extDeriv_smul (Scales.mt P * P.gs ^ 4) (fun q : W => endBetaPsi q.2)
    have h3 : extDeriv (basicPull P (endRadialK φe)) w = basicPull P φe w - ac w.1 • lam123W P w.1 -
        basicPull P (endRadialK (extDeriv φe)) w := by
      rw [h2, h4]; abel
    simp only [Pi.add_apply, h1, h3, h5]
    unfold endPhi1With
    module
  have hεL : Scales.ε P ≤ Scales.ε P * L := le_mul_of_one_le_right hε0.le hlog
  have hε1 : Scales.ε P ≤ 1 := by linarith
  have hτ' : |Scales.τ₀ P| * Scales.rc P = Real.pi / 20 * Scales.ε P := by
    rw [hτ]; calc 2 * Scales.mt P * Scales.rc P = 2 * (Scales.mt P * Scales.rc P) := by ring
      _ = _ := by rw [hmrc]; ring
  rw [hτ']
  -- bounds of the pieces
  have hr_sq : (Scales.mt P * (P.gs * ‖x₀‖)) ^ 2 ≤ (Real.pi / 20 * Scales.ε P) ^ 2 := by
    gcongr
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have e1 : Scales.mt P ^ 2 * (P.gs * ‖x₀‖) ^ 2 ≤ Real.pi / 20 * Scales.ε P * Scales.ε P := by
    calc Scales.mt P ^ 2 * (P.gs * ‖x₀‖) ^ 2 = (Scales.mt P * (P.gs * ‖x₀‖)) ^ 2 := by ring
      _ ≤ (Real.pi / 20 * Scales.ε P) ^ 2 := hr_sq
      _ = Real.pi / 20 * Scales.ε P * (Real.pi / 20 * Scales.ε P) := by ring
      _ ≤ Real.pi / 20 * Scales.ε P * Scales.ε P := by
        have h20 : Real.pi / 20 ≤ 1 := by linarith
        have : Real.pi / 20 * Scales.ε P ≤ Scales.ε P := mul_le_of_le_one_left hε0.le h20
        gcongr
  have e2 : Scales.mt P * P.gs + Scales.mt P ^ 2 * (P.gs * ‖x₀‖) ^ 2 ≤ 5 * (Real.pi / 20 * Scales.ε P * Scales.ε P) := by
    rw [hmgs]; nlinarith [e1]
  have e2' := mul_le_mul_of_nonneg_left e2 hC1
  have e3 : Ck * (Cd * Scales.mt P * Scales.ε P * L) * P.LT =
      (Real.pi / 20 * Scales.ε P) * ((4 * Ck) * Cd * Scales.ε P * L) := by
    calc _ = Ck * Cd * (Scales.mt P * P.LT) * Scales.ε P * L := by ring
      _ = Ck * Cd * (Real.pi / 5 * Scales.ε P) * Scales.ε P * L := by rw [hmLT]
      _ = _ := by ring
  have f1 : 0 ≤ (Real.pi / 20 * Scales.ε P) * (5 * C1) * (Scales.ε P * L - Scales.ε P) :=
    mul_nonneg (by positivity) (by linarith)
  have f2 : 0 ≤ (Real.pi / 20 * Scales.ε P) * (Scales.ε P * L - Scales.ε P) :=
    mul_nonneg (by positivity) (by linarith)
  nlinarith [e2', e3, f1, f2]

end X6
end Approx
end EinsteinSmallDiameter
