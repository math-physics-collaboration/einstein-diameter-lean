import EinsteinSmallDiameter.Approx.ExtGammaAssemblyAux3
import EinsteinSmallDiameter.Approx.ExtGammaMatchAux39

/-!
# `ExtGammaAssemblyAux4`: helper facts at the chart points, and `gammaCore_univ_X6`, `dGammaCore_univ_X6`

Per-instance versions (one `Params`, explicit scale hypotheses, the jets of `φ_ext` as hypotheses) of the lemmas
`gammaCore_readU` (A1) and `dGammaCore_readU` (A2) of `ExtGammaLeaves.lean`, with constants independent of the instance.
-/

open scoped ContDiff Manifold ENNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace X6

open Construction Existence Nil AHEndModel Models
open EndDefs
open NPD6
open Construction.PrequantumCert

theorem mt_pos_X6 (P : Params) : 0 < Scales.mt P := by
  unfold Scales.mt
  have := P.L2_pos; have := P.L3_pos; have := P.LT_pos
  positivity

theorem eps_pos_X6 (P : Params) : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos

theorem rc_pos_X6 (P : Params) : 0 < Scales.rc P := by
  unfold Scales.rc; linarith [P.LT_pos]

/-- the chart points are in the region `|z|² > 2`, `g_s|z|² < 3L_T/8` -/
theorem chart_pt_X6 (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ)
    (hG : GHPt P AH north x₀ s (2 * Scales.rc P)) (v : E7) (hv : v ∈ ball (0 : E7) 1) :
    2 < sqNorm (ghChartW P n₀ north x₀ ψ₀ s v).2 ∧ P.gs * sqNorm (ghChartW P n₀ north x₀ ψ₀ s v).2 < 3 * P.LT / 8 := by
  have hb := gh_ball_U P AH north x₀ ψ₀ s _ hG v hv
  obtain ⟨_, hgx, _, _⟩ := region_X6 P AH north x₀ s hG
  have h1 : 2 * AH.R₁ < ‖x₀‖ := hG.2.1
  have h2 := AH.two_lt_R₁
  have e : (ghChartW P n₀ north x₀ ψ₀ s v).2 = ghF P north x₀ ψ₀ s (wProj v) := rfl
  rw [e]
  have hg := P.gs_pos
  have hLT := P.LT_pos
  refine ⟨by linarith [hb.1], ?_⟩
  calc P.gs * sqNorm (ghF P north x₀ ψ₀ s (wProj v)) ≤ P.gs * (9 / 8 * ‖x₀‖) := by gcongr; exact hb.2
    _ = 9 / 8 * (P.gs * ‖x₀‖) := by ring
    _ < 3 * P.LT / 8 := by linarith

theorem diff_X6 (P : Params) (φe : NX → NX [⋀^Fin 3]→L[ℝ] ℝ) (ρ : ℝ)
    (hφ : ContDiffOn ℝ ∞ φe {p : NX | ‖p.2‖ < ρ}) (w : W) (h2 : 2 < sqNorm w.2) (hρ : P.gs * sqNorm w.2 < ρ) :
    DifferentiableAt ℝ (fun w' : W => endGammaA P w'.1 w'.2) w ∧
    DifferentiableAt ℝ (fun w' : W => (Scales.mt P * P.gs ^ 4) • endBetaPsi w'.2) w ∧
    DifferentiableAt ℝ (basicPull P (endRadialK φe)) w := by
  have hmem : w ∈ X3c.OmW := h2
  refine ⟨?_, ?_, ?_⟩
  · exact ((X3c.cd_GammaA P).contDiffAt (X3c.isOpen_OmW.mem_nhds hmem)).differentiableAt (by simp)
  · have h : ContDiffOn ℝ ∞ (fun w' : W => (Scales.mt P * P.gs ^ 4) • endBetaPsi w'.2) X3c.OmW :=
      (contDiffOn_const (c := Scales.mt P * P.gs ^ 4)).smul (X3c.cd_snd_comp X3c.cd_betaPsi)
    exact (h.contDiffAt (X3c.isOpen_OmW.mem_nhds hmem)).differentiableAt (by simp)
  · have hK := basicPull_contDiffOn_X3 P (endRadialK φe) ρ (endRadialK_contDiffOn_X3 φe ρ hφ)
    have hopen : IsOpen {w : W | endXmap P w ∈ {p : NX | ‖p.2‖ < ρ}} :=
      isOpen_lt (continuous_norm.comp (continuous_snd.comp (contDiff_endXmap_X1 P).continuous)) continuous_const
    have hm : w ∈ {w : W | endXmap P w ∈ {p : NX | ‖p.2‖ < ρ}} := by
      show ‖P.gs • Xt w.2‖ < ρ
      rw [norm_smul, npd_norm_Xt, Real.norm_of_nonneg P.gs_pos.le]; exact hρ
    exact (hK.contDiffAt (hopen.mem_nhds hm)).differentiableAt (by simp)

/-- `extDeriv` of `Γ_W` (uncut) at a chart point -/
theorem extDeriv_core_X6 (P : Params) (φe : NX → NX [⋀^Fin 3]→L[ℝ] ℝ) (ρ : ℝ)
    (hφ : ContDiffOn ℝ ∞ φe {p : NX | ‖p.2‖ < ρ}) (w : W) (h2 : 2 < sqNorm w.2) (hρ : P.gs * sqNorm w.2 < ρ) :
    extDeriv (endGammaCore P φe) w = extDeriv (fun w' : W => endGammaA P w'.1 w'.2) w +
      extDeriv (fun w' : W => (Scales.mt P * P.gs ^ 4) • endBetaPsi w'.2) w +
      extDeriv (basicPull P (endRadialK φe)) w := by
  obtain ⟨d1, d2, d3⟩ := diff_X6 P φe ρ hφ w h2 hρ
  have e : endGammaCore P φe = fun w' : W => (endGammaA P w'.1 w'.2 + (Scales.mt P * P.gs ^ 4) • endBetaPsi w'.2) +
      basicPull P (endRadialK φe) w' := rfl
  have hab : DifferentiableAt ℝ (fun w' : W => endGammaA P w'.1 w'.2 + (Scales.mt P * P.gs ^ 4) • endBetaPsi w'.2) w :=
    d1.add d2
  rw [e, extDeriv_fun_add hab d3, extDeriv_fun_add d1 d2]

theorem scale2_X6 (P : Params) (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi) (r : ℝ) (hr0 : 0 ≤ r)
    (hr : r ≤ 2 * Scales.rc P) :
    Scales.mt P * r ^ 2 ≤ Scales.rc P * (Real.pi / 10 * Scales.ε P) ∧
      Scales.mt P * r ≤ Real.pi / 20 * Scales.ε P := by
  obtain ⟨h1, _, _⟩ := scale_X6 P hgs
  have hm := mt_pos_X6 P
  have hrc := rc_pos_X6 P
  constructor
  · calc Scales.mt P * r ^ 2 ≤ Scales.mt P * (2 * Scales.rc P) ^ 2 := by gcongr
      _ = 4 * Scales.rc P * (Scales.mt P * Scales.rc P) := by ring
      _ = _ := by rw [h1]; ring
  · calc Scales.mt P * r ≤ Scales.mt P * (2 * Scales.rc P) := by gcongr
      _ = 2 * (Scales.mt P * Scales.rc P) := by ring
      _ = _ := by rw [h1]; ring

/-- **A1 (per instance).** -/
theorem gammaCore_univ_X6 : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (P : Params) (AH : AtiyahHitchinData)
    (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi) (hε : Scales.ε P ≤ 1 / 3)
    (hmr : Scales.mt P * (2 * Scales.rc P) ≤ 1) (Ce : ℝ) (hCe : 0 ≤ Ce) (φe : NX → NX [⋀^Fin 3]→L[ℝ] ℝ)
    (hφ : ContDiffOn ℝ ∞ φe {p : NX | ‖p.2‖ < 3 * P.LT / 8})
    (hj : ∀ (n₀ : E3) (k : ℕ), k ≤ 4 → ∀ p : NX, ‖p.1‖ ≤ P.LT → ‖p.2‖ ≤ 9 * P.LT / 32 →
      ‖iteratedFDeriv ℝ k (nxFramed P n₀ φe) p‖ ≤ Ce * Scales.ε P * Real.log (1 / Scales.ε P) * P.LT ^ (-(k : ℤ)))
    (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ), GHPt P AH north x₀ s (2 * Scales.rc P) →
    EndReadU P n₀ north x₀ ψ₀ s (endGammaCore P φe) 3
      (Scales.rc P * ((C₁ + C₂ * Ce) * Scales.ε P * Real.log (1 / Scales.ε P))) := by
  obtain ⟨Ca, hCa, hA⟩ := EGM9.endGammaA_readU_X2
  obtain ⟨Cb, hCb, hB⟩ := EGM9.endBetaPsi_readU_X2
  obtain ⟨Ck, hCk, hK⟩ := kr_X6 2
  refine ⟨(Ca + Cb) * (Real.pi / 10), 8 * Ck, by positivity, by positivity, ?_⟩
  intro P AH hgs hε hmr Ce hCe φe hφ hj n₀ north x₀ ψ₀ s hG
  have hε0 := eps_pos_X6 P
  have hlog := one_le_log_X6 hε0 hε
  have hrc := rc_pos_X6 P
  have hLT := P.LT_pos
  have hm := mt_pos_X6 P
  have hr0 : 0 ≤ P.gs * ‖x₀‖ := by have := P.gs_pos; positivity
  have hr2 : P.gs * ‖x₀‖ ≤ 2 * Scales.rc P := hG.2.2.2.1
  obtain ⟨hs2, hs1⟩ := scale2_X6 P hgs _ hr0 hr2
  have hmr' : Scales.mt P * (P.gs * ‖x₀‖) ≤ 1 := by
    calc _ ≤ Scales.mt P * (2 * Scales.rc P) := by gcongr
      _ ≤ 1 := hmr
  have hB0 : 0 ≤ Ce * Scales.ε P * Real.log (1 / Scales.ε P) := by
    have : 0 ≤ Real.log (1 / Scales.ε P) := by linarith
    positivity
  have RA := hA P AH n₀ north x₀ ψ₀ s _ hG hmr'
  have RB := hB P AH n₀ north x₀ ψ₀ s _ hG
  have RK := hK P AH n₀ north x₀ ψ₀ s φe _ hB0 hG hφ (fun i hi p h1 h2 ↦ hj n₀ i (by omega) p h1 h2)
  have hsum : EndReadU P n₀ north x₀ ψ₀ s (endGammaCore P φe) 3
      (Ca * Scales.mt P * (P.gs * ‖x₀‖) ^ 2 + Cb * Scales.mt P * (P.gs * ‖x₀‖) ^ 2 +
        Ck * (Ce * Scales.ε P * Real.log (1 / Scales.ε P)) * P.LT) :=
    endReadU_add'_X1 P n₀ north x₀ ψ₀ s _ _ 3 _ _ (by positivity) (by positivity)
      (endReadU_add'_X1 P n₀ north x₀ ψ₀ s _ _ 3 _ _ (by positivity) (by positivity) RA RB) RK
  refine endReadU_mono_X6 P n₀ north x₀ ψ₀ s _ 3 _ _ hsum ?_
  have hL : P.LT = 8 * Scales.rc P := by unfold Scales.rc; ring
  set L := Real.log (1 / Scales.ε P) with hLdef
  have hεL : Scales.ε P ≤ Scales.ε P * L := le_mul_of_one_le_right hε0.le hlog
  have e1 : Ca * Scales.mt P * (P.gs * ‖x₀‖) ^ 2 ≤ Ca * (Scales.rc P * (Real.pi / 10 * Scales.ε P)) := by
    rw [mul_assoc]; gcongr
  have e2 : Cb * Scales.mt P * (P.gs * ‖x₀‖) ^ 2 ≤ Cb * (Scales.rc P * (Real.pi / 10 * Scales.ε P)) := by
    rw [mul_assoc]; gcongr
  have h3 : 0 ≤ Scales.rc P * ((Ca + Cb) * (Real.pi / 10)) * (Scales.ε P * L - Scales.ε P) :=
    mul_nonneg (by positivity) (by linarith)
  rw [hL]
  nlinarith [h3, e1, e2]

end X6
end Approx
end EinsteinSmallDiameter
