import EinsteinSmallDiameter.Approx.ExtGammaAssemblyAux4

/-!
# `ExtGammaAssemblyAux5`: `dGammaCore_univ_X6` (A2 per instance)
-/

open scoped ContDiff Manifold ENNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace X6

open Construction Existence Nil AHEndModel Models
open EndDefs
open NPD6

theorem dGammaCore_univ_X6 : ∃ C₁ C₂ C₃ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ ∀ (P : Params) (AH : AtiyahHitchinData)
    (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi) (hε : Scales.ε P ≤ 1 / 3)
    (hmr : Scales.mt P * (2 * Scales.rc P) ≤ 1) (Ce Cd : ℝ) (hCe : 0 ≤ Ce) (hCd : 0 ≤ Cd)
    (φe : NX → NX [⋀^Fin 3]→L[ℝ] ℝ)
    (hφ : ContDiffOn ℝ ∞ φe {p : NX | ‖p.2‖ < 3 * P.LT / 8})
    (hj : ∀ (n₀ : E3) (k : ℕ), k ≤ 4 → ∀ p : NX, ‖p.1‖ ≤ P.LT → ‖p.2‖ ≤ 9 * P.LT / 32 →
      ‖iteratedFDeriv ℝ k (nxFramed P n₀ φe) p‖ ≤ Ce * Scales.ε P * Real.log (1 / Scales.ε P) * P.LT ^ (-(k : ℤ)))
    (hd : ∀ (n₀ : E3) (k : ℕ), k ≤ 3 → ∀ p : NX, ‖p.1‖ ≤ P.LT → ‖p.2‖ ≤ 9 * P.LT / 32 →
      ‖iteratedFDeriv ℝ k (nxFramed P n₀ (fun q ↦ extDeriv φe q)) p‖ ≤
        Cd * Scales.mt P * Scales.ε P * Real.log (1 / Scales.ε P) * P.LT ^ (-(k : ℤ)))
    (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ), GHPt P AH north x₀ s (2 * Scales.rc P) →
    EndReadU P n₀ north x₀ ψ₀ s (k := 3) (fun w ↦ extDeriv (endGammaCore P φe) w) 3
      ((C₁ + C₂ * Ce + C₃ * Cd) * Scales.ε P * Real.log (1 / Scales.ε P)) := by
  obtain ⟨Cdg, hCdg, hdg⟩ := EGM9.dEndGammaA_readU_X2
  obtain ⟨Cdb, hCdb, hdb⟩ := EGM9.dEndBetaPsi_readU_X2
  obtain ⟨Cr, hCr, hbr⟩ := br_X6 3
  obtain ⟨Ck, hCk, hK⟩ := kr_X6 3
  refine ⟨(Cdg + Cdb) * (Real.pi / 20), 2 * Cr, Ck * (Real.pi / 5), by positivity, by positivity, by positivity, ?_⟩
  intro P AH hgs hε hmr Ce Cd hCe hCd φe hφ hj hd n₀ north x₀ ψ₀ s hG
  have hε0 := eps_pos_X6 P
  have hlog := one_le_log_X6 hε0 hε
  have hrc := rc_pos_X6 P
  have hLT := P.LT_pos
  have hm := mt_pos_X6 P
  have hr0 : 0 ≤ P.gs * ‖x₀‖ := by have := P.gs_pos; positivity
  have hr2 : P.gs * ‖x₀‖ ≤ 2 * Scales.rc P := hG.2.2.2.1
  obtain ⟨hs2, hs1⟩ := scale2_X6 P hgs _ hr0 hr2
  obtain ⟨_, hmLT, _⟩ := scale_X6 P hgs
  have hmr' : Scales.mt P * (P.gs * ‖x₀‖) ≤ 1 := by
    calc _ ≤ Scales.mt P * (2 * Scales.rc P) := by gcongr
      _ ≤ 1 := hmr
  set L := Real.log (1 / Scales.ε P) with hLdef
  have hL0 : 0 ≤ L := by linarith
  have hB0 : 0 ≤ Ce * Scales.ε P * L := by positivity
  have hB'0 : 0 ≤ Cd * Scales.mt P * Scales.ε P * L := by positivity
  have hφ3 : ContDiffOn ℝ 3 φe {p : NX | ‖p.2‖ < 3 * P.LT / 8} := hφ.of_le (by simp)
  have hopen : IsOpen {p : NX | ‖p.2‖ < 3 * P.LT / 8} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hdφ : ContDiffOn ℝ ∞ (extDeriv φe) {p : NX | ‖p.2‖ < 3 * P.LT / 8} :=
    TauCeti.contDiffOn_extDeriv hφ hopen (by simp)
  -- the readings
  have R1 := hdg P AH n₀ north x₀ ψ₀ s _ hG hmr'
  have R2 := hdb P AH n₀ north x₀ ψ₀ s _ hG
  have R3 := hbr P AH n₀ north x₀ ψ₀ s φe _ hB0 hG hφ3 (fun i hi p h1 h2 ↦ hj n₀ i (by omega) p h1 h2)
  have hom0 : ContDiffOn ℝ 3 (om0_X6 φe) {p : NX | ‖p.2‖ < 3 * P.LT / 8} :=
    (om0_contDiff_X6 φe _ (by positivity) 3 hφ3).contDiffOn
  have hj0 := iota_jets_X6 P n₀ φe _ P.LT (3 * P.LT / 8) (by positivity) hφ3
    (fun i hi p h1 h2 ↦ hj n₀ i (by omega) p h1 (by have h3 : ‖p.2‖ ≤ 0 := h2; linarith))
  have R4 := hbr P AH n₀ north x₀ ψ₀ s (om0_X6 φe) _ hB0 hG hom0 (fun i hi p h1 _ ↦ hj0 i hi p h1)
  have R5 := hK P AH n₀ north x₀ ψ₀ s (extDeriv φe) _ hB'0 hG hdφ
    (fun i hi p h1 h2 ↦ hd n₀ i (by omega) p h1 h2)
  have R34 := endReadU_add'_X1 P n₀ north x₀ ψ₀ s _ _ 3 _ _ (by positivity) (by positivity) R3
    (endReadU_neg_X6 P n₀ north x₀ ψ₀ s _ 3 _ R4)
  have R345 := endReadU_add'_X1 P n₀ north x₀ ψ₀ s _ _ 3 _ _ (by positivity) (by positivity) R34
    (endReadU_neg_X6 P n₀ north x₀ ψ₀ s _ 3 _ R5)
  have R12 := endReadU_add'_X1 P n₀ north x₀ ψ₀ s _ _ 3 _ _ (by positivity) (by positivity) R1 R2
  have Rall := endReadU_add'_X1 P n₀ north x₀ ψ₀ s _ _ 3 _ _ (by positivity) (by positivity) R12 R345
  -- pointwise identification on the chart
  have hcong := endReadU_congr_X1 P n₀ north x₀ ψ₀ s _ (fun w ↦ extDeriv (endGammaCore P φe) w) 3 _ (fun v hv ↦ by
    obtain ⟨c1, c2⟩ := chart_pt_X6 P AH n₀ north x₀ ψ₀ s hG v hv
    set w := ghChartW P n₀ north x₀ ψ₀ s v with hw
    have h1 := extDeriv_core_X6 P φe (3 * P.LT / 8) hφ w c1 c2
    have h2 := K_identity_X6 P φe (3 * P.LT / 8) hφ w c2
    have h3 : extDeriv (basicPull P (endRadialK φe)) w = basicPull P φe w + -basicPull P (om0_X6 φe) w +
        -basicPull P (endRadialK (extDeriv φe)) w := by
      rw [h2]; abel
    simp only [Pi.add_apply, h1, h3]
    try abel) Rall
  refine endReadU_mono_X6 P n₀ north x₀ ψ₀ s _ 3 _ _ hcong ?_
  have hεL : Scales.ε P ≤ Scales.ε P * L := le_mul_of_one_le_right hε0.le hlog
  have hε1 : Scales.ε P ≤ 1 := by linarith
  have t1 : Cdg * Scales.mt P * (P.gs * ‖x₀‖) ≤ Cdg * (Real.pi / 20 * (Scales.ε P * L)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hs1.trans (mul_le_mul_of_nonneg_left hεL (by positivity))) hCdg
  have t2 : Cdb * Scales.mt P * (P.gs * ‖x₀‖) ≤ Cdb * (Real.pi / 20 * (Scales.ε P * L)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hs1.trans (mul_le_mul_of_nonneg_left hεL (by positivity))) hCdb
  have hQ : 0 ≤ Ck * Cd * (Real.pi / 5) * Scales.ε P * L := by positivity
  have t5 : Ck * (Cd * Scales.mt P * Scales.ε P * L) * P.LT ≤ Ck * Cd * (Real.pi / 5) * Scales.ε P * L := by
    have : Ck * (Cd * Scales.mt P * Scales.ε P * L) * P.LT =
        (Ck * Cd * (Real.pi / 5) * Scales.ε P * L) * Scales.ε P := by
      calc _ = Ck * Cd * (Scales.mt P * P.LT) * Scales.ε P * L := by ring
        _ = _ := by rw [hmLT]; ring
    rw [this]
    exact mul_le_of_le_one_right hQ hε1
  have t3 : 0 ≤ (Cdg + Cdb) * (Real.pi / 20) * (Scales.ε P * L - Scales.ε P) :=
    mul_nonneg (by positivity) (by linarith)
  nlinarith [t1, t2, t3, t5]

end X6
end Approx
end EinsteinSmallDiameter
