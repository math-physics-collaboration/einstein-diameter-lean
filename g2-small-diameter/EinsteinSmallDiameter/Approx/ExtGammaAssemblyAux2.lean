import EinsteinSmallDiameter.Approx.ExtGammaAssemblyAux1
import EinsteinSmallDiameter.Approx.EndRadialKAux1
import EinsteinSmallDiameter.Approx.ExtGammaCoreAux5
import EinsteinSmallDiameter.Approx.PointRefChartsAux1

/-!
# `ExtGammaAssemblyAux2`: readings of `basicPull ψ` and `basicPull (K ψ)` in the shell chart, with explicit scales

`br_X6 k`: if `|∇^i ψ̂| ≤ B L_T^{-i}` (`i ≤ 3`, frame jets on `{|u| ≤ L_T, |X| ≤ 9L_T/32}`) then `basicPull ψ` reads `≤ C B`
(`GHPt … (2r_c)`, `L_T = 8r_c`).
`kr_X6 k`: same for `basicPull (K ψ)`, reading `≤ C B L_T`.
-/

open scoped ContDiff Manifold ENNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace X6

open Construction Existence Nil AHEndModel Models
open EndDefs

theorem norm_gs_xt_X6 (P : Params) (x₀ : E3) : ‖P.gs • xtOf (fun i ↦ x₀ i)‖ = P.gs * ‖x₀‖ := by
  rw [norm_smul, Real.norm_of_nonneg P.gs_pos.le]
  congr 1
  rw [← xtL_apply_X1]
  exact norm_xtL_X1 x₀

theorem region_X6 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (s : ℝ)
    (hG : GHPt P AH north x₀ s (2 * Scales.rc P)) :
    s ≤ P.LT / 4 ∧ P.gs * ‖x₀‖ ≤ P.LT / 4 ∧
    (∀ p : NX, ‖p.1‖ ≤ s → ‖p.2 - P.gs • xtOf (fun i ↦ x₀ i)‖ ≤ s / 8 → ‖p.1‖ ≤ P.LT ∧ ‖p.2‖ ≤ 9 * P.LT / 32) ∧
    (∀ p : NX, ‖p.1‖ < 2 * s ∧ ‖p.2 - P.gs • xtOf (fun i ↦ x₀ i)‖ < s / 4 → ‖p.2‖ < 3 * P.LT / 8) := by
  obtain ⟨hs0, _, hs1, hs2, _⟩ := hG
  have hrc : Scales.rc P = P.LT / 8 := rfl
  have hn := norm_gs_xt_X6 P x₀
  have hLT := P.LT_pos
  have hgx : P.gs * ‖x₀‖ ≤ P.LT / 4 := by rw [hrc] at hs2; linarith
  refine ⟨by linarith, hgx, ?_, ?_⟩
  · intro p h1 h2
    have h3 : ‖p.2‖ ≤ ‖p.2 - P.gs • xtOf (fun i ↦ x₀ i)‖ + ‖P.gs • xtOf (fun i ↦ x₀ i)‖ := by
      have := norm_add_le (p.2 - P.gs • xtOf (fun i ↦ x₀ i)) (P.gs • xtOf (fun i ↦ x₀ i))
      simpa using this
    refine ⟨by linarith, by linarith⟩
  · intro p ⟨h1, h2⟩
    have h3 : ‖p.2‖ ≤ ‖p.2 - P.gs • xtOf (fun i ↦ x₀ i)‖ + ‖P.gs • xtOf (fun i ↦ x₀ i)‖ := by
      have := norm_add_le (p.2 - P.gs • xtOf (fun i ↦ x₀ i)) (P.gs • xtOf (fun i ↦ x₀ i))
      simpa using this
    linarith

theorem pow_zpow_le_X6 {s L : ℝ} (hs : 0 ≤ s) (hsL : s ≤ L) (hL : 0 < L) (i : ℕ) :
    s ^ i * L ^ (-(i : ℤ)) ≤ 1 := by
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, ← div_pow]
  exact pow_le_one₀ (div_nonneg hs hL.le) ((div_le_one hL).2 hsL)

theorem br_X6 (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3)
    (ψ₀ s : ℝ) (om : NX → NX [⋀^Fin k]→L[ℝ] ℝ) (B : ℝ), 0 ≤ B →
    GHPt P AH north x₀ s (2 * Scales.rc P) →
    ContDiffOn ℝ 3 om {p : NX | ‖p.2‖ < 3 * P.LT / 8} →
    (∀ i ≤ 3, ∀ p : NX, ‖p.1‖ ≤ P.LT → ‖p.2‖ ≤ 9 * P.LT / 32 →
      ‖iteratedFDeriv ℝ i (nxFramed P n₀ om) p‖ ≤ B * P.LT ^ (-(i : ℤ))) →
    EndReadU P n₀ north x₀ ψ₀ s (basicPull P om) 3 (C * B) := by
  obtain ⟨Cj, h0, h⟩ := basicPull_read_X1 3 k
  refine ⟨Cj, h0, fun P AH n₀ north x₀ ψ₀ s om B hB0 hG hom hj ↦ ?_⟩
  obtain ⟨hsL, _, hr1, hr2⟩ := region_X6 P AH north x₀ s hG
  have hs0 := hG.1
  refine h P AH n₀ north x₀ ψ₀ s (2 * Scales.rc P) om B hG (fun v hv ↦ ?_) ?_ ?_
  · have hw : ‖wProj v‖ < 1 := (prc_wProj_norm_le v).trans_lt (by simpa using hv)
    exact (ghZ_spec_U north _ _ (ghx_region_X1 P AH north x₀ s _ hG (wProj v) hw)).2
  · exact (EndRadialKAux.contDiffOn_nxFramed P n₀ om hom).mono (fun p hp ↦ hr2 p hp)
  · intro i hi p h1 h2
    obtain ⟨a1, a2⟩ := hr1 p h1 h2
    have := hj i hi p a1 a2
    have h4 := pow_zpow_le_X6 hs0.le (hsL.trans (by linarith [P.LT_pos])) P.LT_pos i
    calc s ^ i * ‖iteratedFDeriv ℝ i (nxFramed P n₀ om) p‖ ≤ s ^ i * (B * P.LT ^ (-(i : ℤ))) := by gcongr
      _ = B * (s ^ i * P.LT ^ (-(i : ℤ))) := by ring
      _ ≤ B * 1 := by gcongr
      _ = B := mul_one B

theorem kr_X6 (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3)
    (ψ₀ s : ℝ) (om : NX → NX [⋀^Fin (k + 1)]→L[ℝ] ℝ) (B : ℝ), 0 ≤ B →
    GHPt P AH north x₀ s (2 * Scales.rc P) →
    ContDiffOn ℝ ∞ om {p : NX | ‖p.2‖ < 3 * P.LT / 8} →
    (∀ i ≤ 3, ∀ p : NX, ‖p.1‖ ≤ P.LT → ‖p.2‖ ≤ 9 * P.LT / 32 →
      ‖iteratedFDeriv ℝ i (nxFramed P n₀ om) p‖ ≤ B * P.LT ^ (-(i : ℤ))) →
    EndReadU P n₀ north x₀ ψ₀ s (basicPull P (endRadialK om)) 3 (C * B * P.LT) := by
  obtain ⟨Cb, hCb, hbr⟩ := br_X6 k
  obtain ⟨Cj, hCj, hK⟩ := endRadialK_framed_jets_X5 3
  refine ⟨Cb * Cj, by positivity, fun P AH n₀ north x₀ ψ₀ s om B hB0 hG hom hj ↦ ?_⟩
  have hLT := P.LT_pos
  have hρ : 4 * (9 * P.LT / 32) / 3 = 3 * P.LT / 8 := by ring
  have hK' := hK P n₀ om B P.LT (9 * P.LT / 32) (by positivity) (by linarith)
    (by rw [hρ]; exact hom.of_le (by simp)) hj
  have := hbr P AH n₀ north x₀ ψ₀ s (endRadialK om) (Cj * B * P.LT) (by positivity) hG
    ((endRadialK_contDiffOn_X3 om _ hom).of_le (by simp)) ?_
  · convert this using 1; ring
  · intro i hi p h1 h2
    refine (hK' i hi p h1 h2).trans (le_of_eq ?_)
    rw [show (1 : ℤ) - (i : ℤ) = 1 + (-(i : ℤ)) by ring, zpow_add₀ hLT.ne', zpow_one]
    ring

end X6
end Approx
end EinsteinSmallDiameter
