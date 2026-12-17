import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCutAux11
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCutAux7
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCutAux1

/-!
# The three lemmas of `ShellBoundsLeavesCut` from `sblcx_main`

`sblcx_rY_chart`, `sblcx_chi_chart`, `sblcx_margin` have exactly the statements of `sblc_rY_chart`, `sblc_chi_chart`,
`sblc_margin` in `ShellBoundsLeavesCut.lean` (which cannot be imported here).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace SblcAux

open Construction Existence Nil

theorem sblcx_rY_chart {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (Kr : ℝ → ℝ) (N₀ : ℝ), (∀ A, 0 ≤ Kr A) ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ (Φ : E7 → CoreCover (Is N).P (Is N).AH) (s A : ℝ),
      CoreAdmB (Is N) 0 (2 * Scales.rc (Is N).P) Φ s A → ∀ p ∈ ball (0 : E7) 1,
      Scales.rc (Is N).P / 2 ≤ (Is N).P.gs * (Is N).AH.r (Φ p).1.2 → ∀ m : ℕ, 1 ≤ m → m ≤ 4 →
      ‖iteratedFDeriv ℝ m (fun v ↦ (Is N).P.gs * (Is N).AH.r (Φ v).1.2) p‖ ≤ Kr A * s := by
  obtain ⟨Kr, N₀, hK, h⟩ := sblcx_main hI hY
  exact ⟨Kr, N₀, hK, fun N hN Φ s A hadm p hp hge m hm1 hm4 ↦
    (h N hN Φ s A hadm).2.2.2.2.2 p hp hge m hm1 hm4⟩

theorem sblcx_chi_chart {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (Kχ : ℝ → ℝ) (N₀ : ℝ), (∀ A, 0 ≤ Kχ A) ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ (Φ : E7 → CoreCover (Is N).P (Is N).AH) (s A : ℝ),
      CoreAdmB (Is N) 0 (2 * Scales.rc (Is N).P) Φ s A → ∀ p ∈ ball (0 : E7) 1,
      ‖shellChi (Is N) (Φ p)‖ ≤ 1 ∧ ∀ m : ℕ, 1 ≤ m → m ≤ 4 →
        ‖iteratedFDeriv ℝ m (fun v ↦ shellChi (Is N) (Φ v)) p‖ ≤ Kχ A * (s / Scales.rc (Is N).P) := by
  obtain ⟨Kr, N₀, hK, h⟩ := sblcx_main hI hY
  obtain ⟨Kf, hKf0, hKf⟩ := sblcx_chi_abs
  refine ⟨fun A ↦ Kf (Kr A), N₀, fun A ↦ hKf0 _, fun N hN Φ s A hadm p hp ↦ ?_⟩
  obtain ⟨hs0, hs2, hbd, hcont, hsm, hder⟩ := h N hN Φ s A hadm
  refine ⟨?_, fun m hm1 hm4 ↦ ?_⟩
  · rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(sblcx_chi_mem (Is N) (Φ p)).1], (sblcx_chi_mem (Is N) (Φ p)).2⟩
  · exact hKf (sr_rc_pos (Is N)) hs0 hs2 (hK A) (f := fun v ↦ (Is N).P.gs * (Is N).AH.r (Φ v).1.2)
      (χ := fun v ↦ shellChi (Is N) (Φ v)) (fun v _ ↦ shellChi_eq_Hn (Is N) (Φ v)) hcont hsm hbd hder p hp m hm1 hm4

theorem sblcx_margin {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (c : ℝ → ℝ) (N₀ : ℝ), (∀ A, 0 < c A) ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ (Φ : E7 → CoreCover (Is N).P (Is N).AH) (s A : ℝ),
      CoreAdmB (Is N) 0 (2 * Scales.rc (Is N).P) Φ s A → ∀ p ∈ ball (0 : E7) 1,
      Scales.rc (Is N).P ≤ (Is N).P.gs * (Is N).AH.r (Φ p).1.2 → ∀ p' ∈ ball (0 : E7) 1, ‖p' - p‖ < c A →
      7 * Scales.rc (Is N).P / 8 ≤ (Is N).P.gs * (Is N).AH.r (Φ p').1.2 := by
  obtain ⟨Kr, N₀, hK, h⟩ := sblcx_main hI hY
  refine ⟨fun A ↦ 1 / (16 * (Kr A + 1)), N₀, fun A ↦ by have := hK A; positivity, ?_⟩
  intro N hN Φ s A hadm p hp hge p' hp' hd
  obtain ⟨hs0, hs2, hbd, hcont, hsm, hder⟩ := h N hN Φ s A hadm
  refine sblcx_margin_abs (sr_rc_pos (Is N)) (hK A) hs2 (f := fun v ↦ (Is N).P.gs * (Is N).AH.r (Φ v).1.2)
    hcont (fun q hq hq2 ↦ (hsm q hq hq2).differentiableAt (by norm_num)) (fun q hq hq2 ↦ ?_) hp hp' hge hd
  have := hder q hq hq2 1 le_rfl (by norm_num)
  rwa [norm_iteratedFDeriv_one] at this

end SblcAux
end Approx
end EinsteinSmallDiameter
