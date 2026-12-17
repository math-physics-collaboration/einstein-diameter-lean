import EinsteinSmallDiameter.Approx.AtlasEndRawAux14
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAuxW4E13

/-!
# AtlasModelsCoreReadingCrudeAuxW4E14: copy of the `GHPtG`-dependent part of `AtlasEndRawAux14` for the centres
`GHPtW4` (lower radius `R₁ + 1`, scale `s ≤ g_s|x₀|/(8(R₁+2))`); declarations renamed `…G` → `…W4`.
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate

open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter

namespace Approx

namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₇" => 𝓘(ℝ, E7)

local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem end_c_boundW4 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (s : ℝ)
    (h : GHPtW4 P AH north x₀ s (2 * Scales.rc P)) : |s * P.LT / (P.L2 * P.L3)| ≤ 1 / 64 := by
  obtain ⟨hs, -, hsle, hhi, -⟩ := h
  have hLT := P.LT_pos
  have h2 := P.L2_ge
  have h3 := P.L3_ge
  have hL23 : 16 * P.LT ^ 2 ≤ P.L2 * P.L3 := by nlinarith
  have hpos : 0 < P.L2 * P.L3 := by nlinarith
  have hrc : Scales.rc P = P.LT / 8 := rfl
  have hs4 : s ≤ P.LT / 4 := by rw [hrc] at hhi; linarith
  rw [abs_of_nonneg (by positivity), div_le_iff₀ hpos]
  have h4 : s * P.LT ≤ P.LT / 4 * P.LT := mul_le_mul_of_nonneg_right hs4 hLT.le
  nlinarith


theorem phiProdX_end_mainW4 (AH : AtiyahHitchinData) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ),
      GHPtW4 P AH north x₀ s (2 * Scales.rc P) →
      RefPhi (phiProdX P AH) (endChartU P AH n₀ north x₀ ψ₀ s) s A₀ := by
  obtain ⟨m, hm, hmY⟩ := end_metric_lowerW4 AH
  obtain ⟨CY, hCY0, hCY⟩ := jb_Yend_WW4 AH
  obtain ⟨CP, hCP0, hCP⟩ := jb_PhiS (1 / 64) (1 / 8) CY (by norm_num) hCY0
  set μ := min (1 / (2 + (1 / 64 : ℝ) ^ 2)) (m / 64) with hμ
  have hμpos : 0 < μ := lt_min (by positivity) (by positivity)
  refine ⟨max (6 * CP + 1) μ⁻¹, lt_max_of_lt_left (by positivity), fun P n₀ north x₀ ψ₀ s h ↦ ?_⟩
  have hs := h.1
  have hc := end_c_boundW4 P AH north x₀ s h
  have hread : ∀ y ∈ ball (0 : E7) 1,
      s⁻¹ ^ 3 • chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (phiProdX P AH) y =
        PhiS (s * P.LT / (P.L2 * P.L3)) (1 / 8) (fun j q ↦ YendG P AH north x₀ ψ₀ s (AH.W j).val q) y :=
    fun y hy ↦ reading_phiProdX_endW4 P AH n₀ north x₀ ψ₀ s _ h hy
  have hJB := hCP (s * P.LT / (P.L2 * P.L3)) (1 / 8) _ hc (by norm_num)
    (fun j ↦ hCY P north x₀ ψ₀ s _ h j)
  have hJB' : JB 3 (ball (0 : E7) 1)
      (fun y ↦ s⁻¹ ^ 3 • chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (phiProdX P AH) y) CP :=
    hJB.congr isOpen_ball (fun y hy ↦ (hread y hy).symm)
  refine ⟨hJB'.1, ?_, ?_⟩
  · refine (ShellReduceAux7.holder_of_jets hCP0 hJB'.2).trans (ENNReal.ofReal_le_ofReal ?_)
    exact le_max_of_le_left (by push_cast; linarith)
  · intro y hy
    obtain ⟨hpos, hmet⟩ := end_refPhi_coreW4 P AH n₀ north x₀ ψ₀ s _ h hc hm (hmY P north x₀ ψ₀ s _ h) y hy
    refine ⟨hpos, fun v ↦ ?_⟩
    refine le_trans ?_ (hmet v)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← one_div]
    calc 1 / max (6 * CP + 1) μ⁻¹ ≤ 1 / μ⁻¹ := by
          apply one_div_le_one_div_of_le (inv_pos.2 hμpos) (le_max_right _ _)
      _ = μ := by rw [one_div, inv_inv]


end Phi1RR2

open Construction Existence Nil AHEndModel Models

end Approx

end EinsteinSmallDiameter
