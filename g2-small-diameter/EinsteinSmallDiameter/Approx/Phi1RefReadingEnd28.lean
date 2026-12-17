import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd27
import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd13

/-!
# Phi1RefReadingEnd28: `matching_refReading` (end charts; the matching shell lies in the end for `N ≥ N₀`)
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem matching_end_main (AH : AtiyahHitchinData) :
    ∃ A₀ R₀ : ℝ, 0 < A₀ ∧ 1 ≤ R₀ ∧ 3 * AH.R₁ ≤ R₀ ∧ ∀ (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ)
      (WT : Fin 3 → TauCeti.RoughForm 𝓘₄ AH.Y ℝ 2), IsTNTriple AH WT →
      P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → GHPt P AH north x₀ s (2 * Scales.rc P) → R₀ ≤ ‖x₀‖ →
      Scales.rc P / 2 ≤ P.gs * ‖x₀‖ →
      RefReading (phiProdX P AH) (phiProdX P AH - phiProdTNX P AH WT) (endChartU P AH n₀ north x₀ ψ₀ s) s A₀
        (|Scales.τ₀ P| * Scales.rc P * Scales.ε P) 3 := by
  obtain ⟨A₀, hA, hφ⟩ := phiProdX_end_main AH
  obtain ⟨Cg, hC0, hCg⟩ := ghF_iteratedFDeriv_le
  obtain ⟨B, hB0, hB⟩ := Ejcd_exp AH
  obtain ⟨KD, hKD0, hKD⟩ := jb_PhiD (1 / 64) (1 / 8) (by norm_num)
  obtain ⟨K, hK0, hK⟩ := jb_Ydiff_of_Q AH
  set BM : ℝ := ‖ContinuousLinearMap.mul ℝ ℝ‖ with hBM
  have hBM0 : 0 ≤ BM := by rw [hBM]; exact ContinuousLinearMap.opNorm_nonneg _
  have hpi := Real.pi_pos
  set T0 : ℝ := 6 * KD * K * (1024 * BM ^ 2) with hT0
  have hT00 : 0 ≤ T0 := by positivity
  set η : ℝ := (Real.pi / 20) / (256 * (T0 + 1)) with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨Rerr, hRerr1, hRerr⟩ := error_small Cg B AH.c LLconst η hC0 hB0 AH.c_pos LLconst_nonneg hηpos
  have hR := AH.two_lt_R₁
  refine ⟨A₀, max Rerr (3 * AH.R₁), hA, le_max_of_le_left hRerr1, le_max_right _ _,
    fun P n₀ north x₀ ψ₀ s WT hWT hgs h hr hlow ↦ ?_⟩
  rw [refReading_iff]
  refine ⟨hφ P n₀ north x₀ ψ₀ s h, ?_⟩
  have hs := h.1
  have hr1 : 1 ≤ ‖x₀‖ := (le_max_of_le_left hRerr1).trans hr
  have hr0 : 0 < ‖x₀‖ := by linarith
  have h3 : 3 * AH.R₁ ≤ ‖x₀‖ := (le_max_right _ _).trans hr
  have hκ := ghκ_pos P hs
  have hκr := ghκ_le P AH north x₀ s _ h
  have hc := end_c_bound P AH north x₀ s h
  have hCg' := hCg P AH north x₀ ψ₀ s _ h
  have hErr := hRerr ‖x₀‖ (ghκ P s) ((le_max_left _ _).trans hr) hκ hκr
  set D : ℝ := 1024 * BM ^ 2 * (η / ‖x₀‖ ^ 2) with hD
  have hD0 : 0 ≤ D := by positivity
  have hQ : ∀ (j : Fin 3) (a b : Fin 4), JB 3 (ball (0 : E4) 1) (Qab P AH north x₀ ψ₀ s j a b) D := fun j a b ↦ by
    have := jb_Qab_explicit AH hC0 hB0 hB P north x₀ ψ₀ s _ h hCg' j a b
    refine this.mono le_rfl ?_
    rw [hD]
    exact mul_le_mul_of_nonneg_left hErr (by positivity)
  have hY := hK WT hWT P north x₀ ψ₀ s _ h h3 hD0 hQ
  obtain ⟨hdc, hdb⟩ := (hKD (s * P.LT / (P.L2 * P.L3)) (1 / 8) (K * D) _ (by positivity) hc (by norm_num)
    (fun j ↦ hY j)).1, (hKD (s * P.LT / (P.L2 * P.L3)) (1 / 8) (K * D) _ (by positivity) hc (by norm_num)
    (fun j ↦ hY j)).2
  have hJB := hKD (s * P.LT / (P.L2 * P.L3)) (1 / 8) (K * D) _ (by positivity) hc (by norm_num) (fun j ↦ hY j)
  have hJB' : JB 3 (ball (0 : E7) 1)
      (fun y ↦ s⁻¹ ^ 3 • chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (phiProdX P AH - phiProdTNX P AH WT) y)
      (KD * (K * D)) :=
    hJB.congr isOpen_ball (fun y hy ↦ (reading_matching_end P AH n₀ north x₀ ψ₀ s _ h WT hy).symm)
  refine ⟨hJB'.1, ?_⟩
  refine (ShellReduceAux7.holder_of_jets (by positivity) hJB'.2).trans (ENNReal.ofReal_le_ofReal ?_)
  -- the target value
  have hmt := mt_nonneg' P
  have hLT := P.LT_pos
  have hgs0 := P.gs_pos
  have he : |Scales.τ₀ P| * Scales.rc P * Scales.ε P = Real.pi / 20 * Scales.ε P ^ 2 := by
    have h1 : |Scales.τ₀ P| = 2 * Scales.mt P := by
      unfold Scales.τ₀
      rw [abs_of_nonpos (by linarith)]; ring
    rw [h1]
    unfold Scales.rc Scales.ε
    have h2 : Scales.mt P * P.LT ^ 2 = Real.pi * P.gs / 5 := by
      rw [hgs]; field_simp
    field_simp
    nlinarith [h2]
  have hε : 1 / (16 * ‖x₀‖) ≤ Scales.ε P := by
    unfold Scales.ε
    have : Scales.rc P = P.LT / 8 := rfl
    rw [this] at hlow
    rw [div_le_div_iff₀ (by positivity) hLT]
    nlinarith
  have hε2 : 1 / (256 * ‖x₀‖ ^ 2) ≤ Scales.ε P ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hε 2
    calc 1 / (256 * ‖x₀‖ ^ 2) = (1 / (16 * ‖x₀‖)) ^ 2 := by field_simp; norm_num
      _ ≤ _ := this
  rw [he]
  have hbig : (3 + 3 : ℝ) * (KD * (K * D)) ≤ Real.pi / 20 * (1 / (256 * ‖x₀‖ ^ 2)) := by
    have : (3 + 3 : ℝ) * (KD * (K * D)) = (T0 * η) / ‖x₀‖ ^ 2 := by
      rw [hD, hT0]; field_simp; ring
    rw [this, div_le_iff₀ (by positivity)]
    have hTe : T0 * η ≤ Real.pi / 20 / 256 := by
      rw [hη]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_nonneg hT00 hpi.le]
    calc T0 * η ≤ Real.pi / 20 / 256 := hTe
      _ = Real.pi / 20 * (1 / (256 * ‖x₀‖ ^ 2)) * ‖x₀‖ ^ 2 := by field_simp
  push_cast
  calc (3 + 3 : ℝ) * (KD * (K * D)) ≤ Real.pi / 20 * (1 / (256 * ‖x₀‖ ^ 2)) := hbig
    _ ≤ Real.pi / 20 * Scales.ε P ^ 2 := by gcongr

end Phi1RR2
end Approx
end EinsteinSmallDiameter
