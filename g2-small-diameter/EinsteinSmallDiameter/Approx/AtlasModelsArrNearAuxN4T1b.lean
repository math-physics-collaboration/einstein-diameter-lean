import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN4T1a

/-!
# `arrN_GE`, term (a), part 2: the two regimes of `φ_prod − φ_prod^TN`

* `n4a_large`: for `|x₀| ≥ 3R₁` the reading of `endCorePull φ_prodX − endPhiTN` is `≤ C/|x₀|` (copy of
  `Phi1RR2.matching_end_main` without the shell target: `error_universal_r` and `exists_poly_exp` instead of `error_small`).
* `n4a_bdd`: for every `GHPt … (2r_c)` centre the reading is `≤ C` (`phiProdX_end_main`, and `read_phiTN` with jets of
  `PhiPhat`).
-/

open scoped ContDiff Manifold ENNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNearN4

open Construction Existence Nil AHEndModel Models EndDefs ShellReduceAux Phi1RR2 EGM9 X3e

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem n4a_mono {P : Params} {n₀ : E3} {north : Bool} {x₀ : E3} {ψ₀ s : ℝ} {k : ℕ} {fo : EndRough k} {j : ℕ}
    {e e' : ℝ} (h : EndReadU P n₀ north x₀ ψ₀ s fo j e) (he : e ≤ e') : EndReadU P n₀ north x₀ ψ₀ s fo j e' :=
  ⟨h.1, h.2.trans (ENNReal.ofReal_le_ofReal he)⟩

theorem n4a_ghReadW_sub (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) {k : ℕ} (a b : EndRough k)
    (v : E7) :
    ghReadW P n₀ north x₀ ψ₀ s (fun w ↦ a w - b w) v =
      ghReadW P n₀ north x₀ ψ₀ s a v - ghReadW P n₀ north x₀ ψ₀ s b v := by
  have hc : ∀ (x y : EndForm k) (L : E7 →L[ℝ] W), (x - y).compContinuousLinearMap L =
      x.compContinuousLinearMap L - y.compContinuousLinearMap L := by
    intro x y L; ext u; simp
  simp only [ghReadW, hc, smul_sub]

theorem n4a_endCorePull_sub (AH : AtiyahHitchinData) {k : ℕ} (a b : TauCeti.RoughForm 𝓘₇ (E3 × AH.Y) ℝ k) (w : W) :
    endCorePull AH (a - b) w = endCorePull AH a w - endCorePull AH b w := by
  unfold endCorePull
  ext v
  rfl

theorem n4a_large (AH : AtiyahHitchinData) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (WT : Fin 3 → TauCeti.RoughForm 𝓘₄ AH.Y ℝ 2),
    IsTNTriple AH WT → ∀ (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ),
    GHPt P AH north x₀ s (2 * Scales.rc P) → 3 * AH.R₁ ≤ ‖x₀‖ →
    EndReadU P n₀ north x₀ ψ₀ s (k := 3)
      (fun w ↦ endCorePull AH (phiProdX P AH) w - endPhiTN P w.1 w.2) 3 (C / ‖x₀‖) := by
  obtain ⟨Cg, hC0, hCg⟩ := ghF_iteratedFDeriv_le
  obtain ⟨B, hB0, hB⟩ := Ejcd_exp AH
  obtain ⟨KD, hKD0, hKD⟩ := jb_PhiD (1 / 64) (1 / 8) (by norm_num)
  obtain ⟨K, hK0, hK⟩ := jb_Ydiff_of_Q AH
  obtain ⟨K1, hK10, hK1⟩ := error_universal_r Cg B AH.c LLconst hC0 hB0 LLconst_nonneg
  have hca : 0 < AH.c * (7 / 8) := by have := AH.c_pos; positivity
  obtain ⟨M, hM0, hM⟩ := exists_poly_exp (AH.c * (7 / 8)) hca 21
  set BM : ℝ := ‖ContinuousLinearMap.mul ℝ ℝ‖ with hBM
  have hBM0 : 0 ≤ BM := by rw [hBM]; exact ContinuousLinearMap.opNorm_nonneg _
  refine ⟨6 * (KD * (K * (1024 * BM ^ 2 * (K1 * M)))), by positivity,
    fun WT hWT P n₀ north x₀ ψ₀ s h h3 ↦ ?_⟩
  have hR := AH.two_lt_R₁
  have hs := h.1
  have hr1 : 1 ≤ ‖x₀‖ := by linarith
  have hr0 : 0 < ‖x₀‖ := by linarith
  have hκ := ghκ_pos P hs
  have hκr := ghκ_le P AH north x₀ s _ h
  have hc := end_c_bound P AH north x₀ s h
  have hCg' := hCg P AH north x₀ ψ₀ s _ h
  have hErr := hK1 ‖x₀‖ (ghκ P s) hr1 hκ hκr
  set D : ℝ := 1024 * BM ^ 2 * (K1 * M) / ‖x₀‖ with hD
  have hD0 : 0 ≤ D := by positivity
  have hpe : ‖x₀‖ ^ 20 * Real.exp (-AH.c * (7 / 8 * ‖x₀‖)) ≤ M / ‖x₀‖ := by
    have h21 := hM ‖x₀‖ hr0.le
    have e : Real.exp (-AH.c * (7 / 8 * ‖x₀‖)) = Real.exp (-(AH.c * (7 / 8)) * ‖x₀‖) := by congr 1; ring
    rw [e, le_div_iff₀ hr0]
    calc ‖x₀‖ ^ 20 * Real.exp (-(AH.c * (7 / 8)) * ‖x₀‖) * ‖x₀‖ =
        ‖x₀‖ ^ 21 * Real.exp (-(AH.c * (7 / 8)) * ‖x₀‖) := by ring
      _ ≤ M := h21
  have hQ : ∀ (j : Fin 3) (a b : Fin 4), JB 3 (ball (0 : E4) 1) (Qab P AH north x₀ ψ₀ s j a b) D := fun j a b ↦ by
    have := jb_Qab_explicit AH hC0 hB0 hB P north x₀ ψ₀ s _ h hCg' j a b
    refine this.mono le_rfl ?_
    rw [hD, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc _ ≤ K1 * (‖x₀‖ ^ 20 * Real.exp (-AH.c * (7 / 8 * ‖x₀‖))) := hErr
      _ ≤ K1 * (M / ‖x₀‖) := mul_le_mul_of_nonneg_left hpe hK10
      _ = K1 * M / ‖x₀‖ := by ring
  have hY := hK WT hWT P north x₀ ψ₀ s _ h h3 hD0 hQ
  have hJB := hKD (s * P.LT / (P.L2 * P.L3)) (1 / 8) (K * D) _ (by positivity) hc (by norm_num) (fun j ↦ hY j)
  refine endReadU_of_JB P n₀ north x₀ ψ₀ s _ _ (KD * (K * D)) _ (by positivity) (le_of_eq ?_) ?_ hJB
  · rw [hD]; field_simp
  intro v hv
  have hz : 2 * AH.R₁ < sqNorm (ghChartW P n₀ north x₀ ψ₀ s v).2 := by
    have := (gh_ball P AH north x₀ ψ₀ s _ h v hv).1
    show 2 * AH.R₁ < sqNorm (ghF P north x₀ ψ₀ s (wProj v))
    linarith
  have e1 : ghReadW P n₀ north x₀ ψ₀ s (fun w ↦ endCorePull AH (phiProdX P AH) w - endPhiTN P w.1 w.2) v =
      ghReadW P n₀ north x₀ ψ₀ s (fun w ↦ endCorePull AH (phiProdX P AH - phiProdTNX P AH WT) w) v := by
    simp only [ghReadW]
    rw [n4a_endCorePull_sub, n4a_prodTN_pull P AH WT hWT _ hz]
  rw [e1, bridge_amb P AH n₀ north x₀ ψ₀ s _ h _ hv]
  exact reading_matching_end P AH n₀ north x₀ ψ₀ s _ h WT hv

end ArrNearN4
end Approx
end EinsteinSmallDiameter
