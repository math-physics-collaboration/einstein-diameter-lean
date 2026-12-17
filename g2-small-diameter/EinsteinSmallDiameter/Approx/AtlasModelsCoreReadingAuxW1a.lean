import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux2

/-!
# AtlasModelsCoreReadingAuxW1a: helpers for `coRA_hat_props`

Dilation of the `Y`-chart: `mfderiv` and the pull-back coefficients of `W` of `w ↦ gy (a w)` at `a⁻¹ w`, positivity of `Cy`,
the jet bound of the readings of `W` on the closed unit ball (continuity), and the `GoodChartY` projections (ONE place to
fix if `GoodChartY` gets a new last conjunct).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CoreReadingW1

open Construction Existence Nil Models Construction.AHEndModel AtlasCpt15 CoreReadingA2

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- Projections of `GoodChartY` (fields 1, 2, 4, 5, 7). -/
theorem w1_good_proj {AH : AtiyahHitchinData} {Cy : ℝ} {chartY : AH.Y → E4 → AH.Y} (hc : GoodChartY AH Cy chartY) :
    (∀ y, ContMDiff 𝓘₄ 𝓘₄ ∞ (chartY y)) ∧ (∀ y, chartY y 0 = y) ∧
    (∀ y, (mfderiv 𝓘₄ 𝓘₄ (chartY y) 0).IsInvertible) ∧
    (∀ y, ∀ w ∈ ball (0 : E4) 1, ∀ u : E4,
      Cy⁻¹ * ‖u‖ ^ 2 ≤ ‖mfderiv 𝓘₄ 𝓘₄ (chartY y) w u‖ ^ 2 ∧ ‖mfderiv 𝓘₄ 𝓘₄ (chartY y) w u‖ ^ 2 ≤ Cy * ‖u‖ ^ 2) ∧
    (∀ y w, |AH.r (chartY y w) - AH.r y| ≤ 1) ∧
    (∀ y (i : Fin 3), ∀ j ≤ 3, ∀ w ∈ ball (0 : E4) 1, ‖iteratedFDeriv ℝ j (chartWRead AH chartY i y) w‖ ≤ Cy) :=
  ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.2.1⟩

theorem w1_Cy_pos {AH : AtiyahHitchinData} {Cy : ℝ} {chartY : AH.Y → E4 → AH.Y} (hc : GoodChartY AH Cy chartY)
    (y : AH.Y) : 0 < Cy := by
  obtain ⟨-, -, hinv, hm, -⟩ := w1_good_proj hc
  obtain ⟨M, hM⟩ := hinv y
  have h0 : (0 : E4) ∈ ball (0 : E4) 1 := mem_ball_self one_pos
  haveI : Nontrivial E4 := inferInstanceAs (Nontrivial (EuclideanSpace ℝ (Fin 4)))
  obtain ⟨u, hu⟩ := exists_ne (0 : E4)
  have hne : mfderiv 𝓘₄ 𝓘₄ (chartY y) 0 u ≠ 0 := by
    rw [← hM]
    intro h
    exact hu (M.injective (h.trans (map_zero M).symm))
  have h1 := (hm y 0 h0 u).2
  have h2 : 0 < ‖mfderiv 𝓘₄ 𝓘₄ (chartY y) 0 u‖ ^ 2 := by positivity
  have h3 : 0 < ‖u‖ ^ 2 := by positivity
  by_contra hneg
  rw [not_lt] at hneg
  nlinarith

/-- Derivative of the dilated chart. -/
theorem w1_mfderiv_dil {AH : AtiyahHitchinData} (g : E4 → AH.Y) (hg : ContMDiff 𝓘₄ 𝓘₄ ∞ g) (a : ℝ) (z : E4) :
    mfderiv 𝓘₄ 𝓘₄ (fun w : E4 => g (a • w)) z =
      (mfderiv 𝓘₄ 𝓘₄ g (a • z)).comp (a • ContinuousLinearMap.id ℝ E4) := by
  have hd : MDifferentiableAt 𝓘₄ 𝓘₄ (fun p : E4 => a • p) z :=
    (differentiableAt_id.const_smul a).mdifferentiableAt
  have hgd : MDifferentiableAt 𝓘₄ 𝓘₄ g (a • z) := (hg.mdifferentiable (by simp)) _
  have hc := mfderiv_comp (I := 𝓘₄) (I' := 𝓘₄) (I'' := 𝓘₄) z hgd hd
  have hl : mfderiv 𝓘₄ 𝓘₄ (fun p : E4 => a • p) z = a • ContinuousLinearMap.id ℝ E4 := by
    rw [mfderiv_eq_fderiv]; exact ((hasFDerivAt_id z).const_smul a).fderiv
  have e : (fun w : E4 => g (a • w)) = g ∘ (fun p : E4 => a • p) := rfl
  rw [e, hc, hl]
  rfl

theorem w1_ycg_dil (AH : AtiyahHitchinData) (g : E4 → AH.Y) (hg : ContMDiff 𝓘₄ 𝓘₄ ∞ g) {a : ℝ} (ha : a ≠ 0)
    (i : Fin 3) (p : E7) :
    ycg AH (fun w : E4 => g (a • w)) 0 a⁻¹ (AH.W i).val p = a ^ 2 • ycg AH g 0 1 (AH.W i).val p := by
  have e1 : a • ((0 : E4) + a⁻¹ • wProj p) = wProj p := by
    rw [zero_add, smul_smul, mul_inv_cancel₀ ha, one_smul]
  have e2 : (0 : E4) + (1 : ℝ) • wProj p = wProj p := by rw [zero_add, one_smul]
  unfold ycg
  rw [acptPb_eq, acptPb_eq, w1_mfderiv_dil g hg a, e1, e2]
  ext v
  have := ((AH.W i).val (g (wProj p))).toContinuousMultilinearMap.map_smul_univ (fun _ => a)
    (fun j => (mfderiv 𝓘₄ 𝓘₄ g (wProj p)) (wProj (v j)))
  simp only [Fin.prod_const, smul_eq_mul] at this
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  refine Eq.trans ?_ this
  change ((AH.W i).val (g (wProj p))).toContinuousMultilinearMap
      (fun j => ((mfderiv 𝓘₄ 𝓘₄ g (wProj p)).comp (a • ContinuousLinearMap.id ℝ E4)) (wProj (v j))) = _
  congr 1
  funext j
  exact map_smul (mfderiv 𝓘₄ 𝓘₄ g (wProj p)) a (wProj (v j))

/-- The `C³` bound of the readings of `W` extends from the open to the closed unit ball. -/
theorem w1_wread_closed {AH : AtiyahHitchinData} {Cy : ℝ} {chartY : AH.Y → E4 → AH.Y} (hc : GoodChartY AH Cy chartY)
    (y : AH.Y) (i : Fin 3) : ∀ z ∈ closedBall (0 : E4) 1, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (cptWReadG AH (chartY y) i) z‖ ≤ Cy := by
  obtain ⟨hsm, -, -, -, -, hW⟩ := w1_good_proj hc
  intro z hz j hj
  have hcd : ContDiff ℝ ∞ (cptWReadG AH (chartY y) i) :=
    contDiffOn_univ.1 (acpt_wread_contDiffOn AH (chartY y) isOpen_univ (hsm y).contMDiffOn i)
  have hcl : IsClosed {z : E4 | ‖iteratedFDeriv ℝ j (cptWReadG AH (chartY y) i) z‖ ≤ Cy} :=
    isClosed_le ((hcd.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm) continuous_const
  have hsub : ball (0 : E4) 1 ⊆ {z : E4 | ‖iteratedFDeriv ℝ j (cptWReadG AH (chartY y) i) z‖ ≤ Cy} :=
    fun w hw => hW y i j hj w hw
  have := closure_minimal hsub hcl
  rw [closure_ball _ one_ne_zero] at this
  exact this hz

end CoreReadingW1
end Approx
end EinsteinSmallDiameter
