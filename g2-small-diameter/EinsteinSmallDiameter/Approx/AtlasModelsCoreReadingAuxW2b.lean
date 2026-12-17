import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAuxW2a
import EinsteinSmallDiameter.Existence.BlowupReadingsAuxC6

/-!
# AtlasModelsCoreReadingAuxW2b: jets of the group-law term

`zTerm_props`: `p ↦ zTerm AH (chartY y) j p` is `C^∞` on `E7` and its jets of order `≤ 3` on `B(0,1)` are bounded by a constant
depending on `Cy` only (`GoodChartY`, via `jb_ycg_W`). `lawTerm_holder`: the group-law term
`p ↦ −κ²(c p² + e) dt³ ∧ Ŵ₀(p)` is `C^∞` and has `C^{1,α}(B(0,1/2))` norm `≤ 4 · 8 · B_k B_X`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CoreReadingW2

open Construction Existence Nil Models Construction.AHEndModel Phi1RR2 CoreReadingA2 AtlasCpt15 ShellReduceAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem zTerm_eq_ycg (AH : AtiyahHitchinData) (g : E4 → AH.Y) (j : Fin 3) :
    zTerm AH g j = fun p ↦ ycg AH g 0 1 (AH.W j).val p := by
  funext p
  unfold zTerm ycg
  have h0 : (0 : E4) + (1 : ℝ) • wProj p = wProj p := by simp
  rw [h0, acptPb_eq]
  rfl

/-- Closed-ball extension of a jet bound on the open unit ball for a globally smooth function. -/
theorem jet_closedBall_of_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E4 → F}
    (hf : ContDiff ℝ ∞ f) {C : ℝ} (j : ℕ)
    (h : ∀ w ∈ ball (0 : E4) 1, ‖iteratedFDeriv ℝ j f w‖ ≤ C) :
    ∀ w ∈ closedBall (0 : E4) 1, ‖iteratedFDeriv ℝ j f w‖ ≤ C := by
  have hc : Continuous (fun w ↦ ‖iteratedFDeriv ℝ j f w‖) :=
    (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  have hcl : IsClosed {w : E4 | ‖iteratedFDeriv ℝ j f w‖ ≤ C} := isClosed_le hc continuous_const
  have hsub : ball (0 : E4) 1 ⊆ {w : E4 | ‖iteratedFDeriv ℝ j f w‖ ≤ C} := h
  have := closure_minimal hsub hcl
  rw [closure_ball (0 : E4) one_ne_zero] at this
  exact this

theorem zTerm_props (Cy : ℝ) :
    ∃ CY : ℝ, 0 ≤ CY ∧ ∀ (AH : AtiyahHitchinData) (chartY : AH.Y → E4 → AH.Y), GoodChartY AH Cy chartY →
      ∀ (y : AH.Y) (j : Fin 3), ContDiff ℝ ∞ (zTerm AH (chartY y) j) ∧
        JB 3 (ball (0 : E7) 1) (zTerm AH (chartY y) j) CY := by
  obtain ⟨CY, hCY0, hCY⟩ := jb_ycg_W (max Cy 0) 1 (le_max_right _ _) zero_le_one
  refine ⟨CY, hCY0, fun AH chartY hc y j ↦ ?_⟩
  have hsm : ContMDiffOn 𝓘₄ 𝓘₄ ∞ (chartY y) Set.univ := (hc.1 y).contMDiffOn
  have hpb : ContDiffOn ℝ ∞ (acptPb AH (chartY y) (AH.W j).val) Set.univ :=
    acpt_pullback_contDiffOn AH (chartY y) isOpen_univ hsm (AH.W j).isSmoothForm
  have hpb' : ContDiff ℝ ∞ (acptPb AH (chartY y) (AH.W j).val) := contDiffOn_univ.1 hpb
  have hz : ContDiff ℝ ∞ (zTerm AH (chartY y) j) := by
    rw [zTerm_eq_ycg]
    unfold ycg
    simp only [zero_add, one_smul]
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (wProj : E7 →L[ℝ] E4)).contDiff.comp
      (hpb'.comp wProj.contDiff)
  refine ⟨hz, ?_⟩
  have hC : ∀ i : Fin 3, ∀ z ∈ closedBall (0 : E4) 1, ∀ j' ≤ 3,
      ‖iteratedFDeriv ℝ j' (cptWReadG AH (chartY y) i) z‖ ≤ max Cy 0 := by
    intro i z hz j' hj'
    have hcd : ContDiff ℝ ∞ (cptWReadG AH (chartY y) i) :=
      contDiffOn_univ.1 (acpt_wread_contDiffOn AH (chartY y) isOpen_univ hsm i)
    refine jet_closedBall_of_ball hcd j' (fun w hw ↦ ?_) z hz
    exact (hc.2.2.2.2.2.2.1 y i j' hj' w hw).trans (le_max_left _ _)
  have h := hCY AH (chartY y) 0 1 1 Set.univ isOpen_univ hsm (Set.subset_univ _) one_pos le_rfl
    (by simp) (fun i z hz j' hj' ↦ hC i z hz j' hj') j
  rw [zTerm_eq_ycg]
  exact h

theorem norm_coord_le (i : Fin 7) : ‖(E7.coord i : E7 →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
  rw [one_mul, Real.norm_eq_abs]
  have h1 : E7.coord i p ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [E7.norm_sq_eq]
    calc E7.coord i p ^ 2 = E7.coord i p * E7.coord i p := sq _
      _ ≤ _ := Finset.single_le_sum (f := fun j ↦ E7.coord j p * E7.coord j p) (fun j _ ↦ mul_self_nonneg _)
        (Finset.mem_univ i)
  exact abs_le_of_sq_le_sq' h1 (norm_nonneg _) |>.2 |> fun h ↦ (abs_le.2 ⟨(abs_le_of_sq_le_sq' h1 (norm_nonneg _)).1, h⟩)

/-- The jets of the group-law term `p ↦ (−(c' p² + c' t))  dt³ ∧ Ŵ₀(p)` on the unit ball. -/
theorem lawTerm_jb (Cy : ℝ) :
    ∃ BX : ℝ, 0 ≤ BX ∧ ∀ (AH : AtiyahHitchinData) (chartY : AH.Y → E4 → AH.Y), GoodChartY AH Cy chartY →
      ∀ (y : AH.Y) (c' t Bk : ℝ), c' * (1 + |t|) ≤ Bk → 0 ≤ c' →
        ContDiff ℝ ∞ (fun p : E7 ↦ (-(c' * E7.coord 2 p + c' * t)) •
          ContinuousAlternatingMap.wedge (tfm 3) (zTerm AH (chartY y) 0 p)) ∧
        JB 3 (ball (0 : E7) 1) (fun p : E7 ↦ (-(c' * E7.coord 2 p + c' * t)) •
          ContinuousAlternatingMap.wedge (tfm 3) (zTerm AH (chartY y) 0 p)) (8 * Bk * BX) := by
  obtain ⟨CY, hCY0, hCY⟩ := zTerm_props Cy
  set W3 : Alt 2 →L[ℝ] Alt 3 := wedgeL 2 (tfm 3) with hW3
  refine ⟨‖W3‖ * CY, by positivity, fun AH chartY hc y c' t Bk hBk hc' ↦ ?_⟩
  obtain ⟨hz, hzB⟩ := hCY AH chartY hc y 0
  have hX : JB 3 (ball (0 : E7) 1) (fun p ↦ W3 (zTerm AH (chartY y) 0 p)) (‖W3‖ * CY) := hzB.clm isOpen_ball W3
  have hk : JB 3 (ball (0 : E7) 1) (fun p : E7 ↦ -(c' * E7.coord 2 p + c' * t)) Bk := by
    have h1 := (jb_clm_ball_gen (E7.coord 2 : E7 →L[ℝ] ℝ)).smul_const isOpen_ball (-c')
    have h2 := h1.add isOpen_ball (JB.const (n := 3) (ball (0 : E7) 1) (-(c' * t)))
    refine (h2.mono le_rfl ?_).congr isOpen_ball (fun p _ ↦ ?_)
    · calc |(-c')| * ‖(E7.coord 2 : E7 →L[ℝ] ℝ)‖ + ‖-(c' * t)‖ ≤ c' * 1 + c' * |t| := by
            rw [abs_neg, abs_of_nonneg hc', norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc']
            gcongr
            exact norm_coord_le 2
        _ ≤ Bk := by linarith
    · simp only [smul_eq_mul]
      ring
  have hBk0 : 0 ≤ Bk := (mul_nonneg hc' (by positivity)).trans hBk
  have hBX0 : 0 ≤ ‖W3‖ * CY := by positivity
  have hprod := JB.bilin (n := 3) isOpen_ball hBk0 hBX0
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Alt 3 →L[ℝ] Alt 3) hk hX
  have hls : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Alt 3 →L[ℝ] Alt 3)‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le
  have hcd : ContDiff ℝ ∞ (fun p : E7 ↦ (-(c' * E7.coord 2 p + c' * t)) •
      ContinuousAlternatingMap.wedge (tfm 3) (zTerm AH (chartY y) 0 p)) := by
    have hk' : ContDiff ℝ ∞ (fun p : E7 ↦ -(c' * E7.coord 2 p + c' * t)) :=
      ((contDiff_const.mul (E7.coord 2).contDiff).add contDiff_const).neg
    exact hk'.smul (W3.contDiff.comp hz)
  refine ⟨hcd, ?_⟩
  refine (hprod.mono le_rfl ?_)
  calc ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Alt 3 →L[ℝ] Alt 3)‖ * 2 ^ 3 * Bk * (‖W3‖ * CY)
      ≤ 1 * 2 ^ 3 * Bk * (‖W3‖ * CY) := by gcongr
    _ = 8 * Bk * (‖W3‖ * CY) := by norm_num

theorem lawTerm_holder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E7 → F} (hg : ContDiff ℝ ∞ g) {B : ℝ}
    (hB : JB 3 (ball (0 : E7) 1) g B) :
    holderENormOn 1 α₀ (ball 0 (1 / 2)) g ≤ ENNReal.ofReal (4 * B) := by
  have hsub : ball (0 : E7) (1 / 2) ⊆ ball (0 : E7) 1 := ball_subset_ball (by norm_num)
  have h := CoreReadingA1.coRA_holder_of_C2 (α := α₀) (by simp [α₀]) (g := g) (hg.of_le (WithTop.coe_le_coe.2 (by exact_mod_cast le_top) : ((2 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
    (b₀ := B) (b₁ := B) (b₂ := B)
    (fun p hp ↦ by simpa using hB.2 0 (by norm_num) p (hsub hp))
    (fun p hp ↦ hB.2 1 (by norm_num) p (hsub hp)) (fun p hp ↦ hB.2 2 (by norm_num) p (hsub hp))
  refine h.trans (ENNReal.ofReal_le_ofReal (by linarith))

end CoreReadingW2
end Approx
end EinsteinSmallDiameter
