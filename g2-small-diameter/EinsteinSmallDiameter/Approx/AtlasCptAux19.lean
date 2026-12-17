import EinsteinSmallDiameter.Approx.AtlasCptAux18

/-!
# Core compact pieces: the raw unit chart `y ↦ coreCptRaw q (2c₀ y)` and its `RefPhi`
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric Bundle Set

namespace EinsteinSmallDiameter
namespace Approx
namespace AtlasCpt19

open Construction Existence AHEndModel Models ShellReduceAux Phi1RR2 CoreFrame AtlasCpt15 AtlasCpt16 AtlasCpt17 AtlasCpt18

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem v37_smul (c : ℝ) (y : E7) : v37 (c • y) = c • v37 y := by
  refine e4_ext fun j => ?_
  rw [prc_E4_smul]
  fin_cases j <;> simp [v37]

theorem v03_smul (c : ℝ) (y : E7) (j : Fin 3) : (v03 (c • y)).ofLp j = c * (v03 y).ofLp j := by
  fin_cases j <;> simp [v03]

/-- The raw chart at the dilated vector is the standard chart composed with the permutation. -/
theorem coreCptRaw_eq_gChart (I : ConstructionInput) (B : CoreCptPiece I) (q : E8) (c₀ : ℝ) (y : E7) :
    coreCptRaw I B q ((2 * c₀) • y) =
      gChart I.P I.AH (B.nc + sqBall B.δn (q03 q)) (cptChartY I B) (sqBall B.δz (q37 q))
        (2 * c₀ * sqIcc B.s₁ B.s₂ (q 7) / I.P.gs) (2 * c₀ * sqIcc B.s₁ B.s₂ (q 7)) (Pm y) := by
  have hg := I.P.gs_pos.ne'
  have hLT := I.P.LT_pos.ne'
  have hL2 := I.P.L2_pos.ne'
  have hL3 := I.P.L3_pos.ne'
  set s := sqIcc B.s₁ B.s₂ (q 7) with hs
  set n₀ := B.nc + sqBall B.δn (q03 q) with hn₀
  unfold coreCptRaw gChart rawChart affF
  refine Prod.ext ?_ ?_
  · have hN : nScale I.P s (v03 ((2 * c₀) • y)) = lamScale I.P (2 * c₀ * s) (tProj (Pm y)) := by
      rw [tProj_Pm]
      ext j
      fin_cases j
      · simp only [nScale, lamScale, v03_smul]
        show s * ((2 * c₀) * (v03 y).ofLp 0) / I.P.LT = 2 * c₀ * s / I.P.LT * (v03 y).ofLp 0
        field_simp
      · simp only [nScale, lamScale, v03_smul]
        show s * ((2 * c₀) * (v03 y).ofLp 1) / I.P.L2 = 2 * c₀ * s / I.P.L2 * (v03 y).ofLp 1
        field_simp
      · simp only [nScale, lamScale, v03_smul]
        show s * ((2 * c₀) * (v03 y).ofLp 2) / I.P.L3 = 2 * c₀ * s / I.P.L3 * (v03 y).ofLp 2
        field_simp
    show nMul n₀ (nScale I.P s (v03 ((2 * c₀) • y))) = n₀ + chartT I.P n₀ (2 * c₀ * s) (Pm y)
    rw [hN]
    exact nMul_eq_add n₀ _
  · show cptChartY I B (sqBall B.δz (q37 q) + (s / I.P.gs) • v37 ((2 * c₀) • y)) =
      cptChartY I B (sqBall B.δz (q37 q) + (2 * c₀ * s / I.P.gs) • wProj (Pm y))
    rw [wProj_Pm, v37_smul, smul_smul]
    congr 3
    field_simp

/-- The standard unit chart is differentiable at the points `Pm y`, `y` in the unit ball. -/
theorem acpt_gChart_mdiff {Is : ℕ → ConstructionInput} {c₀ Cy : ℝ} {N : ℕ} {B : CoreCptPiece (Is N)}
    (hB : CoreCptPieceOK (Is N) c₀ Cy B) {q : E8} (hq : q ∈ coreCptKp (Is N) c₀ B) :
    ∀ y ∈ ball (0 : E7) 1, MDifferentiableAt 𝓘₇ 𝓘₇
      (gChart (Is N).P (Is N).AH (B.nc + sqBall B.δn (q03 q)) (cptChartY (Is N) B) (sqBall B.δz (q37 q))
        (2 * c₀ * sqIcc B.s₁ B.s₂ (q 7) / (Is N).P.gs) (2 * c₀ * sqIcc B.s₁ B.s₂ (q 7))) (Pm y) := by
  have hsq : sqIcc B.s₁ B.s₂ (q 7) = q 7 := acpt_sqIcc_eq hB.2.2.1 hq.2.2.1
  have hσ : sqBall B.δz (q37 q) = q37 q := acpt_sqBall_eq hB.1.2.2.1 hq.2.1
  intro y hy
  have hPy : Pm y ∈ ball (0 : E7) 1 := by simpa using hy
  obtain ⟨-, hzmem⟩ := acpt_piece_zmem (Is N) hB.1 hq hB.2.2.1
  have hzm := hB.1.2.2.2.2.2.2 _ (mem_closedBall_zero_iff.2 (hzmem _ hPy))
  have hg : ContMDiffAt 𝓘₄ 𝓘₄ ∞ (cptChartY (Is N) B)
      (sqBall B.δz (q37 q) + (2 * c₀ * sqIcc B.s₁ B.s₂ (q 7) / (Is N).P.gs) • wProj (Pm y)) := by
    rw [hσ, hsq]
    exact acpt_chart_smoothAt _ B hzm.1
  have hf := affF_contMDiffAt (cptChartY (Is N) B) (sqBall B.δz (q37 q))
    ((2 * c₀ * sqIcc B.s₁ B.s₂ (q 7) / (Is N).P.gs) • ContinuousLinearMap.id ℝ E4) (wProj (Pm y)) (by simpa using hg)
  exact (rawChart_contMDiffAt _ _ _ _ (Pm y) hf).mdifferentiableAt (by simp)

/-- The raw unit chart is differentiable on the unit ball. -/
theorem acpt_unit_mdiff {Is : ℕ → ConstructionInput} {c₀ Cy : ℝ} {N : ℕ} {B : CoreCptPiece (Is N)}
    (hB : CoreCptPieceOK (Is N) c₀ Cy B) {q : E8} (hq : q ∈ coreCptKp (Is N) c₀ B) :
    ∀ y ∈ ball (0 : E7) 1, MDifferentiableAt 𝓘₇ 𝓘₇ (fun y => coreCptRaw (Is N) B q ((2 * c₀) • y)) y := by
  intro y hy
  have hPd : MDifferentiableAt 𝓘₇ 𝓘₇ (fun p : E7 => (Pm : E7 →L[ℝ] E7) p) y :=
    (Pm : E7 →L[ℝ] E7).differentiableAt.mdifferentiableAt
  have h := (acpt_gChart_mdiff hB hq y hy).comp y hPd
  have e : (fun y => coreCptRaw (Is N) B q ((2 * c₀) • y)) =
      (gChart (Is N).P (Is N).AH (B.nc + sqBall B.δn (q03 q)) (cptChartY (Is N) B) (sqBall B.δz (q37 q))
        (2 * c₀ * sqIcc B.s₁ B.s₂ (q 7) / (Is N).P.gs) (2 * c₀ * sqIcc B.s₁ B.s₂ (q 7))) ∘ (fun p : E7 => (Pm : E7 →L[ℝ] E7) p) :=
    funext fun y => coreCptRaw_eq_gChart _ B q c₀ y
  rw [e]
  exact h

/-- **`RefPhi` of `φ_prod` in the raw unit chart `y ↦ coreCptRaw q ((2c₀) y)`** -/
theorem acpt_unit_refPhi {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hc₀' : c₀ ≤ 1 / 8) (Cy : ℝ) :
    ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ (N : ℕ) (B : CoreCptPiece (Is N)), CoreCptPieceOK (Is N) c₀ Cy B →
      ∀ q ∈ coreCptKp (Is N) c₀ B,
        RefPhi (phiProdX (Is N).P (Is N).AH) (fun y => coreCptRaw (Is N) B q ((2 * c₀) • y)) (2 * c₀ * q 7) A₁ := by
  obtain ⟨A₀, hA₀, h⟩ := acpt_piece_refPhi' hI c₀ hc₀ hc₀' Cy
  refine ⟨36 * A₀, by positivity, fun N B hB q hq => ?_⟩
  have h1 := h N B hB q hq
  have hsq : sqIcc B.s₁ B.s₂ (q 7) = q 7 := acpt_sqIcc_eq hB.2.2.1 hq.2.2.1
  have hΨ := acpt_gChart_mdiff hB hq
  have h2 := acpt_refPhi_isometry' _ _ Pm _ A₀ hA₀ hΨ h1
  have e : (gChart (Is N).P (Is N).AH (B.nc + sqBall B.δn (q03 q)) (cptChartY (Is N) B) (sqBall B.δz (q37 q))
        (2 * c₀ * sqIcc B.s₁ B.s₂ (q 7) / (Is N).P.gs) (2 * c₀ * sqIcc B.s₁ B.s₂ (q 7))) ∘ Pm =
      fun y => coreCptRaw (Is N) B q ((2 * c₀) • y) := funext fun y => (coreCptRaw_eq_gChart _ B q c₀ y).symm
  rw [e, hsq] at h2
  exact h2

end AtlasCpt19
end Approx
end EinsteinSmallDiameter
