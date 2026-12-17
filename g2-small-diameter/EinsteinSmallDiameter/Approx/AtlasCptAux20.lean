import EinsteinSmallDiameter.Approx.AtlasCptAux17
import EinsteinSmallDiameter.Approx.AtlasCptAux4
import EinsteinSmallDiameter.Approx.AtlasCptAux14

/-!
# Core compact pieces: smoothness of the `CoreCover`-valued chart for a general squash radius

`acpt_Phi_smooth`: for `0 < r ≤ 2c₀`, the map `v ↦ toCoreCover (coreCptRaw q (sqBall r v))` is smooth (the proof of
`AtlasCptAux1.coreCptPsi_smooth'`, for a fixed parameter `q` and a general squash radius; with `r = 2c₀` and the dilation
`y ↦ 2c₀ y` this is the globally smooth `CoreCover`-valued chart that `ApproxSolution.close3` needs for the unit chart).
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric Bundle Set

namespace EinsteinSmallDiameter
namespace Approx
namespace AtlasCpt20

open Construction Existence AHEndModel Models

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem acpt_z_mem_r (I : ConstructionInput) {c₀ Cy : ℝ} {B : CoreCptPiece I} (hB : CoreCptPieceOK0 I c₀ Cy B)
    (hs : B.s₁ < B.s₂) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 2 * c₀) (q : E8) (v : E7) :
    ‖sqBall B.δz (q37 q) + (sqIcc B.s₁ B.s₂ (q 7) / I.P.gs) • v37 (sqBall r v)‖ ≤
      2 * B.δz + 4 * c₀ * B.s₂ / I.P.gs := by
  obtain ⟨hc, hδn, hδz, hs1, hs12, hs2, -⟩ := hB
  have hg := I.P.gs_pos
  obtain ⟨hl, hu⟩ := acpt_sqIcc_bounds hs (q 7)
  set s := sqIcc B.s₁ B.s₂ (q 7)
  have hs0 : 0 < s := by linarith
  have h1 := acpt_sqBall_norm_le hδz (q37 q)
  have h2 := acpt_sqBall_norm_le hr0 v
  have h3 := acpt_norm_v37_le (sqBall r v)
  calc _ ≤ ‖sqBall B.δz (q37 q)‖ + ‖(s / I.P.gs) • v37 (sqBall r v)‖ := norm_add_le _ _
    _ ≤ 3 / 2 * B.δz + (s / I.P.gs) * (3 / 2 * r) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        gcongr
        exact h3.trans h2
    _ ≤ _ := by
        have : s / I.P.gs * (3 / 2 * r) ≤ 4 * c₀ * B.s₂ / I.P.gs + 1 / 2 * B.δz := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hg]
          have : s * (3 / 2 * r) ≤ 4 * c₀ * B.s₂ := by nlinarith
          have h5 : 4 * c₀ * B.s₂ / I.P.gs * I.P.gs = 4 * c₀ * B.s₂ := by field_simp
          nlinarith [mul_pos hδz hg]
        linarith

/-- The `E4`-argument of the raw chart. -/
noncomputable def zArg (I : ConstructionInput) (B : CoreCptPiece I) (q : E8) (r : ℝ) (v : E7) : E4 :=
  sqBall B.δz (q37 q) + (sqIcc B.s₁ B.s₂ (q 7) / I.P.gs) • v37 (sqBall r v)

/-- The `N`-argument of the raw chart. -/
noncomputable def nArg (I : ConstructionInput) (B : CoreCptPiece I) (q : E8) (r : ℝ) (v : E7) : E3 :=
  nMul (B.nc + sqBall B.δn (q03 q)) (nScale I.P (sqIcc B.s₁ B.s₂ (q 7)) (v03 (sqBall r v)))

theorem contDiff_zArg (I : ConstructionInput) (B : CoreCptPiece I) (q : E8) (r : ℝ) :
    ContDiff ℝ ∞ (zArg I B q r) := by
  unfold zArg
  exact contDiff_const.add (ContDiff.const_smul _ (acpt_contDiff_v37.comp (acpt_sqBall_contDiff r)))

theorem contDiff_nArg (I : ConstructionInput) (B : CoreCptPiece I) (q : E8) (r : ℝ) :
    ContDiff ℝ ∞ (nArg I B q r) := by
  unfold nArg
  exact acpt_contDiff_nMul contDiff_const
    (acpt_contDiff_nScale _ contDiff_const (acpt_contDiff_v03.comp (acpt_sqBall_contDiff r)))

/-- **Smoothness of the `CoreCover`-valued raw chart** for a squash radius `0 < r ≤ 2c₀`. -/
theorem acpt_Phi_smooth (I : ConstructionInput) {c₀ Cy : ℝ} {B : CoreCptPiece I} (hB : CoreCptPieceOK0 I c₀ Cy B)
    (hr1 : Scales.rc I.P ≤ I.P.r1) (hs : B.s₁ < B.s₂) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 2 * c₀) (q : E8) :
    ContMDiff 𝓘₇ 𝓘₇ ∞ (fun v : E7 ↦ toCoreCover I B.d (coreCptRaw I B q (sqBall r v))) := by
  have hok := hB
  obtain ⟨-, -, -, -, -, -, hz⟩ := hB
  have hmem : ∀ v : E7, B.zc + B.A (zArg I B q r v) ∈ (extChartAt 𝓘₄ B.yc).target ∧
      I.P.gs * I.AH.r (cptChartY I B (zArg I B q r v)) < Scales.rc I.P := fun v =>
    ⟨(hz _ (mem_closedBall_zero_iff.2 (acpt_z_mem_r I hok hs hr0 hr q v))).1,
      (hz _ (mem_closedBall_zero_iff.2 (acpt_z_mem_r I hok hs hr0 hr q v))).2.1⟩
  have hκ : ContMDiff 𝓘₇ 𝓘₄ ∞ (fun v => cptChartY I B (zArg I B q r v)) := by
    have hg : ContMDiff 𝓘₇ 𝓘₄ ∞ (fun v => B.zc + B.A (zArg I B q r v)) :=
      (contDiff_const.add (B.A.contDiff.comp (contDiff_zArg I B q r))).contMDiff
    exact (contMDiffOn_extChartAt_symm B.yc).comp_contMDiff hg (fun p => (hmem p).1)
  have hy : ContMDiff 𝓘₇ 𝓘₇ ∞
      (fun v => (nArg I B q r v, cptChartY I B (zArg I B q r v)) : E7 → E3 × I.AH.Y) := by
    intro x
    rw [core_contMDiffAt_iff']
    exact (contDiff_nArg I B q r).contMDiff.contMDiffAt.prodMk (hκ x)
  have hin : ∀ v : E7, (nArg I B q r v, cptChartY I B (zArg I B q r v)) ∈ coreCoverOpens I.P I.AH :=
    fun v => lt_of_lt_of_le (hmem v).2 hr1
  let f : E7 → CoreCover I.P I.AH := fun v => ⟨_, hin v⟩
  have hf : ContMDiff 𝓘₇ 𝓘₇ ∞ f :=
    (ContMDiff.subtypeVal_comp_iff (coreCoverOpens I.P I.AH) f).1 hy
  have : (fun v : E7 ↦ toCoreCover I B.d (coreCptRaw I B q (sqBall r v))) = f := by
    funext v
    simp only [coreCptRaw, toCoreCover]
    exact dif_pos (hin v)
  rw [this]
  exact hf

/-- The point of `E3 × Y` underlying the `CoreCover`-valued raw chart is the raw chart itself, and it lies in the first region. -/
theorem acpt_Phi_val (I : ConstructionInput) {c₀ Cy : ℝ} {B : CoreCptPiece I} (hB : CoreCptPieceOK0 I c₀ Cy B)
    (hr1 : Scales.rc I.P ≤ I.P.r1) (hs : B.s₁ < B.s₂) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 2 * c₀) (q : E8) (v : E7) :
    (toCoreCover I B.d (coreCptRaw I B q (sqBall r v))).1 = coreCptRaw I B q (sqBall r v) ∧
    I.P.gs * I.AH.r (coreCptRaw I B q (sqBall r v)).2 < Scales.rc I.P := by
  have hok := hB
  obtain ⟨-, -, -, -, -, -, hz⟩ := hB
  have hzm := hz _ (mem_closedBall_zero_iff.2 (acpt_z_mem_r I hok hs hr0 hr q v))
  have hlt : I.P.gs * I.AH.r (coreCptRaw I B q (sqBall r v)).2 < Scales.rc I.P := hzm.2.1
  have hin : coreCptRaw I B q (sqBall r v) ∈ coreCoverOpens I.P I.AH := lt_of_lt_of_le hlt hr1
  refine ⟨?_, hlt⟩
  unfold toCoreCover
  rw [dif_pos hin]

end AtlasCpt20
end Approx
end EinsteinSmallDiameter
