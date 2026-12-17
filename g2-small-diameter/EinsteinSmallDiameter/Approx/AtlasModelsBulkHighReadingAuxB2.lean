import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxB1

/-!
# L4 (part 2): jets of the reading `G = Λ^* FF∘Y` of `dθ̃` with the small factor

`hiB_G_jets`: `‖D^j G‖ ≤ K R³ ρ (m̃ρ + E R)`, `j ≤ 3` (`ϱ ≥ ρ/(2R)`); `cvr_G_jets3` had `K ρ`.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion ChartNorm

variable {Is : ℕ → ConstructionInput}

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 800000 in
theorem hiB_G_jets (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (K N₀ : ℝ), 0 ≤ K ∧ ∀ N : ℕ, N₀ ≤ N → ∀ (ρ : ℝ), 0 < ρ → Scales.mt (Is N).P * ρ ≤ 1 / 2 →
      ∀ R : ℝ, 1 ≤ R → ∀ (u : E6) {U : Set E7}, IsOpen U → (∀ q ∈ U, ‖q‖ ≤ 1) →
      (∀ q ∈ U, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (toE6.symm (abxBase (Is N).P ρ u q))) →
      (∀ q ∈ U, ρ / (2 * R) ≤ varrho (Is N).P (toE6.symm (abxBase (Is N).P ρ u q))) →
      ∀ q ∈ U, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j
        (fun p => pullAlt (abxLam (Is N).P ρ p) (FF (Is N) (abxBase (Is N).P ρ u p))) q‖ ≤
        K * R ^ 3 * ρ * (Scales.mt (Is N).P * ρ + Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) * R) := by
  obtain ⟨Kf, Nf, hKf, hf⟩ := hiB_FF_jets hI hF
  obtain ⟨K1, hK1, hpull⟩ := cvr_pull_jets3 2 9 6
  obtain ⟨Ne, hε⟩ := bt_eps_small hI 1 one_pos
  refine ⟨2 * K1 * Kf, max Nf Ne, by positivity, fun N hN ρ hρ hmρ R hR u U hU hq1 hrm hvr q hq j hj => ?_⟩
  have hNf : Nf ≤ N := (le_max_left _ _).trans hN
  have hNe : Ne ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hε0, hε3, hE1⟩ := hε N hNe
  set P := (Is N).P with hP
  set E := Scales.ε P * Real.log (1 / Scales.ε P) with hE
  set m := Scales.mt P with hm
  have hm0 : 0 ≤ m := abx_mt_nonneg P
  have hE0 : 0 ≤ E := by
    refine mul_nonneg hε0.le (Real.log_nonneg ?_)
    rw [le_div_iff₀ hε0]; linarith
  have hρi : 0 < ρ⁻¹ := inv_pos.2 hρ
  have hR0 : 0 < R := by linarith
  obtain ⟨hsm, hjet⟩ := hf N hNf ρ hρ hmρ R hR u hU hq1 hrm hvr
  set B : ℝ := Kf * R ^ 3 * (m + E * (2 * R / ρ)) with hB
  have hB0 : 0 ≤ B := by positivity
  set Λh : E7 → E7 →L[ℝ] E7 := fun p => ρ⁻¹ • abxLam P ρ p with hΛh
  have hΛc : ContDiff ℝ ∞ Λh := (abxLam_contDiff P ρ).const_smul ρ⁻¹
  have hres := hpull hU hΛc (fun p hp => (cvr_lamh_jets P hρ hmρ (hq1 p hp)).1)
    (fun p hp i h1 h3 => (cvr_lamh_jets P hρ hmρ (hq1 p hp)).2 i h1 h3) (T := fun p => FF (Is N) (abxBase P ρ u p))
    (B := B) hB0 (hsm.of_le (by norm_cast)) (fun p hp j hj => hjet p hp j hj) q hq j hj
  have hfun : (fun p => pullAlt (abxLam P ρ p) (FF (Is N) (abxBase P ρ u p))) =
      fun p => ρ ^ 2 • pullAlt (Λh p) (FF (Is N) (abxBase P ρ u p)) := by
    funext p
    rw [← abk_pull_smul]
    congr 1
    simp only [hΛh, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  have hcd : ContDiffAt ℝ j (fun p => pullAlt (Λh p) (FF (Is N) (abxBase P ρ u p))) q := by
    have hpair : ContDiffAt ℝ ∞ (fun p => (Λh p, FF (Is N) (abxBase P ρ u p))) q :=
      hΛc.contDiffAt.prodMk (hsm.contDiffAt (hU.mem_nhds hq))
    exact (((csn_contDiff_pullAlt_joint 2).contDiffAt (x := (Λh q, FF (Is N) (abxBase P ρ u q)))).comp q
      hpair).of_le (le_trans (by exact_mod_cast hj : ((j : ℕ) : ℕ∞ω) ≤ 3) (by norm_cast))
  rw [hfun, iteratedFDeriv_const_smul_apply' hcd, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hfin := mul_le_mul_of_nonneg_left hres (sq_nonneg ρ)
  have e5 : ρ ^ 2 * (K1 * B) ≤ 2 * K1 * Kf * R ^ 3 * ρ * (m * ρ + E * R) := by
    have : ρ ^ 2 * (K1 * B) = K1 * Kf * R ^ 3 * ρ * (m * ρ + 2 * (E * R)) := by rw [hB]; field_simp
    rw [this]
    have : 0 ≤ K1 * Kf * R ^ 3 * ρ := by positivity
    have hER : 0 ≤ E * R := by positivity
    nlinarith [mul_nonneg this hER, mul_nonneg this (mul_nonneg hm0 hρ.le)]
  exact hfin.trans e5

end Approx
end EinsteinSmallDiameter
