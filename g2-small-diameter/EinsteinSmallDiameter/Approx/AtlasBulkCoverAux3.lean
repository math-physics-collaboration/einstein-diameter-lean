import EinsteinSmallDiameter.Approx.AtlasBulkCoverAux2
import EinsteinSmallDiameter.Approx.AtlasBulkKernelAux4

/-!
# Bulk cover clause, auxiliary 3: order-3 jets of `FF ∘ abxBase`, of `ρ⁻¹ abxLam` and of
the reading `G = Λ^* FF∘Y` of `dθ̃`.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion ChartNorm

variable {Is : ℕ → ConstructionInput}

/-- The scaled affine coframe `ρ⁻¹ abxLam`: size and derivatives of orders `1..3` (`‖q‖ ≤ 1`, `m̃ρ ≤ 1/2`). -/
theorem cvr_lamh_jets (P : Params) {ρ : ℝ} (hρ : 0 < ρ) (hmρ : Scales.mt P * ρ ≤ 1 / 2) {q : E7} (hq : ‖q‖ ≤ 1) :
    ‖ρ⁻¹ • abxLam P ρ q‖ ≤ 9 ∧
      ∀ i, 1 ≤ i → i ≤ 3 → ‖iteratedFDeriv ℝ i (fun p => ρ⁻¹ • abxLam P ρ p) q‖ ≤ 6 := by
  have hρi : 0 < ρ⁻¹ := inv_pos.2 hρ
  have hm := abx_mt_nonneg P
  have hfd : ∀ p, fderiv ℝ (fun p => ρ⁻¹ • abxLam P ρ p) p = ρ⁻¹ • fderiv ℝ (abxLam P ρ) 0 := by
    intro p
    have hd : DifferentiableAt ℝ (abxLam P ρ) p := ((abxLam_contDiff P ρ).differentiable (by simp)) p
    show fderiv ℝ (ρ⁻¹ • abxLam P ρ) p = _
    rw [fderiv_const_smul hd, abk_lam_fderiv_const]
  refine ⟨?_, fun i h1 h3 => ?_⟩
  · have h := abk_lam_norm P ρ q
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρi]
    have hmq : Scales.mt P * ρ * ‖q‖ ≤ 1 / 2 := by
      calc Scales.mt P * ρ * ‖q‖ ≤ Scales.mt P * ρ * 1 := by gcongr
        _ ≤ 1 / 2 := by linarith
    calc ρ⁻¹ * ‖abxLam P ρ q‖ ≤ ρ⁻¹ * (3 * (|ρ| * (1 + 4 * Scales.mt P * |ρ| * ‖q‖))) := by gcongr
      _ = 3 * (1 + 4 * (Scales.mt P * ρ * ‖q‖)) := by rw [abs_of_pos hρ]; field_simp
      _ ≤ 9 := by linarith
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    rcases m with _ | m
    · rw [Existence.AtlasPartsAux4.apa4_it1, hfd q, norm_smul, Real.norm_eq_abs, abs_of_pos hρi]
      have h := abk_lam_fderiv_norm P ρ 0
      calc ρ⁻¹ * ‖fderiv ℝ (abxLam P ρ) 0‖ ≤ ρ⁻¹ * (12 * (Scales.mt P * ρ ^ 2)) := by gcongr
        _ = 12 * (Scales.mt P * ρ) := by field_simp
        _ ≤ 6 := by linarith
    · rw [cvr_iter_affine hfd m q]; simp

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 800000 in
/-- **Order-3 jets of `FF ∘ abxBase` along the chart**, scaled by `ρ`: `‖D^j‖ ≤ K (m̃ + 2E/ρ)`, `j ≤ 3`,
`E = ε log (1/ε)`. -/
theorem cvr_FF_jets3 (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (K N₀ : ℝ), 0 ≤ K ∧ ∀ N : ℕ, N₀ ≤ N → ∀ (ρ : ℝ), 0 < ρ → Scales.mt (Is N).P * ρ ≤ 1 / 2 →
      ∀ (u : E6) {U : Set E7}, IsOpen U → (∀ q ∈ U, ‖q‖ ≤ 1) →
      (∀ q ∈ U, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (toE6.symm (abxBase (Is N).P ρ u q))) →
      (∀ q ∈ U, ρ / 2 ≤ varrho (Is N).P (toE6.symm (abxBase (Is N).P ρ u q))) →
      ContDiffOn ℝ ∞ (fun q => FF (Is N) (abxBase (Is N).P ρ u q)) U ∧
      ∀ q ∈ U, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun q => FF (Is N) (abxBase (Is N).P ρ u q)) q‖ ≤
        K * (Scales.mt (Is N).P + Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) * (2 / ρ)) := by
  obtain ⟨C, N1, hC, h1⟩ := abx_FF_chart_jets hI hF
  obtain ⟨C', N3, hC', h3⟩ := Jet3.abx_FF_chart_jets3 hI hF
  obtain ⟨Ne, hε⟩ := bt_eps_small hI 1 one_pos
  refine ⟨60000 * max C C', max (max N1 N3) Ne, by positivity, fun N hN ρ hρ hmρ u U hU hq1 hrm hvr => ?_⟩
  have hN1 : N1 ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN3 : N3 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNe : Ne ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hε0, hε3, hE1⟩ := hε N hNe
  set P := (Is N).P with hP
  set E := Scales.ε P * Real.log (1 / Scales.ε P) with hE
  set m := Scales.mt P with hm
  set Cm := max C C' with hCm
  have hm0 : 0 ≤ m := abx_mt_nonneg P
  have hE0 : 0 ≤ E := by
    refine mul_nonneg hε0.le (Real.log_nonneg ?_)
    rw [le_div_iff₀ hε0]; linarith
  have hE1' : E ≤ 1 := hE1
  have hCm0 : 0 ≤ Cm := le_max_of_le_left hC
  have hϱ₀ : 0 < ρ / 2 := by positivity
  have hx : ρ * (ρ / 2)⁻¹ = 2 := by field_simp
  have hx0 : 0 ≤ (ρ / 2)⁻¹ := inv_nonneg.2 hϱ₀.le
  have hx2 : (ρ / 2)⁻¹ = 2 / ρ := by field_simp
  set Ls := |ρ| * (1 + 4 * m * |ρ| * 1) with hLs
  have hLs0 : 0 ≤ Ls := by rw [hLs]; positivity
  have hLs3 : Ls ≤ 3 * ρ := by
    rw [hLs, abs_of_pos hρ]; nlinarith
  obtain ⟨hs0, hs1, hs2, hs3⟩ := h1 N hN1 ρ u hU (r := 1) hq1 hϱ₀ hrm hvr
  have hs3' := h3 N hN3 ρ u hU (r := 1) hq1 hϱ₀ hrm hvr
  obtain ⟨a0, a1, a2, a3⟩ := cvr_alg m E ρ (ρ / 2)⁻¹ Cm Ls hm0 hE0 hE1' hρ hx hx0 hCm0 hmρ hLs3 hLs0
  refine ⟨hs0, fun q hq j hj => ?_⟩
  rw [hx2] at a0 a1 a2 a3
  have hCC : C ≤ Cm := le_max_left _ _
  have hCC' : C' ≤ Cm := le_max_right _ _
  have hx3 : (0 : ℝ) ≤ 2 / ρ := by positivity
  have hB : 0 ≤ m + E * (2 / ρ) := by positivity
  interval_cases j
  · rw [norm_iteratedFDeriv_zero]
    refine (hs1 q hq).trans ?_
    rw [hx2]
    have : C * (m + E * (2 / ρ)) ≤ Cm * (m + E * (2 / ρ)) := by gcongr
    nlinarith [mul_nonneg hCm0 hB]
  · refine (hs2 q hq).trans ?_
    refine le_trans ?_ a1
    rw [hx2]
    gcongr
  · refine (hs3 q hq).trans ?_
    refine le_trans ?_ a2
    rw [hx2]
    gcongr
  · refine (hs3' q hq).trans ?_
    refine le_trans ?_ a3
    rw [hx2]
    gcongr

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 800000 in
/-- **Order-3 jets of the reading `G = Λ^* FF∘Y` of `dθ̃`**: `‖D^j G‖ ≤ K ρ`, `j ≤ 3` (order-3 version of `abk_G_jets`). -/
theorem cvr_G_jets3 (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (K N₀ : ℝ), 0 ≤ K ∧ ∀ N : ℕ, N₀ ≤ N → ∀ (ρ : ℝ), 0 < ρ → Scales.mt (Is N).P * ρ ≤ 1 / 2 →
      ∀ (u : E6) {U : Set E7}, IsOpen U → (∀ q ∈ U, ‖q‖ ≤ 1) →
      (∀ q ∈ U, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (toE6.symm (abxBase (Is N).P ρ u q))) →
      (∀ q ∈ U, ρ / 2 ≤ varrho (Is N).P (toE6.symm (abxBase (Is N).P ρ u q))) →
      ∀ q ∈ U, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j
        (fun p => pullAlt (abxLam (Is N).P ρ p) (FF (Is N) (abxBase (Is N).P ρ u p))) q‖ ≤ K * ρ := by
  obtain ⟨Kf, Nf, hKf, hf⟩ := cvr_FF_jets3 hI hF
  obtain ⟨K1, hK1, hpull⟩ := cvr_pull_jets3 2 9 6
  obtain ⟨Ne, hε⟩ := bt_eps_small hI 1 one_pos
  refine ⟨K1 * Kf * (5 / 2), max Nf Ne, by positivity, fun N hN ρ hρ hmρ u U hU hq1 hrm hvr q hq j hj => ?_⟩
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
  obtain ⟨hsm, hjet⟩ := hf N hNf ρ hρ hmρ u hU hq1 hrm hvr
  set B : ℝ := Kf * (m + E * (2 / ρ)) with hB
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
  have e5 : ρ ^ 2 * (K1 * B) ≤ K1 * Kf * (5 / 2) * ρ := by
    have : ρ ^ 2 * (K1 * B) = K1 * Kf * ρ * (m * ρ + 2 * E) := by rw [hB]; field_simp
    rw [this]
    have h1' : m * ρ + 2 * E ≤ 5 / 2 := by linarith [(show E ≤ 1 from hE1)]
    have : 0 ≤ K1 * Kf * ρ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1' this]
  exact hfin.trans e5

end Approx
end EinsteinSmallDiameter
