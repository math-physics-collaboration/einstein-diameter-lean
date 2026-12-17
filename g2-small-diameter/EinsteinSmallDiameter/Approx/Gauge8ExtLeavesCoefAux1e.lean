import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux1d

/-!
# JC1: `Qown` has jets `≤ C m̃ L_T^{-k}`; the own-family coefficient along the chart

`ownC` has the body of `GaugeExtX.ownCoef` (defined in `Gauge8ExtLeavesCoef.lean`, which imports this file).
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX
namespace CoefAux1e

open Construction Construction.PrequantumCert Nil EndDefs Curv Curv.CM
open EinsteinSmallDiameter.Approx.BulkTorsion
open EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux1b
open EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux1c
open EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux1d

theorem Qown_jet : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ a b : Fin 6, JetOK P.LT (C * Scales.mt P) (Qown P a b) := by
  obtain ⟨C0, hC0, h0⟩ := hb_jet
  obtain ⟨C1, hC1, h1⟩ := ds_jet
  obtain ⟨C2, hC2, h2⟩ := gR_jet
  refine ⟨3 * C1 + 4 * C0 + 6144 * C2, by positivity, fun P h23 hgs a b => ?_⟩
  have hLT := P.LT_pos
  have hmt : 0 < Scales.mt P := mt_pos P
  have dd : ∀ (k : Fin 6) (e : ℝ), JetOK P.LT (|e| * (C1 * Scales.mt P)) (fun X => e * fderiv ℝ (Hb P) (Bm P X) (wBase P k (Bm P X))) :=
    fun k e => JetOK.const_mul e hLT (h1 P h23 hgs k)
  have T1 := (((dd 3 (evp 4 5 a b)).add hLT (dd 4 (evp 5 3 a b))).add hLT (dd 5 (evp 3 4 a b))).neg hLT
  have T2 := JetOK.const_mul (2 * Scales.mt P * (evp 1 3 a b - evp 2 4 a b)) hLT (h0 P h23 hgs)
  have wp : ∀ c1 c2 : Fin 3, JetOK P.LT (32 * 1 * 1 + 32 * 1 * 1)
      (fun X => wArr P a X c1 * wArr P b X c2 - wArr P b X c1 * wArr P a X c2) := fun c1 c2 =>
    (JetOK.mul hLT (wc_jet P h23 a c1) (wc_jet P h23 b c2)).sub hLT
      (JetOK.mul hLT (wc_jet P h23 b c1) (wc_jet P h23 a c2))
  have gg : ∀ (c : Fin 3) (c1 c2 : Fin 3), JetOK P.LT (32 * (C2 * Scales.mt P) * (32 * 1 * 1 + 32 * 1 * 1))
      (fun X => fderiv ℝ (hreg P) X (EuclideanSpace.single c (1 : ℝ)) *
        (wArr P a X c1 * wArr P b X c2 - wArr P b X c1 * wArr P a X c2)) :=
    fun c c1 c2 => JetOK.mul hLT (h2 P h23 hgs c) (wp c1 c2)
  have T3 := ((gg 0 1 2).add hLT (gg 1 2 0)).add hLT (gg 2 0 1)
  have total := (T1.add hLT T2).sub hLT T3
  refine JetOK.congr hLT (fun X _ => ?_) (JetOK.mono hLT total ?_)
  · unfold Qown
    simp only []
    ring
  · have e1 := abs_evp_le 4 5 a b
    have e2 := abs_evp_le 5 3 a b
    have e3 := abs_evp_le 3 4 a b
    have e4 : |2 * Scales.mt P * (evp 1 3 a b - evp 2 4 a b)| ≤ 4 * Scales.mt P := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Scales.mt P)]
      have h13 := abs_evp_le 1 3 a b
      have h24 := abs_evp_le 2 4 a b
      have := abs_sub (evp 1 3 a b) (evp 2 4 a b)
      nlinarith
    have hp : 0 ≤ C1 * Scales.mt P := by positivity
    nlinarith [mul_le_mul_of_nonneg_right e1 hp, mul_le_mul_of_nonneg_right e2 hp,
      mul_le_mul_of_nonneg_right e3 hp, mul_le_mul_of_nonneg_right e4 hC0]

/-- Same body as `GaugeExtX.ownCoef`. -/
noncomputable def ownC (P : Params) (Fm : Fam) (i j : Fin 6) (z : E6) : ℝ :=
  pullC (CD.psiE Fm) (fun v ↦ Rb0 P v - Sg0S P (BulkTorsion.basePlane Fm) v) z
    ![BulkTorsion.Xf P i z, BulkTorsion.Xf P j z]

theorem Xarr_psiHat (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) :
    Xarr P 0 0 (toE6.symm (CD.psiE Fm (psiHat P Fm n₀ ξ))) = ξ.2 := by
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  have hT := P.LT_pos
  have e : toE6.symm (CD.psiE Fm (psiHat P Fm n₀ ξ)) =
      prodChart ((nxPt P n₀ ξ).1 0) ((nxPt P n₀ ξ).1 1) ((nxPt P n₀ ξ).1 2)
        (ξ.2 0 / P.L2) (ξ.2 1 / P.L3) (ξ.2 2 / P.LT) := by
    simp [psiHat, npd6C, CD.psiE, chartF, nxPt]
  rw [e]
  ext i
  fin_cases i
  · simp [fa_Xarr0, prodChart]; field_simp
  · simp [fa_Xarr1, prodChart]; field_simp
  · simp [fa_Xarr2, prodChart]; field_simp; ring

theorem ownC_eq (P : Params) (Fm : Fam) (n₀ : E3) (i j : Fin 6) (ξ : NX) :
    ownC P Fm i j (psiHat P Fm n₀ ξ) = psiSign Fm i * psiSign Fm j *
      Qown P (psiPerm Fm i) (psiPerm Fm j) ξ.2 := by
  unfold ownC
  rw [pullC_frame_eval, own_frame_eq, Xarr_psiHat]

theorem norm_snd_le_one : ‖ContinuousLinearMap.snd ℝ E3a E3a‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun ξ => ?_)
  rw [one_mul]
  exact norm_snd_le ξ

/-- **JC1 core**: the statement of `ownCoef_jets`. -/
theorem ownC_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (Fm : Fam) (n₀ : E3) (i j : Fin 6),
    ContDiffOn ℝ ∞ (fun ξ ↦ ownC P Fm i j (psiHat P Fm n₀ ξ)) {ξ : NX | ‖ξ.2‖ < 3 * P.LT / 8} ∧
    ∀ k ≤ 5, ∀ ξ : NX, ‖ξ.1‖ ≤ P.LT → ‖ξ.2‖ ≤ 9 * P.LT / 32 →
      ‖iteratedFDeriv ℝ k (fun ξ ↦ ownC P Fm i j (psiHat P Fm n₀ ξ)) ξ‖ ≤
        C * Scales.mt P * P.LT ^ (-(k : ℤ)) := by
  obtain ⟨C, hC0, hC⟩ := Qown_jet
  refine ⟨C, hC0, fun P h23 hgs Fm n₀ i j => ?_⟩
  have hLT := P.LT_pos
  have hQ := hC P h23 hgs (psiPerm Fm i) (psiPerm Fm j)
  have hQs := JetOK.const_mul (psiSign Fm i * psiSign Fm j) hLT hQ
  have habs : |psiSign Fm i * psiSign Fm j| = 1 := by rw [abs_mul, abs_psiSign, abs_psiSign, one_mul]
  rw [habs, one_mul] at hQs
  have heq : (fun ξ : NX => ownC P Fm i j (psiHat P Fm n₀ ξ)) =
      (fun X : E3a => psiSign Fm i * psiSign Fm j * Qown P (psiPerm Fm i) (psiPerm Fm j) X) ∘
        (ContinuousLinearMap.snd ℝ E3a E3a) := by
    funext ξ; exact ownC_eq P Fm n₀ i j ξ
  rw [heq]
  refine ⟨hQs.1.comp (ContinuousLinearMap.snd ℝ E3a E3a).contDiff.contDiffOn (fun ξ hξ => ?_), ?_⟩
  · simpa using hξ
  · intro k hk ξ _ hξ2
    have hmem : (ContinuousLinearMap.snd ℝ E3a E3a) ξ ∈ Metric.ball (0 : E3a) (3 * P.LT / 8) :=
      mem_ball_of_le hLT hξ2
    refine (BulkTorsion.cfb_iter_comp_right _ _ Metric.isOpen_ball hQs.1 _ ξ hmem k).trans ?_
    have h1 := hQs.2 k hk ξ.2 hξ2
    have h2 : ‖ContinuousLinearMap.snd ℝ E3a E3a‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) norm_snd_le_one
    have h3 : 0 ≤ C * Scales.mt P * P.LT ^ (-(k : ℤ)) := by
      have := mt_pos P
      positivity
    calc _ ≤ (C * Scales.mt P * P.LT ^ (-(k : ℤ))) * 1 :=
          mul_le_mul h1 h2 (by positivity) h3
      _ = _ := mul_one _

end CoefAux1e
end GaugeExtX
end Approx
end EinsteinSmallDiameter
