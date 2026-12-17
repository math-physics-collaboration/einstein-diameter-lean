import EinsteinSmallDiameter.Approx.AtlasModelsArrGeomAux3
import EinsteinSmallDiameter.Approx.AtlasModelsArrCtx
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighWeightAux3
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighScalesAux1

/-!
# Array geometry helpers, part 4: `arrG_rmin` from the pure statement `arrC_rmin`
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

variable {Is : ℕ → ConstructionInput}

/-- Copy of `arrS_two_gs_lt_R`. -/
theorem arrGB_two_gs_lt_R (I : ConstructionInput) : 2 * I.P.gs < I.P.R := by
  have h1 := I.hR
  have h2 := I.AH.two_lt_R₁
  have h3 := I.P.gs_pos
  nlinarith

/-- Copy of `arrS_arrPt_zero`: `arrPt 0 = π(p₀)`. -/
theorem arrGB_arrPt_zero (I : ConstructionInput) (p₀ : BulkCover I.D) (fr : ArrFrame) (s : ℝ)
    (hfr : ArrFrameAt I.P (bulkProj I.D p₀) fr) : arrPt I.P fr s 0 = bulkProj I.D p₀ := by
  have h := hfr.2.2.2.2.2.1
  unfold arrPt
  have hv : v16 (0 : E7) = 0 := by ext j; simp [v16]
  rw [hv, smul_zero, add_zero]
  exact h

/-- Copy of `arrS_s_eq_rmin`: `s = rmin(π p₀)` under the array hypotheses. -/
theorem arrGB_s_eq_rmin (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (fr : ArrFrame) (Rm : ℝ) (hA : ArrHyp hI Sf k p₀ fr Rm) :
    rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p₀) =
      hiS hI Sf k p₀ := by
  obtain ⟨-, hR2, -, hmar, hfar⟩ := hA
  have hs0 := whn_s_pos hI Sf k p₀
  have hlt : hiS hI Sf k p₀ < Scales.Lb (Is (k + Sf.N₀)).P := by nlinarith
  have h1 := whn_rmin_le_s hI Sf k p₀ hlt
  have hgR := arrGB_two_gs_lt_R (Is (k + Sf.N₀))
  have hg := (Is (k + Sf.N₀)).P.gs_pos
  have hRpos := (Is (k + Sf.N₀)).P.R_pos
  have e := whn_rho_bulk hI Sf k p₀
  have hmin : hiS hI Sf k p₀ ≤ max (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
      (bulkProj (Is (k + Sf.N₀)).D p₀)) (Is (k + Sf.N₀)).P.gs := by
    show (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀) ≤ _
    rw [e]; exact min_le_left _ _
  rcases le_total (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
      (bulkProj (Is (k + Sf.N₀)).D p₀)) (Is (k + Sf.N₀)).P.gs with h | h
  · rw [max_eq_right h] at hmin
    nlinarith
  · rw [max_eq_left h] at hmin
    exact le_antisymm h1 hmin


theorem arrGD_rmin (hI : FamilyScales Is) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cg : ℝ), 0 ≤ Cg ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      Cg * famRatio Sf k ^ (1 / 2 : ℝ) ≤ 1 / 2 ∧ ∀ w : E7, ‖w‖ ≤ Rm + 3 →
        (1 - Cg * famRatio Sf k ^ (1 / 2 : ℝ)) * (hiS hI Sf k p₀ * infDist w (arrM hI Sf k p₀ fr).L) ≤
            rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
              (arrPt (Is (k + Sf.N₀)).P fr (hiS hI Sf k p₀) w) ∧
          rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
              (arrPt (Is (k + Sf.N₀)).P fr (hiS hI Sf k p₀) w) ≤
            (1 + Cg * famRatio Sf k ^ (1 / 2 : ℝ)) * (hiS hI Sf k p₀ * infDist w (arrM hI Sf k p₀ fr).L) := by
  refine ⟨0, 1, zero_le_one, fun Sf hT k p₀ fr Rm hA => ?_⟩
  have hA' := hA
  obtain ⟨hfr, hR2, hRX, hmar, hfar⟩ := hA
  set P := (Is (k + Sf.N₀)).P with hPdef
  have hP : P.L2 = P.L3 := hI.L2_eq_L3 _
  have hLb : Scales.Lb P = P.L2 := hsa_Lb_eq hI _
  have h4LT : 4 * P.LT ≤ P.L2 := by have := whn_4LT hI (k + Sf.N₀); rw [hLb] at this; exact this
  have hs : 0 < hiS hI Sf k p₀ := whn_s_pos hI Sf k p₀
  have hf : famRatio Sf k = P.LT / P.L2 := by unfold famRatio; rw [hLb]
  have hf0 : 0 ≤ P.LT / P.L2 := div_nonneg P.LT_pos.le P.L2_pos.le
  have hf4 : P.LT / P.L2 ≤ 1 / 4 := by rw [div_le_iff₀ P.L2_pos]; linarith
  set r := famRatio Sf k ^ (1 / 2 : ℝ) with hr
  have hrs : r = Real.sqrt (famRatio Sf k) := (Real.sqrt_eq_rpow _).symm
  have hr0 : 0 ≤ r := by rw [hrs]; exact Real.sqrt_nonneg _
  have hr2 : r ^ 2 = P.LT / P.L2 := by rw [hrs, Real.sq_sqrt (by rw [hf]; exact hf0), hf]
  have hr12 : r ≤ 1 / 2 := by nlinarith
  refine ⟨by linarith, fun w hw => ?_⟩
  obtain ⟨hpar1, hpar2, hpar3, hpar4, hpar5, hy0, hX1, hX2, q, hqF, hqa, hqb, hqc, hqr⟩ := hfr
  have h1 : fr.a₀ % 2 = 0 := Int.even_iff.1 hpar1
  have h2 : fr.b₀ % 2 = 0 := Int.even_iff.1 hpar2
  have h3 : fr.a₁ % 2 = 1 := Int.odd_iff.1 hpar3
  have h4 : fr.b₁ % 2 = 1 := Int.odd_iff.1 hpar4
  have h5 : fr.c₀ % 2 = 0 := Int.even_iff.1 hpar5
  have hfar' : 8 * (Rm + 2) * hiS hI Sf k p₀ ≤ P.L2 := by rw [← hLb]; exact hfar
  have hy := arrGB_arrPt_zero (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) ⟨hpar1, hpar2, hpar3, hpar4, hpar5, hy0, hX1, hX2, q, hqF, hqa, hqb, hqc, hqr⟩
  have hsr := arrGB_s_eq_rmin hI Sf k p₀ fr Rm hA'
  have hq : ∃ q : PlaneIdx, q.F = fr.F ∧ q.a = fr.a₀ ∧ q.b = fr.b₀ ∧ q.c = fr.c₀ ∧
      rPlane P.L2 P.L3 P.LT q (arrPt P fr (hiS hI Sf k p₀) 0) = hiS hI Sf k p₀ :=
    ⟨q, hqF, hqa, hqb, hqc, by rw [hy, hqr, hsr]⟩
  have key := arrC_rmin P hP h4LT fr h1 h2 h3 h4 h5 hX1 (hP ▸ hX2) hs hR2 hfar' hq w hw
  change (1 - 1 * r) * (hiS hI Sf k p₀ * infDist w (arrLset P fr (hiS hI Sf k p₀))) ≤ _ ∧ _ ≤ (1 + 1 * r) * (hiS hI Sf k p₀ * infDist w (arrLset P fr (hiS hI Sf k p₀)))
  have hM0 : 0 ≤ hiS hI Sf k p₀ * infDist w (arrLset P fr (hiS hI Sf k p₀)) := mul_nonneg hs.le Metric.infDist_nonneg
  have h2r : 2 * (P.LT / P.L2) ≤ r := by nlinarith
  constructor
  · have := mul_le_mul_of_nonneg_right (show 1 - 1 * r ≤ 1 - 2 * (P.LT / P.L2) by linarith) hM0
    exact this.trans key.1
  · have := mul_le_mul_of_nonneg_right (show 1 + 2 * (P.LT / P.L2) ≤ 1 + 1 * r by linarith) hM0
    exact key.2.trans this

end Approx
end EinsteinSmallDiameter
