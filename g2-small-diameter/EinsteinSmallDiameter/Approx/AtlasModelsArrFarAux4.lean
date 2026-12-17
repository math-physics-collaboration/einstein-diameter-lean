import EinsteinSmallDiameter.Approx.AtlasModelsArrFarAux3
import EinsteinSmallDiameter.Approx.AtlasModelsArrFarAux2
import EinsteinSmallDiameter.Approx.AtlasModelsArrReadingAux1
import EinsteinSmallDiameter.Approx.AtlasModelsArrWeightAux2
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxC6

/-!
# Array readings, far part, part 4: reading identification and numerics

* `arrF_tail`: `Cg famRatio^{1/2} ≤ 1/4` and `Cg famRatio ≤ 1/4` once `hiRX ≥ 4 Cg + 1`.
* `arrF_num`: the elementary inequalities showing that one far point forces `rmin ≥ L_T/64` and `rmin ≥ s/(4Rm)` on the whole ball.
* `arrF_reading_aff`: chain rule `chartReading (Φ ∘ (A (· − v))) u q = A^*(chartReading Φ u (A (q − v)))`.
* `arrF_read_phi`: the reading of `φ` in the array chart is the `A`-pull-back of that of `φ_add` in the radial chart.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter Topology Bundle Manifold Metric

set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 3

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models Curv RminLip BulkTorsion ChartNorm

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

theorem arrF_tail_mono {C : ℝ} {K Kt : ℝ → ℝ} {Cp : ℝ} {N₁ N₂ : ℕ} {Sf : SolFamily Is}
    (h : TailHyp C K Kt Cp N₂ Sf) (hN : N₁ ≤ N₂) : TailHyp C K Kt Cp N₁ Sf :=
  ⟨h.1, h.2.1, h.2.2.1, hN.trans h.2.2.2⟩

/-- Tail: `hiRX ≥ 4 Cg + 1` makes `Cg famRatio^{1/2}` and `Cg famRatio` at most `1/4`. -/
theorem arrF_tail (Sf : SolFamily Is) (k : ℕ) {Cg : ℝ} (hCg : 0 ≤ Cg) (hX : 4 * Cg + 1 ≤ hiRX Sf k) :
    Cg * famRatio Sf k ^ (1 / 2 : ℝ) ≤ 1 / 4 ∧ Cg * famRatio Sf k ≤ 1 / 4 := by
  have hT := (Is (k + Sf.N₀)).P.LT_pos
  have hL : 0 ≤ Scales.Lb (Is (k + Sf.N₀)).P := Real.sqrt_nonneg _
  have hfr0 : 0 ≤ famRatio Sf k := div_nonneg hT.le (Real.sqrt_nonneg _)
  have hX1 : 1 ≤ hiRX Sf k := by linarith
  have hX0 : 0 < hiRX Sf k := by linarith
  set y : ℝ := (hiRX Sf k)⁻¹ with hy
  have hy0 : 0 < y := inv_pos.2 hX0
  have hy1 : y ≤ 1 := inv_le_one_of_one_le₀ hX1
  have hyX : y ≤ 1 / (4 * Cg + 1) := by
    rw [hy, one_div]; exact inv_anti₀ (by linarith) hX
  have hCy : Cg * y ≤ 1 / 4 := by
    calc Cg * y ≤ Cg * (1 / (4 * Cg + 1)) := by gcongr
      _ = Cg / (4 * Cg + 1) := by ring
      _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  have herr : hiErr Sf k = y ^ 4 := hiC_hiErr_eq Sf k
  have hfr : famRatio Sf k = hiErr Sf k ^ 4 := by
    unfold hiErr
    rw [← Real.rpow_natCast, ← Real.rpow_mul hfr0]; norm_num
  have hfr2 : famRatio Sf k ^ (1 / 2 : ℝ) = hiErr Sf k ^ 2 := by
    unfold hiErr
    rw [← Real.rpow_natCast, ← Real.rpow_mul hfr0]; norm_num
  have h8 : y ^ 8 ≤ y := by
    calc y ^ 8 ≤ y ^ 1 := pow_le_pow_of_le_one hy0.le hy1 (by norm_num)
      _ = y := pow_one _
  have h16 : y ^ 16 ≤ y := by
    calc y ^ 16 ≤ y ^ 1 := pow_le_pow_of_le_one hy0.le hy1 (by norm_num)
      _ = y := pow_one _
  refine ⟨?_, ?_⟩
  · rw [hfr2, herr, ← pow_mul]
    calc Cg * y ^ (4 * 2) ≤ Cg * y := by gcongr
      _ ≤ 1 / 4 := hCy
  · rw [hfr, herr, ← pow_mul]
    calc Cg * y ^ (4 * 4) ≤ Cg * y := by gcongr
      _ ≤ 1 / 4 := hCy

/-- Elementary numerics: from one far point (`rmin ≥ L_T/4`) to every point (`rmin ≥ L_T/64` and `≥ s/(4Rm)`). -/
theorem arrF_num {s LT Rm dv dw dw' rm rm' δ : ℝ} (hs : 0 < s) (hLT : 0 < LT) (hRm : 0 < Rm)
    (hdv : 1 / Rm ≤ dv) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hw' : 3 / 8 * dv ≤ dw') (hw : dw ≤ 13 / 8 * dv) (hdw0 : 0 ≤ dw)
    (hrm' : (1 - δ) * (s * dw') ≤ rm') (hrm : rm ≤ (1 + δ) * (s * dw)) (hfar : LT / 4 ≤ rm) :
    LT / 64 ≤ rm' ∧ s / (4 * Rm) ≤ rm' := by
  have hX : 0 ≤ s * dw := mul_nonneg hs.le hdw0
  have h1 : LT / 5 ≤ s * dw := by nlinarith
  have hdv0 : 0 ≤ dv := le_trans (by positivity) hdv
  have h2 : 3 / 13 * (s * dw) ≤ s * dw' := by
    have : 3 / 13 * dw ≤ dw' := by linarith
    nlinarith
  have h3 : 3 / 4 * (s * dw') ≤ rm' := by nlinarith
  constructor
  · nlinarith
  · have h4 : 3 / 8 * (s * dv) ≤ s * dw' := by nlinarith
    have h5 : s / Rm ≤ s * dv := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hdv hs.le
    have h6 : s / (4 * Rm) = s / Rm / 4 := by field_simp
    rw [h6]
    nlinarith

/-- Chain rule: the reading in the chart `x ↦ Φ (A (x − v))`. -/
theorem arrF_reading_aff {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] {k : ℕ} (F : Fam) (Φ : E7 → M)
    (u : TauCeti.RoughForm 𝓘₇ M ℝ k) (v q : E7) (hΦ : MDifferentiableAt 𝓘₇ 𝓘₇ Φ (afVec F (q - v))) :
    chartReading (fun x => Φ (afVec F (x - v))) u q = pullAlt (arrAfL F) (chartReading Φ u (afVec F (q - v))) := by
  have hg : HasFDerivAt (fun x : E7 => afVec F (x - v)) (arrAfL F) q := by
    have h1 : HasFDerivAt (fun x : E7 => x - v) (ContinuousLinearMap.id ℝ E7) q := (hasFDerivAt_id q).sub_const v
    have h2 := (arrAfL F).hasFDerivAt.comp q h1
    have h3 : HasFDerivAt (fun x : E7 => afVec F (x - v)) ((arrAfL F).comp (ContinuousLinearMap.id ℝ E7)) q := h2
    rw [ContinuousLinearMap.comp_id] at h3
    exact h3
  have hgm : MDifferentiableAt 𝓘₇ 𝓘₇ (fun x : E7 => afVec F (x - v)) q :=
    mdifferentiableAt_iff_differentiableAt.2 hg.differentiableAt
  have hc := mfderiv_comp (I := 𝓘₇) (I' := 𝓘₇) (I'' := 𝓘₇) q hΦ hgm
  have hd : mfderiv 𝓘₇ 𝓘₇ (fun x : E7 => afVec F (x - v)) q = arrAfL F := by
    rw [mfderiv_eq_fderiv]; exact hg.fderiv
  have e : mfderiv 𝓘₇ 𝓘₇ (fun x => Φ (afVec F (x - v))) q =
      (mfderiv 𝓘₇ 𝓘₇ Φ (afVec F (q - v))).comp (arrAfL F) := by
    have : (fun x => Φ (afVec F (x - v))) = Φ ∘ (fun x : E7 => afVec F (x - v)) := rfl
    rw [this, hc, hd]; rfl
  unfold chartReading
  rw [e]
  ext w
  simp only [pullAlt, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

/-- **The reading of `φ` in the array chart** at a point of the ball where `rmin ≥ 2 r_c`: the `A`-pull-back of the reading of
`φ_add` in the radial chart `bulkChartUp c_v s`, `A = afVec F`. -/
theorem arrF_read_phi (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (fr : ArrFrame) (Rm : ℝ) (v : E7) (hv : v ∈ (arrM hI Sf k p₀ fr).Adm Rm)
    (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ (arrUp (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) (arrM hI Sf k p₀ fr) v))
    (hΦ0 : ContMDiffOn 𝓘₇ 𝓘₇ ∞ (bulkChartUp (Is (k + Sf.N₀)) (arrCentre (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) v)
      (hiS hI Sf k p₀)) (ball 0 ((arrM hI Sf k p₀ fr).rad v)))
    (hrad : 0 < (arrM hI Sf k p₀ fr).rad v) (q : E7) (hq : q ∈ ball v ((arrM hI Sf k p₀ fr).rad v))
    (hfar : 2 * Scales.rc (Is (k + Sf.N₀)).P ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
      (bulkProj (Is (k + Sf.N₀)).D (arrUp (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) (arrM hI Sf k p₀ fr) v q))) :
    chartReading (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm v) (Sf.datum hI k).φ q =
      pullAlt (arrAfL fr.F) (chartReading (bulkChartUp (Is (k + Sf.N₀)) (arrCentre (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) v)
        (hiS hI Sf k p₀)) (phiAdd (Is (k + Sf.N₀))) (afVec fr.F (q - v))) := by
  set m := arrM hI Sf k p₀ fr with hm
  set Φv := arrUp (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) m v with hΦv
  set Φ0 := bulkChartUp (Is (k + Sf.N₀)) (arrCentre (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) v) (hiS hI Sf k p₀) with hΦ0def
  have hpsi : arrP hI Sf k p₀ fr m Rm v = fun w => Sf.bulkMapD hI k (Φv w) := by
    funext w
    exact arrPsi_eq_up (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) m Rm hv w
  have hread : chartReading (arrP hI Sf k p₀ fr m Rm v) (Sf.datum hI k).φ q =
      chartReading Φv (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) (Sf.S k).φ) q := by
    rw [hpsi, show (fun w => Sf.bulkMapD hI k (Φv w)) = Sf.bulkMapD hI k ∘ Φv from rfl,
      apa_reading_comp (Sf.datum hI k).toSevenManifold (Sf.bulkMapD hI k) (bulkMap_smooth _) Φv hΦ _ _]
    rfl
  have hrad' : 0 < 13 / 10 * m.rad v := by positivity
  have hsq : ∀ x ∈ ball v (m.rad v), sqBall (13 / 10 * m.rad v) (x - v) = x - v := fun x hx =>
    acpt_sqBall_eq hrad' (by
      have := mem_ball_iff_norm.1 hx
      linarith)
  have hev : Φv =ᶠ[nhds q] fun x => Φ0 (afVec fr.F (x - v)) := by
    filter_upwards [isOpen_ball.mem_nhds hq] with x hx
    show Φ0 (afVec fr.F (sqBall (13 / 10 * m.rad v) (x - v))) = Φ0 (afVec fr.F (x - v))
    rw [hsq x hx]
  have hpm : afVec fr.F (q - v) ∈ ball (0 : E7) (m.rad v) := by
    rw [mem_ball_zero_iff, arrF_afVec_norm]
    exact mem_ball_iff_norm.1 hq
  have hΦd : MDifferentiableAt 𝓘₇ 𝓘₇ Φ0 (afVec fr.F (q - v)) :=
    ((hΦ0 _ hpm).contMDiffAt (isOpen_ball.mem_nhds hpm)).mdifferentiableAt (by simp)
  rw [hread, cvr_reading_congr hev, arrF_reading_aff fr.F Φ0 _ v q hΦd]
  congr 1
  unfold chartReading
  have e : Φ0 (afVec fr.F (q - v)) = Φv q := by
    show Φ0 (afVec fr.F (q - v)) = Φ0 (afVec fr.F (sqBall (13 / 10 * m.rad v) (q - v)))
    rw [hsq q hq]
  have hb := (Sf.S k).bulk_eq (Φ0 (afVec fr.F (q - v))) (by rw [e]; exact hfar)
  congr 1

end Approx
end EinsteinSmallDiameter
