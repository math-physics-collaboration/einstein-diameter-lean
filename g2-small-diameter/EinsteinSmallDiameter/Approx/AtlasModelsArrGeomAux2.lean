import EinsteinSmallDiameter.Approx.AtlasModelsArrWeightAux1
import EinsteinSmallDiameter.Approx.AtlasModelsArrGeomAux4
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighWeightAux3
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighScalesAux1
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighWeightAux2

/-!
# Array geometry helpers, part 2: the array chart (centre, flow domain, end point)
Proves `arrGB_chart` (statement of `arrG_chart`) from the statements of `arrG_rmin`, `arrG_flow_base`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

variable {Is : ℕ → ConstructionInput}

/-- The pure inequality chain: a point displaced by at most `(1+ε)‖u‖`, `‖u‖ ≤ 37/20 min(1, d/2)`, from a centre at
distance `d ≥ 1/Rm` from `L` keeps `rmin ≥ 3R`. -/
theorem arrGB_ineq {R s Rm d dw r δ ε nu nd : ℝ} (hR : 0 < R) (hRm : 2 ≤ Rm) (hs : 50 * R * Rm ≤ s)
    (hd : 1 / Rm ≤ d) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 20) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1000)
    (hnu0 : 0 ≤ nu) (hnu : nu ≤ 37 / 20 * min 1 (d / 2)) (hnd : nd ≤ (1 + ε) * nu)
    (hdw : d - nd ≤ dw) (hrm : (1 - δ) * (s * dw) ≤ r) : 3 * R ≤ r := by
  have hRm0 : 0 < Rm := by linarith
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have h1 : nu ≤ 37 / 40 * d := by
    have := min_le_right 1 (d / 2)
    linarith
  have h2 : nd ≤ (1 + 1 / 1000) * (37 / 40 * d) := by
    calc nd ≤ (1 + ε) * nu := hnd
      _ ≤ (1 + 1 / 1000) * (37 / 40 * d) := by gcongr <;> linarith
  have h3 : 7 / 100 * d ≤ dw := by nlinarith
  have hs0 : 0 < s := by nlinarith
  have h4 : 7 / 100 * (s * d) ≤ s * dw := by nlinarith
  have h5 : 50 * R ≤ s * d := by
    have : 50 * R * Rm ≤ s * d * Rm := by
      have := mul_le_mul_of_nonneg_left hd hs0.le
      have e : s * (1 / Rm) * Rm = s := by field_simp
      nlinarith [mul_le_mul_of_nonneg_right this hRm0.le]
    exact le_of_mul_le_mul_right this hRm0
  nlinarith

/-- Tail: `famRatio ≤ ε` once `N₁ ≤ N₀`. -/
theorem arrGB_tail (hI : FamilyScales Is) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ → ∀ k, famRatio Sf k ≤ ε := by
  obtain ⟨N₁', h⟩ := hsa_inv_sq hI
  refine ⟨⌈(1 / ε) ^ 2⌉₊, fun Sf hN k => ?_⟩
  have h2 := h Sf k
  have hp := hsa_pos Sf hI k
  have hN' : (1 / ε) ^ 2 ≤ (Sf.N₀ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have h3 : (1 / ε) ^ 2 ≤ (famRatio Sf k)⁻¹ ^ 2 := by
    rw [h2]; push_cast
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), (Nat.cast_nonneg N₁' : (0 : ℝ) ≤ N₁')]
  have h4 : 1 / ε ≤ (famRatio Sf k)⁻¹ := (sq_le_sq₀ (by positivity) hp.le).1 h3
  have hf : 0 < famRatio Sf k := inv_pos.1 hp
  rw [one_div] at h4
  exact (inv_le_inv₀ hε hf).1 h4

theorem arrGB_famRatio_nonneg (Sf : SolFamily Is) (k : ℕ) : 0 ≤ famRatio Sf k :=
  div_nonneg (Is (k + Sf.N₀)).P.LT_pos.le (Real.sqrt_nonneg _)

theorem arrGB_chart (hI : FamilyScales Is) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cg : ℝ), 0 ≤ Cg ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      Cg * famRatio Sf k ≤ 1 / 2 ∧ ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm,
        bulkProj (Is (k + Sf.N₀)).D (arrCentre (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) v) =
            arrPt (Is (k + Sf.N₀)).P fr (hiS hI Sf k p₀) v ∧
        ∀ u : E7, ‖u‖ ≤ 37 / 20 * (arrM hI Sf k p₀ fr).rad v →
          (∀ t ∈ Icc (0 : ℝ) 1, (t, arrCentre (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) v) ∈
            TauCeti.flowDomain (hVec (Is (k + Sf.N₀)) (hiS hI Sf k p₀ • v16 (afVec fr.F u)))) ∧
          3 * (Is (k + Sf.N₀)).P.R ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
            (bulkProj (Is (k + Sf.N₀)).D (bulkChartUp (Is (k + Sf.N₀))
              (arrCentre (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) v) (hiS hI Sf k p₀) (afVec fr.F u))) ∧
          ∃ e : E7, ‖e‖ ≤ Cg * famRatio Sf k * ‖u‖ ∧
            bulkProj (Is (k + Sf.N₀)).D (bulkChartUp (Is (k + Sf.N₀))
              (arrCentre (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) v) (hiS hI Sf k p₀) (afVec fr.F u)) =
              arrPt (Is (k + Sf.N₀)).P fr (hiS hI Sf k p₀) (v + u + e) := by
  obtain ⟨N₁a, Cr, hCr, hr⟩ := arrG_rmin hI C K Kt Cp
  obtain ⟨N₁b, hN⟩ := arrGB_tail hI (show 0 < min (1 / 10000 : ℝ) ((1 / (20 * (Cr + 1))) ^ 2) by positivity)
  refine ⟨max N₁a N₁b, 9, by norm_num, fun Sf hT k p₀ fr Rm hA => ?_⟩
  set s := hiS hI Sf k p₀ with hs'
  set m := arrM hI Sf k p₀ fr with hm
  have hT' : TailHyp C K Kt Cp N₁a Sf := ⟨hT.1, hT.2.1, hT.2.2.1, le_trans (le_max_left _ _) hT.2.2.2⟩
  have hfN : famRatio Sf k ≤ min (1 / 10000 : ℝ) ((1 / (20 * (Cr + 1))) ^ 2) :=
    hN Sf (le_trans (le_max_right _ _) hT.2.2.2) k
  have hf10 : famRatio Sf k ≤ 1 / 10000 := hfN.trans (min_le_left _ _)
  have hf0 := arrGB_famRatio_nonneg Sf k
  have hfsq : famRatio Sf k ≤ (1 / (20 * (Cr + 1))) ^ 2 := hfN.trans (min_le_right _ _)
  have hδ : Cr * famRatio Sf k ^ (1 / 2 : ℝ) ≤ 1 / 20 := by
    rw [← Real.sqrt_eq_rpow]
    have h1 : Real.sqrt (famRatio Sf k) ≤ 1 / (20 * (Cr + 1)) := by
      calc Real.sqrt (famRatio Sf k) ≤ Real.sqrt ((1 / (20 * (Cr + 1))) ^ 2) := Real.sqrt_le_sqrt hfsq
        _ = 1 / (20 * (Cr + 1)) := Real.sqrt_sq (by positivity)
    calc Cr * Real.sqrt (famRatio Sf k) ≤ Cr * (1 / (20 * (Cr + 1))) := by gcongr
      _ ≤ 1 / 20 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  obtain ⟨-, hw⟩ := hr Sf hT' k p₀ fr Rm hA
  have hA' : ArrHyp hI Sf k p₀ fr Rm := hA
  obtain ⟨hfr, hR2, hRX, hmar, hfar⟩ := hA
  have hs0 : 0 < s := whn_s_pos hI Sf k p₀
  have hRpos : 0 < (Is (k + Sf.N₀)).P.R := (Is (k + Sf.N₀)).P.R_pos
  have hP : (Is (k + Sf.N₀)).P.L2 = (Is (k + Sf.N₀)).P.L3 := hI.L2_eq_L3 _
  have hLb : Scales.Lb (Is (k + Sf.N₀)).P = (Is (k + Sf.N₀)).P.L2 := hsa_Lb_eq hI _
  have hfr' : famRatio Sf k = (Is (k + Sf.N₀)).P.LT / (Is (k + Sf.N₀)).P.L2 := by unfold famRatio; rw [hLb]
  refine ⟨by nlinarith, fun v hv => ?_⟩
  have hRm0 : 0 < Rm := by linarith
  -- frame data
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hy0, hX1, hX2, q, hqF, hqa, hqb, hqc, hqr⟩ := hfr
  have hsr := arrGB_s_eq_rmin hI Sf k p₀ fr Rm hA'
  have hy := arrGB_arrPt_zero (Is (k + Sf.N₀)) p₀ fr s ⟨hp1, hp2, hp3, hp4, hp5, hy0, hX1, hX2, q, hqF, hqa, hqb, hqc, hqr⟩
  have hqs : rPlane (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT q (arrPt (Is (k + Sf.N₀)).P fr s 0) = s := by rw [hy, hqr, hsr]
  obtain ⟨o1, o2, -⟩ := arrC_own (Is (k + Sf.N₀)).P fr s 0 q hqF hqa hqb
  have hW0 : ∀ i : Fin 6, arrW fr s 0 i = fr.X i := fun i => by rw [arrC_W_coord]; simp
  simp only [hW0] at o1 o2
  have hX3 : |fr.X 3| ≤ s := by
    have := arrC_rPlane_ge_fst (Is (k + Sf.N₀)).P q (arrPt (Is (k + Sf.N₀)).P fr s 0); rw [o1, hqs] at this; exact this
  have hX4 : |fr.X 4| ≤ s := by
    have := arrC_rPlane_ge_snd (Is (k + Sf.N₀)).P q (arrPt (Is (k + Sf.N₀)).P fr s 0); rw [o2, hqs] at this; exact this
  -- flow-base error constant
  have hflow : ∀ (v u : E7) (t : ℝ), ‖v‖ ≤ Rm → ∃ e : E7, ‖e‖ ≤ 9 * famRatio Sf k * (|t| * ‖u‖) ∧
      toE6.symm (abxCFt (Is (k + Sf.N₀)).P (s • v16 (afVec fr.F u)) (toE6 (arrPt (Is (k + Sf.N₀)).P fr s v)) t) = arrPt (Is (k + Sf.N₀)).P fr s (v + t • u + e) := by
    intro v u t hvR
    obtain ⟨e, he, heq⟩ := arrGA_flow_base (Is (k + Sf.N₀)).P hP fr hs0 v u t
    refine ⟨e, ?_, heq⟩
    have hL := (Is (k + Sf.N₀)).P.L2_pos
    have hsum : |fr.X 1| + |fr.X 2| + |fr.X 3| + |fr.X 4| + s * ‖v‖ ≤ 9 / 4 * (Is (k + Sf.N₀)).P.L2 := by
      have h8 : 8 * (Rm + 2) * s ≤ (Is (k + Sf.N₀)).P.L2 := by rw [← hLb]; exact hfar
      have : s * ‖v‖ ≤ s * Rm := by gcongr
      rw [← hP] at hX2
      nlinarith
    have hM : 0 ≤ |t| * ‖u‖ := by positivity
    have hLT := (Is (k + Sf.N₀)).P.LT_pos
    calc ‖e‖ ≤ 4 * ((Is (k + Sf.N₀)).P.LT / (Is (k + Sf.N₀)).P.L2 ^ 2) * (|fr.X 1| + |fr.X 2| + |fr.X 3| + |fr.X 4| + s * ‖v‖) * (|t| * ‖u‖) := he
      _ ≤ 4 * ((Is (k + Sf.N₀)).P.LT / (Is (k + Sf.N₀)).P.L2 ^ 2) * (9 / 4 * (Is (k + Sf.N₀)).P.L2) * (|t| * ‖u‖) := by gcongr
      _ = 9 * famRatio Sf k * (|t| * ‖u‖) := by rw [hfr']; field_simp
  have hν : (0 : ℝ) ≤ 9 * famRatio Sf k := by positivity
  have hε : 9 * famRatio Sf k ≤ 1 / 1000 := by linarith
  have hδ0 : 0 ≤ Cr * famRatio Sf k ^ (1 / 2 : ℝ) := mul_nonneg hCr (Real.rpow_nonneg hf0 _)
  -- the lower bound `3R ≤ rmin` along the displaced ray
  have h3R : ∀ (u : E7) (t : ℝ) (e : E7), ‖u‖ ≤ 37 / 20 * m.rad v → t ∈ Icc (0 : ℝ) 1 → ‖e‖ ≤ 9 * famRatio Sf k * ‖u‖ →
      3 * (Is (k + Sf.N₀)).P.R ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (arrPt (Is (k + Sf.N₀)).P fr s (v + t • u + e)) := by
    intro u t e hu ht he
    have hrad : m.rad v = min 1 (infDist v m.L / 2) := rfl
    have hnd : ‖t • u + e‖ ≤ (1 + 9 * famRatio Sf k) * ‖u‖ := by
      calc ‖t • u + e‖ ≤ ‖t • u‖ + ‖e‖ := norm_add_le _ _
        _ ≤ ‖u‖ + 9 * famRatio Sf k * ‖u‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
          have := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg u)
          linarith
        _ = _ := by ring
    have hwin : ‖v + t • u + e‖ ≤ Rm + 3 := by
      have h1 : ‖v + t • u + e‖ ≤ ‖v‖ + ‖t • u + e‖ := by
        rw [add_assoc]; exact norm_add_le _ _
      have h2 : ‖u‖ ≤ 37 / 20 := by
        have := min_le_left 1 (infDist v m.L / 2); rw [hrad] at hu; linarith
      have : (1 + 9 * famRatio Sf k) * ‖u‖ ≤ 2 := by
        have h0 := norm_nonneg u
        have := mul_le_mul hε h2 h0 (by norm_num)
        nlinarith
      linarith [hv.1]
    have hlow := (hw (v + t • u + e) hwin).1
    have hdw : infDist v m.L - ‖t • u + e‖ ≤ infDist (v + t • u + e) m.L := by
      have := Metric.infDist_le_infDist_add_dist (x := v) (y := v + t • u + e) (s := m.L)
      rw [dist_eq_norm, show v - (v + t • u + e) = -(t • u + e) by abel, norm_neg] at this
      linarith
    exact arrGB_ineq hRpos hR2 hmar hv.2 hδ0 (by linarith) (by positivity) hε (norm_nonneg u) hu hnd hdw hlow
  -- (i)
  have hsd : 50 * (Is (k + Sf.N₀)).P.R ≤ s * infDist v m.L := by
    have h1 := mul_le_mul_of_nonneg_left hv.2 hs0.le
    have e : s * (1 / Rm) * Rm = s := by field_simp
    have h2 : 50 * (Is (k + Sf.N₀)).P.R * Rm ≤ s * infDist v m.L * Rm := by
      have := mul_le_mul_of_nonneg_right h1 hRm0.le
      nlinarith
    exact le_of_mul_le_mul_right h2 hRm0
  have hrmin_v : (Is (k + Sf.N₀)).P.R < rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (arrPt (Is (k + Sf.N₀)).P fr s v) := by
    have hlow := (hw v (by linarith [hv.1])).1
    have hM0 : 0 ≤ s * infDist v m.L := mul_nonneg hs0.le Metric.infDist_nonneg
    nlinarith
  have hcent : bulkProj (Is (k + Sf.N₀)).D (arrCentre (Is (k + Sf.N₀)) p₀ fr s v) = arrPt (Is (k + Sf.N₀)).P fr s v := arrG_centre (Is (k + Sf.N₀)) p₀ fr s v hy.symm hrmin_v
  refine ⟨hcent, fun u hu => ?_⟩
  have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
  have hcf : ∀ t ∈ Icc (0 : ℝ) 1, 3 * (Is (k + Sf.N₀)).P.R ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
      (toE6.symm (abxCFt (Is (k + Sf.N₀)).P (s • v16 (afVec fr.F u)) (toE6 (bulkProj (Is (k + Sf.N₀)).D (arrCentre (Is (k + Sf.N₀)) p₀ fr s v))) t)) := by
    intro t ht
    rw [hcent]
    obtain ⟨e, he, heq⟩ := hflow v u t hv.1
    rw [heq]
    refine h3R u t e hu ht ?_
    calc ‖e‖ ≤ 9 * famRatio Sf k * (|t| * ‖u‖) := he
      _ ≤ 9 * famRatio Sf k * (1 * ‖u‖) := by
        rw [abs_of_nonneg ht.1]; gcongr; exact ht.2
      _ = _ := by ring
  have hd1 : ((1 : ℝ), arrCentre (Is (k + Sf.N₀)) p₀ fr s v) ∈ TauCeti.flowDomain (hVec (Is (k + Sf.N₀)) (s • v16 (afVec fr.F u))) :=
    whx_flowDomain (Is (k + Sf.N₀)) _ _ (3 * (Is (k + Sf.N₀)).P.R) (by linarith) hcf
  have hdt : ∀ t ∈ Icc (0 : ℝ) 1, (t, arrCentre (Is (k + Sf.N₀)) p₀ fr s v) ∈ TauCeti.flowDomain (hVec (Is (k + Sf.N₀)) (s • v16 (afVec fr.F u))) := by
    intro t ht
    have hv1 := abx_hVec_smooth1 (Is (k + Sf.N₀)) (s • v16 (afVec fr.F u))
    have h0 := TauCeti.mem_flowDomain_zero hv1 (arrCentre (Is (k + Sf.N₀)) p₀ fr s v)
    exact (TauCeti.ordConnected_setOf_mem_flowDomain (hVec (Is (k + Sf.N₀)) (s • v16 (afVec fr.F u))) (arrCentre (Is (k + Sf.N₀)) p₀ fr s v)).out h0 hd1 ht
  have hbase : toE6 (bulkProj (Is (k + Sf.N₀)).D (bulkChartUp (Is (k + Sf.N₀)) (arrCentre (Is (k + Sf.N₀)) p₀ fr s v) s (afVec fr.F u))) =
      abxCFt (Is (k + Sf.N₀)).P (s • v16 (afVec fr.F u)) (toE6 (arrPt (Is (k + Sf.N₀)).P fr s v)) 1 := by
    rw [abx_chartUp_base (Is (k + Sf.N₀)) _ s _ hd1, hcent]; rfl
  obtain ⟨e, he, heq⟩ := hflow v u 1 hv.1
  have hproj : bulkProj (Is (k + Sf.N₀)).D (bulkChartUp (Is (k + Sf.N₀)) (arrCentre (Is (k + Sf.N₀)) p₀ fr s v) s (afVec fr.F u)) = arrPt (Is (k + Sf.N₀)).P fr s (v + u + e) := by
    have := congrArg toE6.symm hbase
    rw [Equiv.symm_apply_apply, heq, one_smul] at this
    exact this
  have he' : ‖e‖ ≤ 9 * famRatio Sf k * ‖u‖ := by
    calc ‖e‖ ≤ 9 * famRatio Sf k * (|(1 : ℝ)| * ‖u‖) := he
      _ = _ := by simp
  refine ⟨hdt, ?_, e, he', hproj⟩
  rw [hproj]
  have := h3R u 1 e hu ⟨zero_le_one, le_rfl⟩ he'
  simpa using this

end Approx
end EinsteinSmallDiameter
