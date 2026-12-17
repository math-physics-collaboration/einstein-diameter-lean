import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxC5
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighSmoothAux2
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighWeightAux4
import EinsteinSmallDiameter.Approx.AtlasBulkCoverTail
import EinsteinSmallDiameter.Approx.AtlasBulkRawAux3

/-!
# Reading lemmas, L7 part 2: the model chart, its margin, and the identification of the readings

* `hiC_num_member`: `2 ≤ hiRX`, `16 hiRX R_P < √(L_T L_b)` for large members.
* `hiC_mar_V`, `hiC_mar_IV`: `1/(4 hiRX) ≤ dist(v + y, L_all)` for `‖y‖ ≤ 3/2 rad v`, `v` admissible (the margins of `msm_hiV`, `msm_hiIV`).
* `hiC_Phiv_smooth`: the lift `p ↦ bulkChartUp c_v s (sqBall (rad v) (p − v))` is smooth.
* `hiC_read_phi`, `hiC_read_kern`: the readings of `φ` (of `κ_a`) in `Ψ_v` on `B(v, rad v)` are those of `φ_add` (of `k_a`) in `bulkChartUp c_v s` at `p − v`.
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

theorem hiC_num_member (hI : FamilyScales Is) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ → ∀ k, 2 ≤ hiRX Sf k ∧
      16 * hiRX Sf k * (Is (k + Sf.N₀)).P.R <
        Real.sqrt ((Is (k + Sf.N₀)).P.LT * Scales.Lb (Is (k + Sf.N₀)).P) := by
  obtain ⟨R1, hR1, hR⟩ := hI.R_eq
  obtain ⟨N₁, hN⟩ := whn_hiRX_ge hI (max 2 (40 * R1 / Real.pi + 1))
  refine ⟨N₁, fun Sf hS k => ?_⟩
  have hX := hN Sf hS k
  have hX2 : 2 ≤ hiRX Sf k := (le_max_left _ _).trans hX
  have hXB : 10 * (4 * R1) / Real.pi + 1 ≤ hiRX Sf k := by
    have : 10 * (4 * R1) / Real.pi = 40 * R1 / Real.pi := by ring
    rw [this]; exact (le_max_right _ _).trans hX
  have h := msm_num (Is (k + Sf.N₀)).P.LT (Scales.Lb (Is (k + Sf.N₀)).P) (Is (k + Sf.N₀)).P.gs
    (4 * (Is (k + Sf.N₀)).P.R) (4 * R1) (hiRX Sf k) (Is (k + Sf.N₀)).P.LT_pos (by positivity) hX2 hXB ?_ ?_
    (by rw [hR (k + Sf.N₀)]; ring)
  · refine ⟨hX2, ?_⟩
    calc 16 * hiRX Sf k * (Is (k + Sf.N₀)).P.R = 4 * hiRX Sf k * (4 * (Is (k + Sf.N₀)).P.R) := by ring
      _ < _ := h
  · have := whn_X16 Sf k
    have hT := (Is (k + Sf.N₀)).P.LT_pos
    rw [this]; field_simp
  · have h := hI.gs_eq (k + Sf.N₀)
    rw [h]
    unfold Scales.mt
    rw [← hI.L2_eq_L3 (k + Sf.N₀), ← whn_Lb_eq hI (k + Sf.N₀)]

theorem hiC_mar_V (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D) {R : ℝ}
    (hR : 0 < R) (hRX : R ≤ hiRX Sf k) (v : E7) (hv : v ∈ (hiMV hI Sf k p₀).Adm R) :
    ∀ y : E7, ‖y‖ ≤ 3 / 2 * (hiMV hI Sf k p₀).rad v →
      1 / (4 * hiRX Sf k) ≤ infDist (v + y) (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) := by
  intro y hy
  have hq := msm_quarter (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) v y hy
  have hd : 1 / hiRX Sf k ≤ infDist v (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) :=
    (one_div_le_one_div_of_le hR hRX).trans hv.2
  have hX0 : 0 < hiRX Sf k := lt_of_lt_of_le hR hRX
  have e : 1 / (4 * hiRX Sf k) = (1 / hiRX Sf k) / 4 := by field_simp
  rw [e]; linarith

theorem hiC_mar_IV (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hne : (hiCl hI Sf k p₀ t).Nonempty) {R : ℝ}
    (hR : 0 < R) (hRX : R ≤ hiRX Sf k) (hX : 1 ≤ hiRX Sf k) (v : E7)
    (hv : v ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t))) :
    ∀ y : E7, ‖y‖ ≤ 3 / 2 * (hiMIV hI Sf k p₀ t hne).rad v →
      1 / (4 * hiRX Sf k) ≤ infDist (v + y) (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) := by
  intro y hy
  have hS2 := whl_modelS_ge t ht
  have hX0 : 0 < hiRX Sf k := by linarith
  have hLcl : (hiMIV hI Sf k p₀ t hne).L = ⋃ Q ∈ mdlLcl (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀)
      (hiS hI Sf k p₀) (hiW t), (Q : Set E7) := rfl
  have hradeq : (hiMIV hI Sf k p₀ t hne).rad v = min 1 (infDist v (⋃ Q ∈ mdlLcl (Is (k + Sf.N₀)).P
      (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t), (Q : Set E7)) / 2) := rfl
  rw [hradeq] at hy
  have hq := msm_quarter _ v y hy
  have hd : 1 / hiRX Sf k ≤ infDist v (⋃ Q ∈ mdlLcl (Is (k + Sf.N₀)).P
      (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t), (Q : Set E7)) := by
    have h1 : 1 / min R (modelS t) ≤ infDist v (hiMIV hI Sf k p₀ t hne).L := hv.2
    rw [hLcl] at h1
    exact (one_div_le_one_div_of_le hR hRX).trans
      ((one_div_le_one_div_of_le (lt_min hR (by linarith)) (min_le_left _ _)).trans h1)
  have hnorm : ‖v‖ ≤ modelS t := hv.1.trans (min_le_right _ _)
  have hy1 : ‖y‖ ≤ 3 / 2 := hy.trans (by
    have : min 1 (infDist v (⋃ Q ∈ mdlLcl (Is (k + Sf.N₀)).P
      (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t), (Q : Set E7)) / 2) ≤ 1 := min_le_left _ _
    linarith)
  have hall := msm_infDist_all (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t) (v + y)
  have hW : 1 ≤ hiW t - ‖v + y‖ := by
    have := norm_add_le v y
    unfold hiW; linarith
  have h4 : 1 / (4 * hiRX Sf k) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hcl : 1 / (4 * hiRX Sf k) ≤ infDist (v + y) (⋃ Q ∈ mdlLcl (Is (k + Sf.N₀)).P
      (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t), (Q : Set E7)) := by
    have e : 1 / (4 * hiRX Sf k) = (1 / hiRX Sf k) / 4 := by field_simp
    rw [e]; linarith
  exact le_trans (le_min hcl (h4.trans hW)) hall

/-- The lift of the model chart is smooth. -/
theorem hiC_Phiv_smooth (I : ConstructionInput) (p₀ : BulkCover I.D) {s : ℝ} (hs : 0 < s) (v : E7) {rad c : ℝ}
    (hrad : 0 < rad) (hcR : I.P.R < c)
    (hmar : ∀ y : E7, ‖y‖ ≤ 3 / 2 * rad → c ≤ s * infDist (v + y) (whL I.P (bulkProj I.D p₀) s)) :
    ContMDiff 𝓘₇ 𝓘₇ ∞ (fun p : E7 => bulkChartUp I (mdlCentre I p₀ s v) s (sqBall rad (p - v))) := by
  intro p
  have hw : ContDiff ℝ ∞ (fun p : E7 => sqBall rad (p - v)) :=
    (acpt_sqBall_contDiff _).comp (contDiff_id.sub contDiff_const)
  have hdom : ((1 : ℝ), mdlCentre I p₀ s v) ∈
      TauCeti.flowDomain (hVec I (s • v16 (sqBall rad (p - v)))) := by
    have h := (whx_chart_base I p₀ s hs v (v + sqBall rad (p - v)) c hcR (fun t ht => by
      refine hmar _ ?_
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖sqBall rad (p - v)‖ ≤ 1 * ‖sqBall rad (p - v)‖ := by
            gcongr; exact ht.2
        _ ≤ 3 / 2 * rad := by rw [one_mul]; exact acpt_sqBall_norm_le hrad _)).1
    rwa [add_sub_cancel_left] at h
  exact abx_chart_smoothAt I (mdlCentre I p₀ s v) s hw hdom

/-- The radial chart `bulkChartUp c_v s` of the model chart at `v`. -/
noncomputable abbrev hiPhi0 (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D) (v : E7) :
    E7 → BulkCover (Is (k + Sf.N₀)).D :=
  bulkChartUp (Is (k + Sf.N₀)) (mdlCentre (Is (k + Sf.N₀)) p₀ (hiS hI Sf k p₀) v) (hiS hI Sf k p₀)

theorem hiC_psi_eq (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (m : FlatModel) (R : ℝ) (v : E7) (hv : v ∈ m.Adm R) :
    hiPsi hI Sf k p₀ m R v = fun p => Sf.bulkMapD hI k (hiPhi0 hI Sf k p₀ v (sqBall (m.rad v) (p - v))) := by
  funext q
  simp only [hiPsi, mdlPsi, if_pos hv]
  rfl

/-- **The reading of `φ` in `Ψ_v` is that of `φ_add` in the radial chart** (on `B(v, rad v)`, where `r ≥ 2 r_c`). -/
theorem hiC_read_phi (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (m : FlatModel) (R : ℝ) (v : E7) (hv : v ∈ m.Adm R)
    (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ (fun p : E7 => hiPhi0 hI Sf k p₀ v (sqBall (m.rad v) (p - v))))
    (hΦ0 : ContMDiffOn 𝓘₇ 𝓘₇ ∞ (hiPhi0 hI Sf k p₀ v) (ball 0 (m.rad v)))
    (hrad : 0 < m.rad v)
    (hfar : ∀ q ∈ ball (0 : E7) (m.rad v), 2 * Scales.rc (Is (k + Sf.N₀)).P ≤
      rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
        (bulkProj (Is (k + Sf.N₀)).D (hiPhi0 hI Sf k p₀ v q)))
    (p : E7) (hp : p ∈ ball v (m.rad v)) :
    chartReading (hiPsi hI Sf k p₀ m R v) (Sf.datum hI k).φ p =
      chartReading (hiPhi0 hI Sf k p₀ v) (phiAdd (Is (k + Sf.N₀))) (p - v) := by
  set Φv : E7 → BulkCover (Is (k + Sf.N₀)).D := fun p => hiPhi0 hI Sf k p₀ v (sqBall (m.rad v) (p - v)) with hΦv
  have hpsi := hiC_psi_eq hI Sf k p₀ m R v hv
  have hread : chartReading (hiPsi hI Sf k p₀ m R v) (Sf.datum hI k).φ p =
      chartReading Φv (TauCeti.mpullback 𝓘₇ 𝓘₇ (bulkMap (Is (k + Sf.N₀))) (Sf.S k).φ) p := by
    rw [hpsi, show (fun w => Sf.bulkMapD hI k (Φv w)) = Sf.bulkMapD hI k ∘ Φv from rfl,
      apa_reading_comp (Sf.datum hI k).toSevenManifold (Sf.bulkMapD hI k) (bulkMap_smooth _) Φv hΦ _ _]
    rfl
  have hpm : p - v ∈ ball (0 : E7) (m.rad v) := by
    rw [mem_ball_zero_iff, ← dist_eq_norm]; exact mem_ball.1 hp
  have hev : Φv =ᶠ[nhds p] fun q => hiPhi0 hI Sf k p₀ v (q - v) := by
    filter_upwards [isOpen_ball.mem_nhds hp] with q hq
    show hiPhi0 hI Sf k p₀ v (sqBall (m.rad v) (q - v)) = hiPhi0 hI Sf k p₀ v (q - v)
    rw [acpt_sqBall_eq hrad (mem_ball_zero_iff.1 (by rw [mem_ball_zero_iff, ← dist_eq_norm]; exact mem_ball.1 hq)).le]
  rw [hread, cvr_reading_congr hev]
  have hΦd : MDifferentiableAt 𝓘₇ 𝓘₇ (hiPhi0 hI Sf k p₀ v) (p - v) :=
    ((hΦ0 (p - v) hpm).contMDiffAt (isOpen_ball.mem_nhds hpm)).mdifferentiableAt (by simp)
  rw [hiC_reading_shift (hiPhi0 hI Sf k p₀ v) _ v p hΦd]
  unfold chartReading
  have e : (hiPhi0 hI Sf k p₀ v (p - v)) = Φv p := by
    show hiPhi0 hI Sf k p₀ v (p - v) = hiPhi0 hI Sf k p₀ v (sqBall (m.rad v) (p - v))
    rw [acpt_sqBall_eq hrad (mem_ball_zero_iff.1 hpm).le]
  have hb := (Sf.S k).bulk_eq (hiPhi0 hI Sf k p₀ v (p - v)) (hfar (p - v) hpm)
  congr 1

/-- **The reading of `κ_a` in `Ψ_v`** is that of `k_a` in the radial chart where the cut-off vanishes. -/
theorem hiC_read_kern (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (m : FlatModel) (R : ℝ) (v : E7) (hv : v ∈ m.Adm R)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) (hκ : KernelSpec hI Sf κ) (a : Fin 7)
    (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ (fun p : E7 => hiPhi0 hI Sf k p₀ v (sqBall (m.rad v) (p - v))))
    (hΦ0 : ContMDiffOn 𝓘₇ 𝓘₇ ∞ (hiPhi0 hI Sf k p₀ v) (ball 0 (m.rad v)))
    (hrad : 0 < m.rad v)
    (hcut : ∀ q ∈ ball (0 : E7) (m.rad v), 4 * (Is (k + Sf.N₀)).P.R ≤
      rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
        (bulkProj (Is (k + Sf.N₀)).D (hiPhi0 hI Sf k p₀ v q)))
    (p : E7) (hp : p ∈ ball v (m.rad v)) :
    chartReading (hiPsi hI Sf k p₀ m R v) (κ k a) p =
      (kForm (Is (k + Sf.N₀)) a (hiPhi0 hI Sf k p₀ v (p - v))).compContinuousLinearMap
        (dPhi (hiPhi0 hI Sf k p₀ v) (p - v)) := by
  set Φv : E7 → BulkCover (Is (k + Sf.N₀)).D := fun p => hiPhi0 hI Sf k p₀ v (sqBall (m.rad v) (p - v)) with hΦv
  have hpsi := hiC_psi_eq hI Sf k p₀ m R v hv
  have hread : chartReading (hiPsi hI Sf k p₀ m R v) (κ k a) p =
      chartReading Φv (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.bulkMapD hI k) (κ k a)) p := by
    rw [hpsi, show (fun w => Sf.bulkMapD hI k (Φv w)) = Sf.bulkMapD hI k ∘ Φv from rfl,
      apa_reading_comp (Sf.datum hI k).toSevenManifold (Sf.bulkMapD hI k) (bulkMap_smooth _) Φv hΦ _ _]
  have hpm : p - v ∈ ball (0 : E7) (m.rad v) := by
    rw [mem_ball_zero_iff, ← dist_eq_norm]; exact mem_ball.1 hp
  have hev : Φv =ᶠ[nhds p] fun q => hiPhi0 hI Sf k p₀ v (q - v) := by
    filter_upwards [isOpen_ball.mem_nhds hp] with q hq
    show hiPhi0 hI Sf k p₀ v (sqBall (m.rad v) (q - v)) = hiPhi0 hI Sf k p₀ v (q - v)
    rw [acpt_sqBall_eq hrad (mem_ball_zero_iff.1 (by rw [mem_ball_zero_iff, ← dist_eq_norm]; exact mem_ball.1 hq)).le]
  rw [hread, cvr_reading_congr hev]
  have hΦd : MDifferentiableAt 𝓘₇ 𝓘₇ (hiPhi0 hI Sf k p₀ v) (p - v) :=
    ((hΦ0 (p - v) hpm).contMDiffAt (isOpen_ball.mem_nhds hpm)).mdifferentiableAt (by simp)
  rw [hiC_reading_shift (hiPhi0 hI Sf k p₀ v) _ v p hΦd]
  unfold chartReading
  have hk := (hκ k a).2.1 (hiPhi0 hI Sf k p₀ v (p - v))
  have hz : cutoff (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
      (bulkProj (Is (k + Sf.N₀)).D (hiPhi0 hI Sf k p₀ v (p - v))) / (2 * (Is (k + Sf.N₀)).P.R)) = 0 := by
    have hRp := (Is (k + Sf.N₀)).P.R_pos
    refine cutoff_of_ge ((le_div_iff₀ (by positivity)).2 ?_)
    have := hcut (p - v) hpm
    linarith
  rw [hz, sub_zero, one_smul] at hk
  congr 1

end Approx
end EinsteinSmallDiameter
